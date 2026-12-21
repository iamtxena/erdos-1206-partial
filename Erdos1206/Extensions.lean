import Erdos1206.Extract
import Erdos1206.Residual
import Erdos1206.Divisors

/-! Common extensions for a list of independent samples. Use the order
of S to represent each minimal obstruction once, even if several rows
give the same remainder in different orders. -/
namespace Erdos1206.Extract
open Partition
noncomputable section
open Classical

variable {α : Type} [DecidableEq α] {F : List (List α)} {A B S : List α}

/-- S consists of available, unoccupied vertices. -/
def Live (F : List (List α)) (A S : List α) :=
  free F A ∧ Away S A ∧ ∀ x ∈ S, free F (x :: A)

/-- Minimal residual rows supported in S. -/
def rests (F : List (List α)) (S A : List α) : List (List α) :=
  ((F.map fun f => S.filter fun x => decide (x ∈ f)).eraseDups).filter
    fun r => decide (Residual F r A)

theorem rests_spec (nd : S.Nodup) {r : List α} (hr : r ∈ rests F S A) :
    r.Nodup ∧ r ⊆ S ∧ Residual F r A := by
  obtain ⟨mem,ok⟩ := List.mem_filter.mp hr
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  exact ⟨nd.filter _,List.filter_sublist.subset,of_decide_eq_true ok⟩

/-- Minimize a failed extension by cardinality. A row witnessing failure
must use all vertices left by the minimization. -/
theorem obstruction (sub : B ⊆ S) (out : Away S A) (fail : ¬free F (B ++ A)) :
    ∃ r ∈ rests F S A, r ⊆ B := by
  let P (k : Nat) := ∃ M : List α, M ⊆ B ∧ ¬free F (M ++ A) ∧ M.length = k
  obtain ⟨_,⟨M,mb,no,rfl⟩,minimal⟩ := Divisors.least (P := P)
    ⟨_,B,List.Subset.refl _,fail,rfl⟩
  have all : ∀ f ∈ F, f ⊆ M ++ A → M ⊆ f := by
    intro f hf inside x hx
    apply Classical.byContradiction
    intro miss
    have short := minimal _ ⟨M.erase x,List.Subset.trans List.erase_subset mb,
      fun ok => ok f hf (fun y hy => (List.mem_append.mp (inside hy)).elim
        (fun ym => List.mem_append_left _ ((List.mem_erase_of_ne
          (show y ≠ x from fun e => miss (e ▸ hy))).mpr ym))
        (List.mem_append_right _)),rfl⟩
    rw [List.length_erase_of_mem hx] at short
    have := List.length_pos_of_mem hx
    omega
  obtain ⟨f,hf,inside⟩ : ∃ f ∈ F, f ⊆ M ++ A := by
    apply Classical.byContradiction
    intro h
    exact no fun f hf hsub => h ⟨f,hf,hsub⟩
  let r := S.filter fun x => decide (x ∈ f)
  have rm : r ⊆ M := by
    intro x hx
    obtain ⟨xs,xf⟩ := List.mem_filter.mp hx
    exact (List.mem_append.mp (inside (of_decide_eq_true xf))).resolve_right (out x xs)
  have mr : M ⊆ r := fun x hx => List.mem_filter.mpr
    ⟨sub (mb hx),decide_eq_true (all f hf inside hx)⟩
  have res : Residual F r A :=
    ⟨fun x hx => out x (sub (mb (rm hx))),
     fun ok => no (free_down F (List.append_subset.mpr
      ⟨List.Subset.trans mr (List.subset_append_left _ _),List.subset_append_right _ _⟩) ok),
     fun e he es => List.Subset.trans rm (all e he (List.Subset.trans es
      (List.append_subset.mpr ⟨List.Subset.trans rm (List.subset_append_left _ _),
       List.subset_append_right _ _⟩)))⟩
  exact ⟨r,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩),
    decide_eq_true res⟩,List.Subset.trans rm mb⟩

/-- The rooted switching lemma gives the size bound, and availability
excludes the empty set and singletons. -/
theorem rests_size (nd : S.Nodup) (live : Live F A S)
    (four : ∀ f ∈ F, f.length ≤ 4) (r : List α) (hr : r ∈ rests F S A) :
    r.length ≤ 4 ∧ ∃ x ∈ r, ∃ y ∈ r, x ≠ y := by
  obtain ⟨nr,rs,h⟩ := rests_spec nd hr
  match r with
  | [] => exact absurd live.1 h.2.1
  | v :: T =>
    obtain ⟨out,nt⟩ := List.nodup_cons.mp nr
    have crit := ((residual_iff F out A).mp h).2
    have sz := critical_size F four crit nt out
    refine ⟨by simp; omega,v,.head _,?_⟩
    cases T with
    | nil => exact absurd (live.2.2 v (rs (.head _))) h.2.1
    | cons w t => exact ⟨w,.tail _ (.head _),fun eq => out (eq ▸ List.mem_cons_self)⟩

/-- Only rows that extend every sample must be paid for individually. -/
def unpaid (E low F : List (List α)) (S : List α) (As : List (List α)) :=
  E.filter fun e => decide (e ⊆ S ∧ e ∉ low ∧ ∀ A ∈ As, free F (e ++ A))

/-- The covering condition of Extract.samples follows from availability
alone. The output is simultaneously independent and a legal extension
of every sample. Low rows are a sublist of the target family E. -/
theorem common (E low F As : List (List α)) (S : List α) (L D : Nat)
    (nd : S.Nodup) (live : ∀ A ∈ As, Live F A S)
    (four : ∀ f ∈ F, f.length ≤ 4) (lo : low ⊆ E)
    (valid : ∀ e ∈ E, e.length ≤ 4 ∧ ∃ x ∈ e, ∃ y ∈ e, x ≠ y)
    (deg : ∀ x ∈ S, ∀ A ∈ As, ((rests F S A).filter fun r => r.contains x).length ≤ L)
    (small : ∀ x ∈ S, (low.filter fun r => r.contains x).length ≤ D) :
    ∃ T : List α, T.Sublist S ∧
      S.length ≤ (3*(As.length*L + D)+1)*T.length + (unpaid E low F S As).length ∧
      free E T ∧ ∀ A ∈ As, Away T A ∧ free F (T ++ A) := by
  let Rs := As.map (rests F S)
  let R := Rs.flatten
  let bad := unpaid E low F S As
  have spec (r) (hr : r ∈ R) : r.length ≤ 4 ∧ ∃ x ∈ r, ∃ y ∈ r, x ≠ y := by
    obtain ⟨l,hl,hr⟩ := List.mem_flatten.mp hr
    obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hl
    exact rests_size nd (live A ha) four r hr
  have lifts (A) (ha : A ∈ As) : rests F S A ⊆ R :=
    fun r hr => List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨A,ha,rfl⟩,hr⟩
  have sz (r) (hr : r ∈ Rs.flatten ++ low) : r.length ≤ 4 :=
    (List.mem_append.mp hr).elim (fun h => (spec r h).1) (fun h => (valid _ (lo h)).1)
  have nonempty (e) (he : e ∈ bad) : e ≠ [] := by
    obtain ⟨x,hx,_⟩ := (valid e (List.mem_filter.mp he).1).2
    exact List.ne_nil_of_mem hx
  have deg' (x) (hx : x ∈ S) (l) (hl : l ∈ Rs) :
      (l.filter fun r => r.contains x).length ≤ L := by
    obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hl
    exact deg x hx A ha
  have cov (e) (he : e ∈ E ++ R) (es : e ⊆ S) :
      e ∈ bad ∨ ∃ r ∈ R ++ low, r ⊆ e ∧ ∃ x ∈ r, ∃ y ∈ r, x ≠ y := by
    rcases List.mem_append.mp he with he | he
    · by_cases h : e ∈ low
      · exact .inr ⟨e,List.mem_append_right _ h,List.Subset.refl _,(valid _ he).2⟩
      by_cases good : ∀ A ∈ As, free F (e ++ A)
      · exact .inl (List.mem_filter.mpr ⟨he,decide_eq_true ⟨es,h,good⟩⟩)
      obtain ⟨A,fail⟩ := Classical.not_forall.mp good
      obtain ⟨ha,no⟩ := Classical.not_imp.mp fail
      obtain ⟨r,hr,re⟩ := obstruction es (live A ha).2.1 no
      have m := lifts A ha hr
      exact .inr ⟨r,List.mem_append_left _ m,re,(spec r m).2⟩
    · exact .inr ⟨e,List.mem_append_left _ he,List.Subset.refl _,(spec e he).2⟩
  obtain ⟨T,ts,le,ok⟩ := samples (E ++ R) bad low Rs L D sz S nd deg' small nonempty cov
  rw [show Rs.length = As.length from List.length_map _] at le
  refine ⟨T,ts,le,fun e he => ok e (List.mem_append_left _ he),fun A ha =>
    ⟨fun x hx => (live A ha).2.1 x (ts.subset hx),?_⟩⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨r,hr,rt⟩ := obstruction ts.subset (live A ha).2.1 no
  exact ok r (List.mem_append_right _ (lifts A ha hr)) rt

end
end Erdos1206.Extract
