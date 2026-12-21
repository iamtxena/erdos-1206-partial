import Erdos1206.Mixture
import Erdos1206.Partition

/-!
Switching identity for the minimal obstructions to adding vertices
to an independent set. For fixed root v and remaining vertices T,
move T into the set. Every row now blocking v must contain all of T.
Conversely remove T from such a set to obtain a minimal obstruction.
Only the weights of the bits in T change.
-/
namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type} (a b : Nat) {V T : List α} {v : α} {g : Event α}

def Away (T A : List α) := ∀ x ∈ T, x ∉ A

private theorem move_one (nd : V.Nodup) (hv : v ∈ V) (hg : Respects g) :
    b * mass a b V (fun A => v ∉ A ∧ g (v :: A)) =
    a * mass a b V (fun A => v ∈ A ∧ g A) := by
  have eq : (fun A => v ∈ A ∧ g (v::A)) = (fun A => v ∈ A ∧ g A) := by
    funext A; apply propext
    by_cases h : v ∈ A
    · simp only [h,true_and]
      exact ⟨hg (by simp) (by simp [h]),hg (by simp [h]) (by simp)⟩
    · simp [h]
  have s := split a b V (fun A => g (v :: A)) (v ∈ ·)
  rw [eq] at s
  have p := pin_one a b nd hv hg
  rw [← s,Nat.mul_add,Nat.add_mul] at p
  omega

/-- Move a prescribed set of bits from absent to present. -/
theorem move (nd : V.Nodup) (nt : T.Nodup) (sub : T ⊆ V) (hg : Respects g) :
    b^T.length * mass a b V (fun A => Away T A ∧ g (T ++ A)) =
    a^T.length * mass a b V (fun A => T ⊆ A ∧ g A) := by
  induction T generalizing g with
  | nil => simp [Away]
  | cons x T ih =>
    obtain ⟨hx,sub⟩ := List.cons_subset.mp sub
    obtain ⟨out,nt⟩ := List.nodup_cons.mp nt
    have d : Respects (fun A => x ∉ A ∧ g (x::A)) := fun _ _ s t h =>
      ⟨fun hx => h.1 (s hx), hg (List.cons_subset_cons _ s) (List.cons_subset_cons _ t) h.2⟩
    have q := ih nt sub d
    have d' : Respects (fun A => T ⊆ A ∧ g A) :=
      fun _ _ s t h => ⟨List.Subset.trans h.1 t,hg s t h.2⟩
    have p := move_one a b nd hx d'
    have eq : (fun A => x ∉ A ∧ (T ⊆ x::A ∧ g (x::A))) =
        (fun A => T ⊆ A ∧ (x ∉ A ∧ g (x::A))) := by
      funext A; apply propext
      exact ⟨fun h => ⟨fun y hy => (List.mem_cons.mp (h.2.1 hy)).resolve_left
        (fun eq => out (eq ▸ hy)), h.1,h.2.2⟩,
        fun h => ⟨h.2.1,List.subset_cons_of_subset _ h.1,h.2.2⟩⟩
    rw [eq] at p
    have away : (fun A => Away (x::T) A ∧ g ((x::T) ++ A)) =
        (fun A => Away T A ∧ (x ∉ T ++ A ∧ g (x::(T ++ A)))) := by
      funext A; simp [Away,out]; grind
    rw [away,List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.mul_comm _ b,Nat.mul_assoc,
      q,Nat.mul_left_comm, p]
    simp only [List.cons_subset,and_assoc,Nat.mul_assoc]

variable (F : List (List α))

/-- The extension M is disjoint from A, creates a forbidden row,
and every forbidden row it creates requires all of M. -/
def Residual (M A : List α) := Away M A ∧ ¬ free F (M ++ A) ∧
  ∀ f ∈ F, f ⊆ M ++ A → M ⊆ f

/-- A is independent, v is blocked and T lies in the intersection of
all rows blocking v. The separate membership test T ⊆ A excludes v. -/
def Critical (v : α) (T A : List α) := free F A ∧ ¬ free F (v::A) ∧
  ∀ f ∈ F, f ⊆ v::A → T ⊆ f

theorem critical_respects (v : α) (T : List α) : Respects (Critical F v T) := by
  intro A B s t h
  exact ⟨free_down F s h.1,fun ok => h.2.1 (free_down F (List.cons_subset_cons v t) ok),
    fun f hf sub => h.2.2 f hf (List.Subset.trans sub (List.cons_subset_cons _ s))⟩

theorem residual_iff (out : v ∉ T) (A : List α) :
    Residual F (v::T) A ↔ Away T A ∧ Critical F v T (T ++ A) := by
  simp only [Residual,Critical,Away,List.forall_mem_cons,List.cons_append]
  constructor
  · rintro ⟨⟨ha,ht⟩,no,all⟩
    refine ⟨ht,?_,no,fun f hf s => (List.cons_subset.mp (all f hf s)).2⟩
    intro f hf sub
    have mem := (List.cons_subset.mp (all f hf (List.subset_cons_of_subset v sub))).1
    exact ha ((List.mem_append.mp (sub mem)).resolve_left out)
  · rintro ⟨ht,ok,no,all⟩
    have hv : v ∉ A := fun ha => no (free_down F
      (List.cons_subset.mpr ⟨List.mem_append_right _ ha,List.Subset.refl _⟩) ok)
    refine ⟨⟨hv,ht⟩,no,fun f hf s => List.cons_subset.mpr ⟨?_,all f hf s⟩⟩
    apply Classical.byContradiction
    intro absent
    exact ok f hf (fun x hx => (List.mem_cons.mp (s hx)).resolve_left
      (fun he => absent (he ▸ hx)))

/-- The probability of a minimal obstruction rooted at v, multiplied
by z^|T| for z=b/a, is the probability of the corresponding blocked
vertex with T contained in its critical set. -/
theorem switch (nd : V.Nodup) (nt : T.Nodup) (sub : T ⊆ V) (out : v ∉ T) :
    b^T.length * mass a b V (Residual F (v::T)) =
    a^T.length * mass a b V (fun A => T ⊆ A ∧ Critical F v T A) := by
  have eq : Residual F (v::T) = (fun A => Away T A ∧ Critical F v T (T ++ A)) :=
    funext fun A => propext (residual_iff F out A)
  rw [eq]; exact move a b nd nt sub (critical_respects F v T)

theorem critical_size {A : List α} (size : ∀ f ∈ F, f.length ≤ 4)
    (h : Critical F v T A) (nt : T.Nodup) (out : v ∉ T) :
    T.length ≤ 3 := by
  obtain ⟨f,hf,s⟩ : ∃ f ∈ F, f ⊆ v :: A := by
    apply Classical.byContradiction
    intro no; exact h.2.1 fun f hf sub => no ⟨f,hf,sub⟩
  have mem : v ∈ f := by
    apply Classical.byContradiction
    intro absent
    exact h.1 f hf (fun x hx => (List.mem_cons.mp (s hx)).resolve_left
      (fun he => absent (he ▸ hx)))
  have nd : (v::T).Nodup := List.nodup_cons.mpr ⟨out,nt⟩
  have := nd.length_le_of_subset (List.cons_subset.mpr ⟨mem,h.2.2 f hf s⟩)
  have := size f hf
  simp only [List.length_cons] at *; omega

private theorem traces (U : List α) (L : List (List α))
    (diff : L.Pairwise (fun S T => ¬ ∀ x ∈ U, x ∈ S ↔ x ∈ T)) :
    L.length ≤ 2^U.length := by
  induction U generalizing L with
  | nil =>
    match L with
    | [] | [_] => simp
    | S :: T :: R => exact absurd (by simp) ((List.pairwise_cons.mp diff).1 T (.head _))
  | cons x U ih =>
    let p : List α → Bool := fun S => decide (x ∈ S)
    have one : ∀ c : Bool, (L.filter (fun S => p S == c)).length ≤ 2^U.length := by
      intro c
      apply ih
      apply (diff.filter _).imp_of_mem
      intro S T hs ht ne same
      apply ne
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · have eq := (beq_iff_eq.mp (List.mem_filter.mp hs).2).trans
          (beq_iff_eq.mp (List.mem_filter.mp ht).2).symm
        simpa [p] using eq
      · exact same y hy
    have l := one true
    have r := one false
    have t : ∀ b : Bool, (b == true) = b := by decide
    have f : ∀ b : Bool, (b == false) = !b := by decide
    simp only [t,f] at l r
    change (L.filter p).length ≤ 2^U.length at l
    have := MinimalCover.Mixture.filter_split' p L
    rw [List.length_cons,Nat.pow_succ]; omega

/-- Count a family of events by the pointwise multiplicity of its union. -/
private theorem count_mass {β : Type} (V : List α) (L : List β) (k : Nat)
    (test : β → Event α) (ok : Event α)
    (bound : ∀ A, (L.filter fun t => decide (test t A)).length ≤
        k * (if ok A then 1 else 0)) :
    (L.map fun t => mass 1 1 V (test t)).sum ≤ k * mass 1 1 V ok := by
  induction V generalizing test ok with
  | nil =>
    have eq : (L.map fun t => mass 1 1 ([] : List α) (test t)).sum =
        (L.filter fun t => decide (test t [])).length := by
      clear bound
      induction L with
      | nil => rfl
      | cons t L ih =>
        rw [List.map_cons,List.sum_cons,ih]
        by_cases h : test t [] <;> simp [h,mass] <;> omega
    rw [eq]; exact bound []
  | cons x V ih =>
    have l := ih test ok bound
    have r := ih (fun t A => test t (x::A)) (fun A => ok (x::A)) (fun A => bound (x::A))
    simp only [mass,Nat.one_mul,Nat.mul_add]
    rw [MinimalCover.Mixture.sum_add L (fun t => mass 1 1 V (test t))
      (fun t => mass 1 1 V fun A => test t (x::A))]
    exact Nat.add_le_add l r

/-- At activity one the sum of residual incidences at v is at most
seven times the number of independent sets at which v is blocked.
L may contain all nonempty subsets of V avoiding v, once per support. -/
theorem degree (nd : V.Nodup) (size : ∀ f ∈ F, f.length ≤ 4)
    (v : α) (L : List (List α))
    (valid : ∀ T ∈ L, T.Nodup ∧ T ⊆ V ∧ v ∉ T ∧ T ≠ [])
    (uniq : L.Pairwise (fun S T => ¬ (S ⊆ T ∧ T ⊆ S))) :
    (L.map fun T => mass 1 1 V (Residual F (v::T))).sum ≤
      7 * mass 1 1 V (fun A => free F A ∧ ¬ free F (v::A)) := by
  let test : List α → Event α := fun T A => T ⊆ A ∧ Critical F v T A
  have eq : (L.map fun T => mass 1 1 V (Residual F (v::T))) =
      (L.map fun T => mass 1 1 V (test T)) := by
    apply List.map_congr_left
    intro T ht
    obtain ⟨nt,sub,out,_⟩ := valid T ht
    simpa [test] using switch 1 1 F nd nt sub out
  rw [eq]
  apply count_mass
  intro A
  let K := L.filter fun T => @decide (test T A) (Classical.propDecidable _)
  have kt : ∀ T ∈ K, T ∈ L ∧ test T A := fun _ h => by simpa [K] using h
  by_cases ok : free F A ∧ ¬ free F (v::A)
  · obtain ⟨f,hf,s⟩ : ∃ f ∈ F, f ⊆ v::A := by
      apply Classical.byContradiction
      intro no; exact ok.2 fun f hf sub => no ⟨f,hf,sub⟩
    have mem : v ∈ f := by
      apply Classical.byContradiction
      intro absent
      exact ok.1 f hf (fun x hx => (List.mem_cons.mp (s hx)).resolve_left
        (fun he => absent (he ▸ hx)))
    let U := f.erase v
    have small : U.length ≤ 3 := by
      unfold U; rw [List.length_erase_of_mem mem]; have := size f hf; omega
    have sub : ∀ T ∈ K, T ⊆ U := by
      intro T ht x hx
      obtain ⟨m,_,h⟩ := kt T ht
      have ne : x ≠ v := fun eq => (valid T m).2.2.1 (eq ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (h.2.2 f hf s hx)
    have dis : ([]::K).Pairwise (fun S T => ¬ (S ⊆ T ∧ T ⊆ S)) := by
      refine .cons ?_ (uniq.filter _)
      intro T ht h
      exact (valid T (kt T ht).1).2.2.2 (by
        cases T with
        | nil => rfl
        | cons x T => exact False.elim (List.not_mem_nil (h.2 (.head _))))
    have all : ∀ S ∈ []::K, S ⊆ U := by simpa using sub
    have t := traces U ([]::K) (dis.imp_of_mem fun {S T} hs ht ne same =>
      ne ⟨fun x hx => (same x (all S hs hx)).mp hx,
          fun x hx => (same x (all T ht hx)).mpr hx⟩)
    have bound := Nat.le_trans t (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    rw [List.length_cons] at bound
    simp [ok]
    change K.length ≤ 7
    omega
  · have nil : K = [] := List.filter_eq_nil_iff.mpr (fun T _ h =>
      have c := (@of_decide_eq_true (test T A) (Classical.propDecidable _) h).2
      ok ⟨c.1,c.2.1⟩)
    change K.length ≤ _
    rw [nil]; exact Nat.zero_le _

end
end Erdos1206.Partition
