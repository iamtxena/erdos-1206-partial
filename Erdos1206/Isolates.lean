import Erdos1206.Extensions
import Erdos1206.Restrictions

/-! Isolated vertices in the residual hypergraph can all be added
simultaneously. They give a second score for the restriction theorem. -/
namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type} {V A : List α} {F : List (List α)}

def isolates (V : List α) (F : List (List α)) (A : List α) :=
  V.filter fun x => decide (Isolated V F x A)

def incidences (V : List α) (F : List (List α)) :=
  (V.map (fun x => mass 1 1 V (Isolated V F x))).sum

/-- No minimal failing extension can be supported on isolated vertices. -/
theorem extend_isolates [DecidableEq α] (nd : V.Nodup) (sub : A.Sublist V) (ok : free F A) :
    let B := isolates V F A ++ A
    B.Nodup ∧ B ⊆ V ∧ free F B := by
  let S := isolates V F A
  have sv : S ⊆ V := List.filter_sublist.subset
  have iso (x) (hx : x ∈ S) : Isolated V F x A := of_decide_eq_true (List.mem_filter.mp hx).2
  have out : Away S A := fun x hx => (iso x hx).1
  refine ⟨List.nodup_append.mpr ⟨nd.filter _,sub.nodup nd,
    fun x hx y hy eq => out x hx (eq ▸ hy)⟩,List.append_subset.mpr ⟨sv,sub.subset⟩,?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨r,hr,rs⟩ := Extract.obstruction (List.Subset.refl S) out no
  obtain ⟨nr,_,h⟩ := Extract.rests_spec (show S.Nodup from nd.filter _) hr
  match r with
  | [] => exact h.2.1 ok
  | x :: T =>
    obtain ⟨hx,ts⟩ := List.cons_subset.mp rs
    have hi := iso x hx
    by_cases nil : T = []
    · subst T; exact h.2.1 hi.2.1
    exact hi.2.2 T (List.Subset.trans ts sv) (List.nodup_cons.mp nr).1 nil h

private theorem count_isolates (V : List α) (F : List (List α)) :
    total V (fun A => (isolates V F A).length) = incidences V F := by
  suffices ∀ L : List α,
      total V (fun A => (L.filter fun x => decide (Isolated V F x A)).length) =
      (L.map (fun x => mass 1 1 V (Isolated V F x))).sum from this V
  intro L
  induction L with
  | nil =>
    simp only [List.filter_nil,List.map_nil,List.length_nil,List.sum_nil]
    induction V <;> simp_all [total]
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,← ih,← total_event,← total_add]
    congr 1
    funext A
    by_cases h : Isolated V F x A <;> simp [h,Nat.add_comm]

/-- At activity one the number of isolated incidences is at most the
total occupation, by switching each isolated vertex to occupied. -/
theorem incidences_le [DecidableEq α] (nd : V.Nodup) (F : List (List α)) :
    incidences V F ≤ used V F := by
  rw [← used_hits nd]
  apply MinimalCover.Mixture.sum_le_sum
  intro x hx
  have m := move 1 1 nd (T := [x]) (by simp) (by simp [hx])
    (g := free F) (fun _ _ s _ => free_down F s)
  simp only [Nat.one_pow,Nat.one_mul] at m
  unfold hit
  rw [← m]
  exact mass_mono 1 1 V fun A h => ⟨by simp [Away,h.1],h.2.1⟩

theorem twice_incidences [DecidableEq α] {f : Nat} (nd : V.Nodup)
    (bound : ∀ B : List α, B.Nodup → B ⊆ V → free F B → B.length ≤ f) :
    2*incidences V F ≤ Z 1 1 V F * f := by
  have h : incidences V F + used V F ≤ f * Z 1 1 V F := by
    rw [← count_isolates,used,Z,← total_event,← total_add,← total_mul]
    apply total_le
    intro A sub
    by_cases ok : free F A
    · obtain ⟨n,s,fr⟩ := extend_isolates nd sub ok
      simpa [ok] using bound _ n s fr
    have emp : isolates V F A = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x _ h
      exact ok (free_down F (List.subset_cons_of_subset x (List.Subset.refl _))
        (of_decide_eq_true (p := Isolated V F x A) h).2.1)
    simp [ok,emp]
  rw [Nat.mul_comm _ f]
  have := incidences_le nd F
  omega

/-- n! for n = 2^|V| is a common denominator for every restriction. -/
def denominator (n : Nat) := orders (2^n)

private theorem divides_orders {d n : Nat} (p : 0 < d) (le : d ≤ n) : d ∣ orders n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [orders]
    by_cases eq : d = n+1
    · rw [eq]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem divides_denominator {n : Nat} (le : V.length ≤ n) (ok : free F []) :
    Z 1 1 V F ∣ denominator n := by
  have p : 0 < Z 1 1 V F := subsets_lower (B := []) (by simp) (by simp) ok
  have up : Z 1 1 V F ≤ 2^V.length := Nat.le_trans
    (mass_mono 1 1 V (g := free F) (h := fun _ => True) (fun _ _ => trivial))
    (Nat.le_of_eq (full 1 1 V))
  exact divides_orders p (Nat.le_trans up (Nat.pow_le_pow_right (by decide) le))

def idle (n : Nat) (F : List (List α)) (V : List α) :=
  (denominator n / Z 1 1 V F) * (2*incidences V F)

theorem idle_pay {n : Nat} (nd : V.Nodup) (le : V.length ≤ n) (ok : free F [])
    (four : ∀ e ∈ F, e.length ≤ 4) :
    denominator n * (V.map (excess V F)).sum ≤ Z 1 1 V F * idle n F V := by
  rw [idle,← Nat.mul_assoc,Nat.mul_div_cancel' (divides_denominator le ok)]
  apply Nat.mul_le_mul_left
  suffices ∀ L : List α, L ⊆ V → (L.map (excess V F)).sum ≤
      2*(L.map fun x => mass 1 1 V (Isolated V F x)).sum from this _ (List.Subset.refl _)
  intro L sub
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,sub⟩ := List.cons_subset.mp sub
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr
      (isolated_bound nd hx F four))) (ih sub)

theorem idle_upper [DecidableEq α] {n f : Nat} (nd : V.Nodup) (le : V.length ≤ n)
    (ok : free F [])
    (bound : ∀ B : List α, B.Nodup → B ⊆ V → free F B → B.length ≤ f) :
    idle n F V ≤ denominator n * f := by
  have h := Nat.mul_le_mul_left (denominator n / Z 1 1 V F) (twice_incidences nd bound)
  rw [← Nat.mul_assoc _ (Z 1 1 V F) f,Nat.div_mul_cancel (divides_denominator le ok)] at h
  exact h

end
end Erdos1206.Partition
