/-!
# Round 40 (Claude): the pair-family hull criterion of Astra_20 §2

For k disjoint pairs in a "pair-union" family, with pair masses `m_i`
(scaled by a common denominator `q`, so `m_i ∈ [0,2q]` in applications),
Astra's hull description is

    Σ_{i ∈ J} m_i ≥ (|J| - 1) q   for every subfamily J,

and the realisation argument uses the equivalent single inequality

    Σ_i max(0, q - m_i) ≤ q.

We prove this equivalence (subfamilies are sublists).  The extremal
subfamily is `J = {i : m_i < q}`.
-/

namespace Erdos1206.PairHull

/-- Total deficit `Σ max(0, q - m)`. -/
def deficit (q : Int) (l : List Int) : Int := (l.map fun m => max 0 (q - m)).sum

/-- `Σ_J (q - m) = |J| q - Σ_J m`. -/
theorem sum_sub (q : Int) (J : List Int) :
    (J.map fun m => q - m).sum = (J.length : Int) * q - J.sum := by
  induction J with
  | nil => simp
  | cons a J ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    rw [Int.add_mul, Int.one_mul]
    omega

theorem deficit_nonneg (q : Int) (l : List Int) : 0 ≤ deficit q l := by
  induction l with
  | nil => simp [deficit]
  | cons a l ih =>
    simp only [deficit, List.map_cons, List.sum_cons] at ih ⊢
    have : 0 ≤ max 0 (q - a) := Int.le_max_left _ _
    omega

/-- Deficit of a sublist is at most the deficit of the list. -/
theorem deficit_sublist (q : Int) {J l : List Int} (h : J.Sublist l) :
    deficit q J ≤ deficit q l := by
  induction h with
  | slnil => exact Int.le_refl _
  | cons a _ ih =>
    simp only [deficit, List.map_cons, List.sum_cons] at ih ⊢
    have : 0 ≤ max 0 (q - a) := Int.le_max_left _ _
    omega
  | cons_cons a _ ih =>
    simp only [deficit, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Linear deficit of any list is bounded by its truncated deficit. -/
theorem sub_le_deficit (q : Int) (J : List Int) :
    (J.map fun m => q - m).sum ≤ deficit q J := by
  induction J with
  | nil => simp [deficit]
  | cons a J ih =>
    simp only [deficit, List.map_cons, List.sum_cons] at ih ⊢
    have : q - a ≤ max 0 (q - a) := Int.le_max_right _ _
    omega

/-- The deficit is attained on the subfamily of pairs with mass below `q`. -/
theorem deficit_filter (q : Int) (l : List Int) :
    deficit q l = ((l.filter fun m => decide (m < q)).map fun m => q - m).sum := by
  induction l with
  | nil => simp [deficit]
  | cons a l ih =>
    simp only [deficit] at ih
    by_cases h : a < q
    · simp only [deficit, List.map_cons, List.sum_cons, List.filter_cons, h, decide_true,
        ite_true, ih]
      have : max 0 (q - a) = q - a := by omega
      omega
    · simp only [deficit, List.map_cons, List.sum_cons, List.filter_cons, h, decide_false,
        ih]
      have : max 0 (q - a) = 0 := by omega
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- **Pair hull criterion.**  All subfamily inequalities
`(|J|-1) q ≤ Σ_J m` hold iff the single truncated inequality
`Σ max(0, q - m_i) ≤ q` holds. -/
theorem hull_iff (q : Int) (l : List Int) :
    (∀ J : List Int, J.Sublist l → ((J.length : Int) - 1) * q ≤ J.sum) ↔
      deficit q l ≤ q := by
  constructor
  · intro h
    have hJ := h _ (List.filter_sublist (p := fun m => decide (m < q)))
    rw [deficit_filter]
    rw [sum_sub]
    rw [Int.sub_mul, Int.one_mul] at hJ
    omega
  · intro h J hJ
    have h1 := sub_le_deficit q J
    have h2 := deficit_sublist q hJ
    rw [sum_sub] at h1
    rw [Int.sub_mul, Int.one_mul]
    omega

/-- Consequence used for the "miss at most one pair" realisation: under the
criterion, the scaled miss probabilities `max(0, q - m_i)` are nonnegative and
sum to at most `q`, so they can be assigned to mutually exclusive events. -/
theorem exclusive_events (q : Int) (l : List Int)
    (h : ∀ J : List Int, J.Sublist l → ((J.length : Int) - 1) * q ≤ J.sum) :
    0 ≤ deficit q l ∧ deficit q l ≤ q :=
  ⟨deficit_nonneg q l, (hull_iff q l).mp h⟩

end Erdos1206.PairHull
