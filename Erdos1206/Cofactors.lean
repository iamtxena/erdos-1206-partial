import Erdos1206.Families

/-!
Explicit counting of cofactors for the cofactor packing bound.

`count Q X` is the number of `r ∈ [1,X]` coprime to `Q`. For positive
`Q` its increments are periodic, so `count Q (k*Q) = k * count Q Q`, and therefore
`(X/Q) * count Q Q ≤ count Q X ≤ (X/Q + 1) * count Q Q`.
(`count Q Q` is Euler's totient of `Q`; we never need that name.)
The periodic error is bounded by `count Q Q ≤ Q`, independently of `N`.
`Erdos1206.Nested` also proves the inclusion-exclusion estimate for
products of distinct primes.

`cubeSidon_cofactor_explicit` combines this with
`cubeSidon_cofactor_bound` for the canonical cofactor list
`R = {r ≤ N : gcd(r,Q) = 1}`.  `cubeSidon_nested` specialises to a nested
packing given by a finite list of rows with heights, and
`cubeSidon_1729_two_stage` is a concrete dynamic (two-stage) instance.
-/
namespace Erdos1206.Cofactors

open Families

/-- Number of `r ∈ [1,X]` coprime to `Q`. -/
def count (Q X : Nat) : Nat := ((List.range' 1 X).filter fun r => decide (Nat.Coprime r Q)).length

theorem window (Q k : Nat) :
    ((List.range' (1 + k*Q) Q).filter fun r => decide (Nat.Coprime r Q)).length = count Q Q := by
  have e : List.range' (1 + k*Q) Q = (List.range' 1 Q).map (k*Q + ·) := by
    rw [List.map_add_range']; congr 1; omega
  rw [e, List.filter_map, List.length_map]
  unfold count
  congr 2
  funext r
  simp only [Function.comp_def, Nat.Coprime]
  congr 2
  rw [Nat.add_comm, Nat.mul_comm, Nat.gcd_add_mul_left_left]

theorem count_append (Q X Y : Nat) :
    count Q (X + Y) =
      count Q X + ((List.range' (1 + X) Y).filter fun r => decide (Nat.Coprime r Q)).length := by
  unfold count
  have := (List.range'_append (s := 1) (m := X) (n := Y) (step := 1))
  rw [Nat.one_mul] at this
  rw [← this, List.filter_append, List.length_append]

theorem count_mul (Q k : Nat) : count Q (k*Q) = k * count Q Q := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.succ_mul, count_append, window, ih, Nat.succ_mul]

theorem count_mono (Q : Nat) {X Y : Nat} (h : X ≤ Y) : count Q X ≤ count Q Y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [count_append]
  omega

theorem count_lower (Q X : Nat) : X / Q * count Q Q ≤ count Q X := by
  rw [← count_mul]
  exact count_mono Q (Nat.div_mul_le_self X Q)

theorem count_upper (Q X : Nat) (hQ : 0 < Q) : count Q X ≤ (X / Q + 1) * count Q Q := by
  rw [← count_mul]
  apply count_mono
  have := Nat.lt_div_mul_add (a := X) hQ
  rw [Nat.succ_mul]
  omega

theorem count_le_self (Q X : Nat) : count Q X ≤ X := by
  unfold count
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Canonical list of cofactors. -/
def cofactors (Q N : Nat) : List Nat := (List.range' 1 N).filter fun r => decide (Nat.Coprime r Q)

theorem cofactors_nodup (Q N : Nat) : (cofactors Q N).Nodup :=
  (List.nodup_range' (s := 1) (n := N)).filter _

theorem mem_cofactors {Q N r : Nat} (h : r ∈ cofactors Q N) : 1 ≤ r ∧ r ≤ N ∧ Nat.Coprime r Q := by
  unfold cofactors at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  have := List.mem_range'_1.mp h1
  exact ⟨this.1, by omega, of_decide_eq_true h2⟩

/-- The cofactors with `j*r ≤ N` are exactly those up to `N/j`. -/
theorem cofactors_height (Q N j : Nat) (hj : 0 < j) :
    ((cofactors Q N).filter fun r => decide (j*r ≤ N)).length = count Q (N / j) := by
  unfold cofactors count
  rw [List.filter_filter]
  have hle : N / j ≤ N := Nat.div_le_self N j
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have split := (List.range'_append (s := 1) (m := N / j) (n := d) (step := 1))
  rw [Nat.one_mul, ← hd] at split
  rw [← split, List.filter_append, List.length_append]
  have first : (List.range' 1 (N / j)).filter (fun r => decide (j*r ≤ N) && decide (Nat.Coprime r Q))
      = (List.range' 1 (N / j)).filter (fun r => decide (Nat.Coprime r Q)) := by
    apply List.filter_congr
    intro r hr
    have := List.mem_range'_1.mp hr
    have : j*r ≤ N := by
      have := (Nat.le_div_iff_mul_le hj).mp (show r ≤ N / j by omega)
      rw [Nat.mul_comm]; exact this
    simp [this]
  have second : (List.range' (1 + N / j) d).filter
      (fun r => decide (j*r ≤ N) && decide (Nat.Coprime r Q)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have := List.mem_range'.mp hr
    have : ¬ j*r ≤ N := by
      intro h
      have := (Nat.le_div_iff_mul_le hj).mpr (by rw [Nat.mul_comm]; exact h)
      omega
    simp [this]
  rw [first, second]
  simp

end Erdos1206.Cofactors
