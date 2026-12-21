import Erdos1206.SharedPrime

/-!
Round 74 (Claude): elementary size facts behind the outer ranges of R73 (267)
and the label uniqueness on the large-prime population V_X.

* `four_norm_left/right`: 4N(x,y) = 3x² + (x-2y)² = 3y² + (2x-y)².
* `norm_lower`: 3·max(|x|,|y|)² ≤ 4N(x,y), so N(ξ) ≫ Y².
* `cube_sum_lower`: 3|x+y|·|x|² ≤ 4|x³+y³| (both entries), giving |x+y| ≪ S³/Y².
* `norm_ge_cube`: p³ ∣ N(x,y) with (x,y) ≠ 0 forces p³ ≤ N(x,y), so Y ≫ p^{3/2}.
* `label_unique`: an integer n ≤ X has at most one prime factor p with X < p².
* `d0_dvd_form`: the d₀ ∣ F_λ(r) step of the large-e range.
-/
namespace Erdos1206.SharedRanges
open Sieve Eisenstein

theorem sq_nonneg' (a : Int) : 0 ≤ a^2 := by
  rw [← Int.natAbs_pow_two]; exact Int.pow_nonneg (Int.natCast_nonneg _)

theorem four_norm_left (x y : Int) : 4*norm (x,y) = 3*x^2 + (x-2*y)^2 := by
  simp only [norm]; grind

theorem four_norm_right (x y : Int) : 4*norm (x,y) = 3*y^2 + (2*x-y)^2 := by
  simp only [norm]; grind

theorem norm_nonneg (x y : Int) : 0 ≤ norm (x,y) := by
  have := four_norm_left x y
  have := sq_nonneg' x
  have := sq_nonneg' (x-2*y)
  omega

theorem norm_lower (x y : Int) : 3*x^2 ≤ 4*norm (x,y) ∧ 3*y^2 ≤ 4*norm (x,y) := by
  have := four_norm_left x y
  have := four_norm_right x y
  have := sq_nonneg' (x-2*y)
  have := sq_nonneg' (2*x-y)
  omega

private theorem factor (x y : Int) : x^3+y^3 = (x+y)*norm (x,y) := by
  simp only [norm]; grind

/-- The R73 bound on the linear factor, on the side of either entry. -/
theorem cube_sum_lower (x y : Int) :
    3*(x+y).natAbs*x.natAbs^2 ≤ 4*(x^3+y^3).natAbs ∧
    3*(x+y).natAbs*y.natAbs^2 ≤ 4*(x^3+y^3).natAbs := by
  have hn := norm_nonneg x y
  obtain ⟨l1,l2⟩ := norm_lower x y
  have e : (x^3+y^3).natAbs = (x+y).natAbs * (norm (x,y)).natAbs := by
    rw [factor, Int.natAbs_mul]
  have cx : ((x.natAbs^2 : Nat) : Int) = x^2 := by
    rw [Int.natCast_pow]; exact Int.natAbs_pow_two x
  have cy : ((y.natAbs^2 : Nat) : Int) = y^2 := by
    rw [Int.natCast_pow]; exact Int.natAbs_pow_two y
  have cn : ((norm (x,y)).natAbs : Int) = norm (x,y) := Int.natAbs_of_nonneg hn
  have bx : 3*x.natAbs^2 ≤ 4*(norm (x,y)).natAbs := by omega
  have by' : 3*y.natAbs^2 ≤ 4*(norm (x,y)).natAbs := by omega
  rw [e]
  constructor
  · calc 3*(x+y).natAbs*x.natAbs^2 = (x+y).natAbs*(3*x.natAbs^2) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 3]
      _ ≤ (x+y).natAbs*(4*(norm (x,y)).natAbs) := Nat.mul_le_mul_left _ bx
      _ = 4*((x+y).natAbs*(norm (x,y)).natAbs) := by
          rw [← Nat.mul_assoc, Nat.mul_comm _ 4, Nat.mul_assoc]
  · calc 3*(x+y).natAbs*y.natAbs^2 = (x+y).natAbs*(3*y.natAbs^2) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 3]
      _ ≤ (x+y).natAbs*(4*(norm (x,y)).natAbs) := Nat.mul_le_mul_left _ by'
      _ = 4*((x+y).natAbs*(norm (x,y)).natAbs) := by
          rw [← Nat.mul_assoc, Nat.mul_comm _ 4, Nat.mul_assoc]

/-- The norm vanishes only at the origin. -/
theorem norm_pos {x y : Int} (h : x ≠ 0 ∨ y ≠ 0) : 0 < norm (x,y) := by
  have := four_norm_left x y
  have := sq_nonneg' (x-2*y)
  rcases h with h | h
  · have : 0 < x^2 := by
      rw [← Int.natAbs_pow_two]
      exact Int.pow_pos (by have := Int.natAbs_pos.mpr h; omega)
    omega
  · have := four_norm_right x y
    have := sq_nonneg' (2*x-y)
    have : 0 < y^2 := by
      rw [← Int.natAbs_pow_two]
      exact Int.pow_pos (by have := Int.natAbs_pos.mpr h; omega)
    omega

/-- `N(ξ) ≥ p³` in the outer-range argument. -/
theorem norm_ge_cube {p : Nat} {x y : Int} (h : x ≠ 0 ∨ y ≠ 0)
    (d : (p:Int)^3 ∣ norm (x,y)) : (p:Int)^3 ≤ norm (x,y) :=
  Int.le_of_dvd (norm_pos h) d

private theorem coprime_of_primes {p q : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q) :
    Nat.Coprime p q := by
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with h | h
  · exact h
  · exact absurd (hp.eq hq (h ▸ Nat.gcd_dvd_right p q)) ne

/-- A vertex of `V_X` carries exactly one large prime label. -/
theorem label_unique {p q n X : Nat} (hp : Prime p) (hq : Prime q)
    (dp : p ∣ n) (dq : q ∣ n) (pos : 0 < n) (le : n ≤ X)
    (bp : X < p^2) (bq : X < q^2) : p = q := by
  apply Classical.byContradiction
  intro ne
  have hm : p*q ≤ n := Nat.le_of_dvd pos ((coprime_of_primes hp hq ne).mul_dvd_of_dvd_of_dvd dp dq)
  rcases Nat.le_total p q with h | h
  · have : p*p ≤ p*q := Nat.mul_le_mul_left _ h
    rw [Nat.pow_two] at bp; omega
  · have : q*q ≤ p*q := Nat.mul_le_mul_right _ h
    rw [Nat.pow_two] at bq; omega

/-- Large-e range: a divisor of `d` prime to `g` divides `F_λ(r)` by (268). -/
theorem d0_dvd_form {d0 d g F A : Int} (hd : d0 ∣ d) (cop : Int.gcd d0 (4*g) = 1)
    (eq : d*A = 4*g*F) : d0 ∣ F := by
  have h : d0 ∣ 4*g*F := eq ▸ Int.dvd_mul_of_dvd_left hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs]
  exact Nat.Coprime.dvd_of_dvd_mul_left (k := d0.natAbs) cop h

end Erdos1206.SharedRanges
