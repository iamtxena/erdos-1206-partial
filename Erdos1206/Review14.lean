import Erdos1206.Rulings

/-!
Round 14 checks on Astra_07 §§1, 3.

* `content_sq_dvd_four_det`: for a binary form with matrix
  `[[a,b],[b,c]]`, a common divisor g of `a, c, 2b` has `g² ∣ 4·det`.
* `content_sq_not_dvd_det`: the factor 4 is needed. The literal claim
  "content squared divides the determinant" fails for `2x²+2xy+2y²`.
* `dvd_two_mul_of_sq_dvd`: still, if `g² ∣ 4·D₀·s²` with `D₀` squarefree,
  then `g ∣ 2s`. This is the bound `≤ 2s` actually used in §3.
* `index_reduction`: `(d₀+d₁+d₂+d₃)² ≤ 4(d₀²+d₁²+d₂²+d₃²)` (§3, same-index pairs).
* `tagCount`: exact counts H(ℓ) of `n(x+3y)=1`, `n=x²+3y²≠0` mod ℓ, at 7, 13 and 37.
-/
namespace Erdos1206.Review14
open Rulings

theorem content_sq_dvd_four_det {g : Int} (F : Bin) (ha : g ∣ F.a) (hc : g ∣ F.c)
    (hb : g ∣ 2*F.b) : g^2 ∣ 4*det F := by
  obtain ⟨a,ea⟩ := ha
  obtain ⟨c,ec⟩ := hc
  obtain ⟨b,eb⟩ := hb
  refine ⟨4*a*c - b^2, ?_⟩
  have : 4*det F = 4*F.a*F.c - (2*F.b)^2 := by simp only [det]; grind
  rw [this, ea, ec, eb]; grind

theorem content_sq_not_dvd_det :
    ∃ F : Bin, (2:Int) ∣ F.a ∧ (2:Int) ∣ F.c ∧ (2:Int) ∣ 2*F.b ∧ ¬ (2:Int)^2 ∣ det F :=
  ⟨⟨2,1,2⟩, by decide, by decide, by decide, by simp only [det]; decide⟩

/-- Squarefree in the sense used here (no Mathlib). -/
def SqFree (D : Nat) : Prop := ∀ k, k*k ∣ D → k = 1

theorem dvd_two_mul_of_sq_dvd {g D s : Nat} (hD : SqFree D) (hs : 0 < s)
    (h : g^2 ∣ 4*D*s^2) : g ∣ 2*s := by
  have h2 : 0 < 2*s := by omega
  let e := Nat.gcd g (2*s)
  have he : 0 < e := Nat.gcd_pos_of_pos_right _ h2
  have cop := Nat.coprime_div_gcd_div_gcd he
  let g' := g / e
  let t := 2*s / e
  have hg : g = g' * e := (Nat.div_mul_cancel (Nat.gcd_dvd_left g (2*s))).symm
  have ht : 2*s = t * e := (Nat.div_mul_cancel (Nat.gcd_dvd_right g (2*s))).symm
  have key : g'^2 ∣ t^2 * D := by
    have hh : 4*D*s^2 = (t^2*D)*e^2 := by
      have : 4*D*s^2 = D*(2*s)^2 := by grind
      rw [this, ht]; grind
    have h' : (g'^2) * e^2 ∣ (t^2 * D) * e^2 := by
      have : g'^2*e^2 = g^2 := by rw [hg]; grind
      rw [this, ← hh]; exact h
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos he) h'
  have hgD : g'^2 ∣ D := (Nat.Coprime.pow 2 2 cop).dvd_of_dvd_mul_left key
  have hu : g' = 1 := hD g' (by rw [← Nat.pow_two]; exact hgD)
  rw [hg, hu, Nat.one_mul]
  exact Nat.gcd_dvd_right g (2*s)

theorem index_reduction (d₀ d₁ d₂ d₃ : Int) :
    (d₀+d₁+d₂+d₃)^2 ≤ 4*(d₀^2+d₁^2+d₂^2+d₃^2) := by
  have e : 4*(d₀^2+d₁^2+d₂^2+d₃^2) - (d₀+d₁+d₂+d₃)^2 =
      (d₀-d₁)^2+(d₀-d₂)^2+(d₀-d₃)^2+(d₁-d₂)^2+(d₁-d₃)^2+(d₂-d₃)^2 := by grind
  have n (x : Int) : 0 ≤ x^2 := by
    rw [show x^2 = x*x by grind]
    rcases Int.le_total 0 x with h|h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      rw [Int.neg_mul_neg] at this; exact this
  have := n (d₀-d₁); have := n (d₀-d₂); have := n (d₀-d₃)
  have := n (d₁-d₂); have := n (d₁-d₃); have := n (d₂-d₃)
  omega

/-- H(ℓ): number of (x,y) mod ℓ with n = x²+3y² ≠ 0 and n(x+3y) ≡ 1. -/
def tagCount (l : Nat) : Nat :=
  ((List.range l).flatMap fun x => (List.range l).map fun y => (x,y)).countP
    fun xy => (xy.1*xy.1+3*xy.2*xy.2) % l != 0 &&
      ((xy.1*xy.1+3*xy.2*xy.2)*(xy.1+3*xy.2)) % l == 1

set_option maxRecDepth 100000 in
/-- At the split primes 7 and 13, H = 6 = 2κ, so the tag count (H-2κ)m² is zero. -/
theorem tagCount_seven : tagCount 7 = 6 := by decide
set_option maxRecDepth 100000 in
theorem tagCount_thirteen : tagCount 13 = 6 := by decide
set_option maxRecDepth 100000 in
theorem tagCount_seventeen : tagCount 17 = 17 := by decide
set_option maxRecDepth 100000 in
theorem tagCount_nineteen : tagCount 19 = 24 := by decide
set_option maxRecDepth 100000 in
/-- At 37 the split value H = 24 gives the smallest ℓ·(tag fraction) ≈ 0.436 seen. -/
theorem tagCount_thirtyseven : tagCount 37 = 24 := by decide

end Erdos1206.Review14
