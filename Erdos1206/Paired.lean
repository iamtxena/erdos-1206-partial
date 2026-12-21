import Erdos1206.Families

/-!
Finite ingredients for the proposed improvement below 2/3.
The analytic estimates for the signed deficits are still on paper.
-/
namespace Erdos1206.Paired
open Families

def four : Family := [(567,2373),(749,2387),(1985,2759),(27057,27063)]

theorem four_valid : Valid four ∧ (bases four).Nodup := by
  unfold Valid Compatible
  decide +kernel

/-- Each upper interval (x/54000,x/48000] lies in one of the selected
bands (1/(2·4^j),1/4^j]. Each of the two lists is internally disjoint. -/
def layer1 : List Nat := [567,749,1985,2373,2759,27057]
def layer2 : List Nat := [2387,27063]

theorem layers :
    (∀ x ∈ bases four, x ∈ layer1 ++ layer2) ∧
    (∀ x ∈ bases four, x%2 = 1 ∧ ∃ j ∈ List.range 4, 54000 ≤ 2*4^j*x ∧ 4^j*x ≤ 48000) ∧
    (∀ L ∈ [layer1,layer2], ∀ x ∈ L, ∀ y ∈ L, x < y → 54000*x ≤ 48000*y) := by
  decide +kernel

/-- Clear denominators in the transfer of a deficit to multiples of
5·3^v. A and A' are the component with residues 1 below and 2 above
for all scales and those prime to 5. Their difference B is the opposite
component after dividing multiples of 5 by 5. E and D apply to scales
prime to 5 and divisible by 5 respectively. The tail weight is 1/z. -/
theorem transfer {A A' B E D T z : Int} (hz : 1 ≤ z) (ha : 0 ≤ A)
    (he : 0 ≤ E) (ha' : A' ≤ E) (hb : B = A-A') (ht : z*T+B ≤ z*D) :
    T ≤ D+E := by
  have := Int.mul_le_mul_of_nonneg_right hz he
  apply Int.le_of_mul_le_mul_left _ (show 0 < z by omega)
  rw [Int.mul_add]
  omega

/-- Charge the 3-adic tail at cost 1/z on the part excluding the
interchanging prime. The factor z is 3^(v-1) for the v-th tail. -/
theorem transfer_weighted {A A' B E D T z : Int} (ha : 0 ≤ A)
    (ha' : A' ≤ E) (hb : B = A-A') (ht : z*T+B ≤ z*D) :
    z*T ≤ z*D+E := by omega

/-- Average over the six orders of the three auxiliary primes.
At the empty support the extra charge occurs eighteen times. On
a singleton it occurs six times, on a pair twice, on the full set
never. D0,...,D3 are the nonnegative totals by support size. -/
theorem three_primes {D0 D1 D2 D3 T z : Int}
    (h0 : 0 ≤ D0) (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (h3 : 0 ≤ D3)
    (hz : 3 ≤ z)
    (ht : 6*z*T ≤ 6*z*(D1+D2+D3) + 18*D0+6*D1+2*D2) :
    3*T ≤ 4*(D0+D1+D2+D3) := by
  by_cases h : T ≤ D1+D2+D3
  · omega
  have hh := Int.mul_le_mul_of_nonneg_right hz (show 0 ≤ T-(D1+D2+D3) by omega)
  grind

/-- The enlarged intervals (x/54114,x/47936] all lie in selected
upper bands. Only the two indicated pairs can overlap. -/
theorem overlap :
    (∀ x ∈ bases four, ∃ j ∈ List.range 4, 54114 ≤ 2*4^j*x ∧ 4^j*x ≤ 47936) ∧
    (∀ x ∈ bases four, ∀ y ∈ bases four, x < y → 47936*y < 54114*x →
      (x = 2373 ∧ y = 2387) ∨ (x = 27057 ∧ y = 27063)) ∧
    2373 = 3*7*113 ∧ 27057 = 3*311*29 ∧ 2387 = 31*77 ∧ 27063 = 9*31*97 ∧
    567 = 81*7 ∧ 113%3 = 2 ∧ 29%3 = 2 ∧ 7%31 ≠ 0 ∧ 311%31 ≠ 0 := by
  decide +kernel

/-- The deficit coefficient after applying the charge and the identity
sum D = 2(2/3-density). The interval length is 1/47936 - 1/54114. -/
theorem gain :
    30*(5*11*17-4*10*16)*5797 = 1770*(31*5*11*17) ∧
    (54114-47936)*1770*3*10024978971392 = 2733765*54114*47936*5797*8 := by
  decide +kernel

end Erdos1206.Paired
