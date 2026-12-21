namespace Erdos1206
namespace SeedColour

/-- 2-adic valuation (core only). -/
def v2 (n : Nat) : Nat := if 0 < n ∧ n % 2 = 0 then v2 (n / 2) + 1 else 0
decreasing_by omega

/-- 3-adic valuation (core only). -/
def v3 (n : Nat) : Nat := if 0 < n ∧ n % 3 = 0 then v3 (n / 3) + 1 else 0
decreasing_by omega

/-- The colour of R101 (399): `v₂ + v₃`, read mod 4. -/
def col (n : Nat) : Nat := v2 n + v3 n

theorem v2_two {d : Nat} (hd : 0 < d) : v2 (2 * d) = v2 d + 1 := by
  rw [v2]; split
  · rw [show 2 * d / 2 = d by omega]
  · omega

theorem v3_three {d : Nat} (hd : 0 < d) : v3 (3 * d) = v3 d + 1 := by
  rw [v3]; split
  · rw [show 3 * d / 3 = d by omega]
  · omega

theorem v2_three (d : Nat) : v2 (3 * d) = v2 d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    unfold v2
    split <;> split
    · rw [show 3 * d / 2 = 3 * (d / 2) by omega, ih _ (by omega)]
    · omega
    · omega
    · rfl

theorem v2_five (d : Nat) : v2 (5 * d) = v2 d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    unfold v2
    split <;> split
    · rw [show 5 * d / 2 = 5 * (d / 2) by omega, ih _ (by omega)]
    · omega
    · omega
    · rfl

theorem v3_two (d : Nat) : v3 (2 * d) = v3 d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    unfold v3
    split <;> split
    · rw [show 2 * d / 3 = 2 * (d / 3) by omega, ih _ (by omega)]
    · omega
    · omega
    · rfl

theorem v3_five (d : Nat) : v3 (5 * d) = v3 d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    unfold v3
    split <;> split
    · rw [show 5 * d / 3 = 5 * (d / 3) by omega, ih _ (by omega)]
    · omega
    · omega
    · rfl

/-- Colour of each seed multiplier of R99/R101: 1 ↦ 0, 9 ↦ 2, 10 ↦ 1, 12 ↦ 3. -/
def seedCol : Nat → Nat
  | 9 => 2
  | 10 => 1
  | 12 => 3
  | _ => 0

def Seed (a : Nat) : Prop := a = 1 ∨ a = 9 ∨ a = 10 ∨ a = 12

theorem col_seed {d a : Nat} (hd : 0 < d) (ha : Seed a) :
    col (d * a) = col d + seedCol a := by
  unfold col
  rcases ha with rfl | rfl | rfl | rfl
  · simp [seedCol]
  · rw [show d * 9 = 3 * (3 * d) by omega, v2_three, v2_three,
      v3_three (by omega), v3_three hd]; simp [seedCol]; omega
  · rw [show d * 10 = 2 * (5 * d) by omega, v2_two (by omega), v2_five,
      v3_two, v3_five]; simp [seedCol]; omega
  · rw [show d * 12 = 2 * (2 * (3 * d)) by omega, v2_two (by omega), v2_two (by omega),
      v2_three, v3_two, v3_two, v3_three hd]; simp [seedCol]; omega

/-- R101 (399), H/4 step: two seed rows `d·{1,9,10,12}` and `d'·{1,9,10,12}` whose
scales have the same colour `v₂+v₃ (mod 4)` are equal or vertex-disjoint. -/
theorem seed_disjoint {d d' a b : Nat} (hd : 0 < d) (hd' : 0 < d')
    (ha : Seed a) (hb : Seed b) (hc : col d % 4 = col d' % 4)
    (hx : d * a = d' * b) : a = b ∧ d = d' := by
  have e := col_seed hd ha
  rw [hx, col_seed hd' hb] at e
  have hab : a = b := by
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [seedCol] at e ⊢ <;> omega
  subst hab
  refine ⟨rfl, ?_⟩
  have : 0 < a := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  exact Nat.eq_of_mul_eq_mul_right this hx

end SeedColour
end Erdos1206
