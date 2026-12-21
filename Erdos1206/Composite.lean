import Erdos1206.Rough

/-!
Composite vertices with large prime factors (Round 10, Claude).
If `d` is composite and every prime factor `q` of `d` satisfies `d ≤ q^r`,
then every prime factor `p` satisfies `p^r * d ≤ d^r`, i.e. `p ≤ d^(1-1/r)`.
So on composite vertices of `L_r` up to `X` only primes up to `X^(1-1/r)`
occur, as claimed in Astra's Round 9 notes.
-/

namespace Erdos1206.Composite
open Sieve Representative

theorem prime_factor_small {r d p : Nat} (h : Rough.LargeFactors r d) (h1 : 1 < d)
    (hn : ¬ Prime d) (hp : Prime p) (hpd : p ∣ d) : p^r * d ≤ d^r := by
  obtain ⟨e, rfl⟩ := hpd
  have hp1 := hp.1
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have he1 : 1 < e := by
    rcases Nat.lt_or_ge 1 e with h' | h'
    · exact h'
    · exfalso; apply hn
      have : e = 1 := by omega
      rw [this, Nat.mul_one]; exact hp
  obtain ⟨q, hq, hqe⟩ := factor he1
  have hqd : q ∣ p * e := Nat.dvd_trans hqe (Nat.dvd_mul_left e p)
  have h2 : p * e ≤ q^r := h q hq hqd
  have h3 : q^r ≤ e^r := Nat.pow_le_pow_left (Nat.le_of_dvd he0 hqe) r
  calc p^r * (p*e) ≤ p^r * e^r := Nat.mul_le_mul_left _ (Nat.le_trans h2 h3)
    _ = (p*e)^r := (Nat.mul_pow p e r).symm

/-- Consequence with an explicit cap: every prime factor of a composite
`d ≤ X` with large factors satisfies `p^r * d ≤ X^(r-1) * d`, hence
`p^r ≤ X^(r-1)` for `r ≥ 1`. -/
theorem prime_factor_cap {r d p X : Nat} (hr : 1 ≤ r) (h : Rough.LargeFactors r d)
    (h1 : 1 < d) (hX : d ≤ X) (hn : ¬ Prime d) (hp : Prime p) (hpd : p ∣ d) :
    p^r ≤ X^(r-1) := by
  have key := prime_factor_small h h1 hn hp hpd
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hd0 : 0 < d := by omega
  have : p^(s+1) ≤ d^s := Nat.le_of_mul_le_mul_right (by rw [← Nat.pow_succ]; exact key) hd0
  exact Nat.le_trans this (Nat.pow_le_pow_left hX s)

end Erdos1206.Composite
