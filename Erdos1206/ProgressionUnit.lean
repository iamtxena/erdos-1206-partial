import Erdos1206.ProgressionGap

/-!
Sharp threshold in a reduced class when 3 does not divide the step.
For n=3 the candidate remainders J=4,5 fail at 11 and 5 respectively.
At J=6 the conic splits as (x-2y)(x+2y)=84m².
-/
namespace Erdos1206.ProgressionGap

private theorem sq_res (p x : Nat) : ∃ t, x^2 = (x%p)^2+p*t := by
  refine ⟨(x/p)*(x+x%p),?_⟩
  have := Nat.mod_add_div x p
  grind

private theorem impossible {a m x s p : Nat} (ha : m.Coprime a) (hs : s = 2*a+m*x)
    (hp : 2 < p) (hm : p ∣ m) (hd : p ∣ s) : False := by
  have hc : p.Coprime a := ha.coprime_dvd_left hm
  have hh : p ∣ 2*a := (Nat.dvd_add_iff_left (Nat.dvd_trans hm (Nat.dvd_mul_right _ x))).mpr
    (by rwa [← hs])
  exact Nat.not_le_of_lt hp (Nat.le_of_dvd (by decide) (hc.dvd_of_dvd_mul_right hh))

private theorem no_four {a m x y s : Nat} (ha : m.Coprime a) (hs : s = 2*a+m*x)
    (e : 2*x^2 = 11*y^2+196*m^2) (f : 4*s = 36*m^2+3*y^2) : False := by
  have table : ∀ i, i < 11 → ∀ j, j < 11 → 2*i^2%11 = 196*j^2%11 →
      i = 0 ∧ j = 0 := by decide
  obtain ⟨u,hu⟩ := sq_res 11 x
  obtain ⟨v,hv⟩ := sq_res 11 m
  have h := table (x%11) (by omega) (m%11) (by omega) (by omega)
  obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero h.1
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero h.2
  apply impossible ha hs (by decide : 2 < 11) ⟨t,ht⟩
  rw [hw,ht,Nat.mul_pow,Nat.mul_pow] at e
  rw [ht,Nat.mul_pow] at f
  omega

private theorem no_five {a m x y s : Nat} (ha : m.Coprime a) (hs : s = 2*a+m*x)
    (e : 5*x^2 = 23*y^2+446*m^2) (f : 5*s = 36*m^2+3*y^2) : False := by
  have table : ∀ i, i < 5 → ∀ j, j < 5 → (23*i^2+446*j^2)%5 = 0 →
      i = 0 ∧ j = 0 := by decide
  obtain ⟨u,hu⟩ := sq_res 5 y
  obtain ⟨v,hv⟩ := sq_res 5 m
  have h := table (y%5) (by omega) (m%5) (by omega) (by omega)
  obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero h.1
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero h.2
  apply impossible ha hs (by decide : 2 < 5) ⟨t,ht⟩
  rw [hw,ht,Nat.mul_pow,Nat.mul_pow] at f
  omega

private theorem large {a b m x s : Nat} (ha : 0 < a) (hb : b = a+m*x)
    (hs : s = a+b) (h : 8*s+36*m^2 ≤ x^2) :
    8*m^2*b+36*m^4 < b^2 := by
  have h1 := Nat.pow_lt_pow_left (show m*x < b by omega) (by decide : 2 ≠ 0)
  have h2 := Nat.mul_le_mul_left (m^2) h
  have h3 := Nat.mul_le_mul_left (m^2) (show b ≤ s by omega)
  grind

/-- For 3 ∤ m the positive root of the bound is (4 + √52)m². -/
theorem unit_bound {a b m x y s n J : Nat} (ha : 0 < a) (hc : m.Coprime a)
    (hb : b = a+m*x) (hs : s = a+b) (hm : 0 < m) (ht : ¬ 3 ∣ m)
    (hn : 0 < n) (hj : 0 < J) (hd : 3 ∣ m ∨ 3 ∣ n)
    (e : x^2 = y^2+2*n*s+4*n^2*m^2+2*m^2*J) (f : 3*s*J = n*(4*n^2*m^2+3*y^2)) :
    8*m^2*b+36*m^4 < b^2 := by
  have h3 := hd.resolve_left ht
  by_cases hn' : n = 3
  case neg =>
    apply large ha hb hs
    have := Nat.mul_le_mul_right s (show 6 ≤ n by omega)
    have := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left (show 6 ≤ n by omega) 2)
    grind
  subst n
  have h1 : s*J = 36*m^2+3*y^2 := by grind
  have h2 : x^2 = y^2+6*s+36*m^2+2*(m^2*J) := by grind
  by_cases h : J ≤ 3
  · have hJ := Nat.mul_le_mul_left s h
    have hS : 12*m^2 ≤ s := by omega
    have hX : 114*m^2 ≤ x^2 := by
      by_cases hj3 : J = 3
      · subst J; omega
      have := Nat.mul_le_mul_left s (show J ≤ 2 by omega)
      omega
    have hmx : 21*m ≤ 2*x := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [Nat.mul_pow,Nat.mul_pow]; omega
    have := Nat.mul_le_mul_left m hmx
    have hb' : 45*m^2 ≤ 4*b := by grind
    have h4 := Nat.mul_le_mul_left (m^2) hb'
    have h5 := Nat.mul_le_mul_left b hb'
    have h6 := Nat.pow_pos (n := 4) hm
    grind
  by_cases h4 : J = 4
  · subst J
    exact False.elim (no_four (y := y) hc (by omega : s = 2*a + m*x)
      (by grind) (by grind))
  by_cases h5 : J = 5
  · subst J
    exact False.elim (no_five (y := y) hc (by omega : s = 2*a + m*x)
      (by grind) (by grind))
  apply large ha hb hs
  have := Nat.mul_le_mul_left s (show 6 ≤ J by omega)
  have := Nat.mul_le_mul_left (m^2) (show 6 ≤ J by omega)
  omega

end Erdos1206.ProgressionGap
