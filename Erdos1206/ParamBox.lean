import Erdos1206.ProgressionGap

/-!
# Round 44: the parameter box for reduced-class collisions

In the normalization `k = 2m²n, r = 2m⁴J` of `ProgressionGap.parameters`,
a collision of height `b = a+mx ≤ m²H` has `2nm² < s`, `n < H` and
`3J < 2n² + 3nH`. So the pairs `(n,J)` lie in a region with a quadratic boundary.
See `ProgressionRegion` for the tighter bounds used in enumeration.
-/

namespace Erdos1206.ParamBox

/-- The sum `s = a+b` exceeds `2nm²`. -/
theorem s_large {a m x y s n J : Nat} (ha : 0 < a) (hs : s = 2*a+m*x)
    (e : x^2 = y^2+2*n*s+4*n^2*m^2+2*m^2*J) : 2*n*m^2 < s := by
  have h1 : (m*x)^2 < s^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have h2 : 2*n*s*m^2 ≤ (m*x)^2 := by
    rw [Nat.mul_pow, e]; grind
  have h3 : s*(2*n*m^2) < s*s := by grind
  exact Nat.lt_of_mul_lt_mul_left h3

/-- The second square is at most `H s` when `b ≤ m²H`. -/
theorem y_sq {a m x y s n J H : Nat} (hm : 0 < m) (hs : s = 2*a+m*x)
    (hb : a+m*x ≤ m^2*H) (e : x^2 = y^2+2*n*s+4*n^2*m^2+2*m^2*J) :
    y^2 ≤ H*s := by
  have h1 : (m*x)^2 ≤ (a+m*x)*s := by rw [hs]; grind
  have h2 : (a+m*x)*s ≤ m^2*H*s := Nat.mul_le_mul_right s hb
  have h3 : m^2*y^2 ≤ m^2*(H*s) := by
    have : m^2*y^2 ≤ m^2*x^2 := Nat.mul_le_mul_left _ (by omega)
    grind
  exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hm)

/-- The parameter box. -/
theorem box {a m x y s n J H : Nat} (ha : 0 < a) (hm : 0 < m) (hn : 0 < n)
    (hs : s = 2*a+m*x) (hb : a+m*x ≤ m^2*H)
    (e : x^2 = y^2+2*n*s+4*n^2*m^2+2*m^2*J) (f : 3*s*J = n*(4*n^2*m^2+3*y^2)) :
    n < H ∧ 3*J < 2*n^2 + 3*n*H := by
  have hl := s_large ha hs e
  have hy := y_sq hm hs hb e
  have hsp : 0 < s := by omega
  refine ⟨?_, ?_⟩
  · -- 2nm² < s ≤ 2(a+mx) ≤ 2m²H
    have : m^2*n < m^2*H := by grind
    exact Nat.lt_of_mul_lt_mul_left this
  · have h1 : 4*n^3*m^2 < 2*n^2*s := by
      have := Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (n := 2) hn))
      grind
    have h2 : 3*n*y^2 ≤ 3*n*(H*s) := Nat.mul_le_mul_left _ hy
    have h3 : s*(3*J) < s*(2*n^2+3*n*H) := by grind
    exact Nat.lt_of_mul_lt_mul_left h3


/-- Sharper range for the first parameter: `4n² + 2nH < H²`, that is
`n < (√5-1)H/4 ≈ 0.309 H`. The census through 500000 reaches `0.2937 H`. -/
theorem n_range {a m x y s n J H : Nat} (ha : 0 < a) (hs : s = 2*a+m*x)
    (hb : a+m*x ≤ m^2*H) (e : x^2 = y^2+2*n*s+4*n^2*m^2+2*m^2*J) :
    4*n^2 + 2*n*H < H^2 := by
  -- with b = a+mx: b² > 2nm²b + 4n²m⁴
  have h1 : (m*x)^2 < (a+m*x)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have h2 : 2*n*m^2*(a+m*x) + 4*n^2*m^4 ≤ (m*x)^2 := by
    have : (m*x)^2 = m^2*y^2 + 2*n*m^2*s + 4*n^2*m^4 + 2*m^4*J := by
      rw [Nat.mul_pow, e]; grind
    have : 2*n*m^2*(a+m*x) ≤ 2*n*m^2*s := Nat.mul_le_mul_left _ (by omega)
    omega
  -- monotonicity in b up to B = m²H, using B+b ≥ 2nm²
  have h3 : 2*n*m^2*(m^2*H - (a+m*x)) ≤ (m^2*H + (a+m*x))*(m^2*H - (a+m*x)) := by
    apply Nat.mul_le_mul_right
    have : 2*n*m^2*(a+m*x) < (a+m*x)*(a+m*x) := by grind
    have : 2*n*m^2 < a+m*x := Nat.lt_of_mul_lt_mul_right this
    omega
  have h4 : 2*n*m^2*(m^2*H) + 4*n^2*m^4 < (m^2*H)^2 := by
    obtain ⟨d,hd⟩ : ∃ d, m^2*H = (a+m*x) + d := ⟨_, (Nat.add_sub_cancel' hb).symm⟩
    rw [hd] at h3 ⊢
    rw [Nat.add_sub_cancel_left] at h3
    grind
  have h5 : m^4*(4*n^2 + 2*n*H) < m^4*H^2 := by grind
  exact Nat.lt_of_mul_lt_mul_left h5

/-- The box for an actual collision in one reduced class of step `m`,
straight from the four bases (no primitivity assumption). -/
theorem collision_box {a m x y u w k s r H : Nat} (ha0 : 0 < a) (hm : 0 < m)
    (ha : m.Coprime a)
    (hs : a+m*u + (a+m*w) = a+(a+m*x)+k)
    (he : a^3 + (a+m*x)^3 = (a+m*u)^3 + (a+m*w)^3) (hk : k%6 = 0)
    (hp : 0 < k) (hy : w = u+y) (hs' : s = a+(a+m*x)) (hr : 0 < r)
    (hx : (m*x)^2 = (m*y)^2 + k*(s+k)+r) (hf : 3*s*r = k*(k^2+3*(m*y)^2))
    (hb : a+m*x ≤ m^2*H) :
    ∃ n J, 0 < n ∧ 0 < J ∧ k = 2*m^2*n ∧ r = 2*m^4*J ∧
      4*n^2 + 2*n*H < H^2 ∧ 3*J < 2*n^2 + 3*n*H := by
  obtain ⟨n,J,hn,hj,_,hk',hr',e,f⟩ :=
    ProgressionGap.parameters hm ha hs he hk hp hy hs' hr hx hf
  exact ⟨n,J,hn,hj,hk',hr',n_range ha0 (by omega) hb e,
    (box ha0 hm hn (by omega) hb e f).2⟩

end Erdos1206.ParamBox
