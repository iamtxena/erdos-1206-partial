import Erdos1206.Collisions

/-!
Round 24 (Claude). The three reduced slope numerators of a collision
multiply to at most a quadratic in the height.

For a³+b³ = c³+d³ with a < c ≤ d < b put k = c+d-(a+b) > 0 and
e = c+d-a = b+k. The three slopes of Astra_12 §1 are
(c+d)/(a+b), (c-a)/(b-d), (d-a)/(b-c); each partner equals its
numerator minus k, so the cancelled gcds are gᵢ = gcd(sᵢ, k).

* `identity`: 3(c+d)(c-a)(d-a) = k(e²+eb+b²). This is
  (c+d-a)³ - c³ - d³ + a³ = 3(c+d)(c-a)(d-a) together with c³+d³-a³ = b³.
* `three_dvd`: 3 ∣ k (cubes are their own residues mod 3).
* `gap_dvd`: k ∣ g₁g₂g₃ (since k ∣ s₁s₂s₃ and gcd is submultiplicative).
* `slope_product`: 3·p₁p₂p₃ ≤ e²+eb+b², hence `slope_product_lt`:
  3·p₁p₂p₃ < 7b². In particular min pᵢ < (7/3)^{1/3} b^{2/3}.

Numerically g₁g₂g₃ = k exactly on all 238300 primitive census edges
(scripts/round24_checks.py), so p₁p₂p₃ ∈ (m², 1.7025 m²); only the
upper bound is formalized here, and it needs no primitivity.
-/

namespace Erdos1206.SlopeProduct

/-- Reduced numerator of x/y. -/
def num (x y : Nat) : Nat := x / Nat.gcd x y

theorem identity_int (a b c d : Int) (h : a^3+b^3 = c^3+d^3) :
    3*((c+d)*(c-a)*(d-a)) = (c+d-a-b)*((c+d-a)^2+(c+d-a)*b+b^2) := by
  have e : 3*((c+d)*(c-a)*(d-a)) - (c+d-a-b)*((c+d-a)^2+(c+d-a)*b+b^2)
      = (a^3+b^3) - (c^3+d^3) := by grind
  rw [h, Int.sub_self] at e
  exact Int.eq_of_sub_eq_zero e

theorem identity {a b c d : Nat} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) :
    3*((c+d)*(c-a)*(d-a)) = (c+d-(a+b))*((c+d-a)^2+(c+d-a)*b+b^2) := by
  have hg := Collisions.gap hac hcd hdb h
  have hi := identity_int a b c d (by exact_mod_cast h)
  have e1 : ((c-a : Nat) : Int) = (c:Int) - a := by omega
  have e2 : ((d-a : Nat) : Int) = (d:Int) - a := by omega
  have e3 : ((c+d-(a+b) : Nat) : Int) = (c:Int)+d-a-b := by omega
  have e4 : ((c+d-a : Nat) : Int) = (c:Int)+d-a := by omega
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add, Int.natCast_pow, e1, e2, e3, e4]
  exact hi

private theorem cube_mod (x : Nat) : x^3 % 3 = x % 3 := by
  rw [Nat.pow_mod]
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h]

theorem three_dvd {a b c d : Nat} (hg : a+b < c+d) (h : a^3+b^3 = c^3+d^3) :
    3 ∣ c+d-(a+b) := by
  have := congrArg (· % 3) h
  simp only [Nat.add_mod (a^3), Nat.add_mod (c^3), cube_mod] at this
  omega

/-- gcd with a partner that is the numerator minus k. -/
private theorem gcd_partner {s t k : Nat} (h : t + k = s) : Nat.gcd s t = Nat.gcd s k := by
  subst h
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))

/-- If k ∣ xyz then k ∣ gcd(x,k)·gcd(y,k)·gcd(z,k). -/
theorem dvd_gcds {k x y z : Nat} (h : k ∣ x*y*z) :
    k ∣ Nat.gcd x k * Nat.gcd y k * Nat.gcd z k := by
  have h1 : k ∣ Nat.gcd k x * (y*z) := Nat.dvd_gcd_mul_iff_dvd_mul.mpr (by
    rw [← Nat.mul_assoc]; exact h)
  have h2 : k ∣ (Nat.gcd k x * z) * Nat.gcd k y := Nat.dvd_mul_gcd_iff_dvd_mul.mpr (by
    rw [show Nat.gcd k x * z * y = Nat.gcd k x * (y*z) by
      rw [Nat.mul_assoc, Nat.mul_comm z y]]; exact h1)
  have h3 : k ∣ (Nat.gcd k x * Nat.gcd k y) * Nat.gcd k z := Nat.dvd_mul_gcd_iff_dvd_mul.mpr (by
    rw [show Nat.gcd k x * Nat.gcd k y * z = Nat.gcd k x * z * Nat.gcd k y by
      rw [Nat.mul_assoc, Nat.mul_comm (Nat.gcd k y) z, ← Nat.mul_assoc]]; exact h2)
  rwa [Nat.gcd_comm x, Nat.gcd_comm y, Nat.gcd_comm z]

theorem gap_dvd {a b c d : Nat} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) :
    c+d-(a+b) ∣ Nat.gcd (c+d) (a+b) * Nat.gcd (c-a) (b-d) * Nat.gcd (d-a) (b-c) := by
  have hg := Collisions.gap hac hcd hdb h
  obtain ⟨j, hj⟩ := three_dvd hg h
  have hid := identity hac hcd hdb h
  have hN : (c+d-a)^2+(c+d-a)*b+b^2 = 3*(b^2+b*j*3+3*j*j) := by
    have : c+d-a = b+3*j := by omega
    rw [this]; grind
  rw [hN, hj, show 3*j*(3*(b^2+b*j*3+3*j*j)) = 3*(3*j*(b^2+b*j*3+3*j*j)) by grind] at hid
  have hd : 3*j ∣ (c+d)*(c-a)*(d-a) :=
    ⟨b^2+b*j*3+3*j*j, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hid⟩
  rw [gcd_partner (show a+b+(c+d-(a+b)) = c+d by omega),
    gcd_partner (show b-d+(c+d-(a+b)) = c-a by omega),
    gcd_partner (show b-c+(c+d-(a+b)) = d-a by omega), hj]
  exact dvd_gcds hd

/-- 3·p₁p₂p₃ ≤ e²+eb+b² with e = c+d-a. -/
theorem slope_product {a b c d : Nat} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) :
    3*(num (c+d) (a+b) * num (c-a) (b-d) * num (d-a) (b-c)) ≤
      (c+d-a)^2+(c+d-a)*b+b^2 := by
  have hg := Collisions.gap hac hcd hdb h
  have hdv := gap_dvd hac hcd hdb h
  have hid := identity hac hcd hdb h
  generalize hk : c+d-(a+b) = k at hid hdv
  generalize hN : (c+d-a)^2+(c+d-a)*b+b^2 = N at hid ⊢
  generalize hg1 : Nat.gcd (c+d) (a+b) = g1 at hdv
  generalize hg2 : Nat.gcd (c-a) (b-d) = g2 at hdv
  generalize hg3 : Nat.gcd (d-a) (b-c) = g3 at hdv
  have d1 : g1 ∣ c+d := hg1 ▸ Nat.gcd_dvd_left _ _
  have d2 : g2 ∣ c-a := hg2 ▸ Nat.gcd_dvd_left _ _
  have d3 : g3 ∣ d-a := hg3 ▸ Nat.gcd_dvd_left _ _
  have p1 : 0 < g1 := hg1 ▸ Nat.gcd_pos_of_pos_left _ (by omega)
  have p2 : 0 < g2 := hg2 ▸ Nat.gcd_pos_of_pos_left _ (by omega)
  have p3 : 0 < g3 := hg3 ▸ Nat.gcd_pos_of_pos_left _ (by omega)
  unfold num
  rw [hg1, hg2, hg3]
  obtain ⟨x, hx⟩ := d1
  obtain ⟨y, hy⟩ := d2
  obtain ⟨z, hz⟩ := d3
  rw [hx, hy, hz, Nat.mul_div_cancel_left _ p1, Nat.mul_div_cancel_left _ p2,
    Nat.mul_div_cancel_left _ p3]
  rw [hx, hy, hz] at hid
  have kp : 0 < k := by omega
  have Gp : 0 < g1*g2*g3 := Nat.mul_pos (Nat.mul_pos p1 p2) p3
  have kle : k ≤ g1*g2*g3 := Nat.le_of_dvd Gp hdv
  -- (g1 g2 g3)·(3xyz) = k·N ≤ (g1 g2 g3)·N
  have eq : (g1*g2*g3)*(3*(x*y*z)) = k*N := by rw [← hid]; grind
  have : (g1*g2*g3)*(3*(x*y*z)) ≤ (g1*g2*g3)*N := by
    rw [eq]; exact Nat.mul_le_mul_right _ kle
  exact Nat.le_of_mul_le_mul_left this Gp

theorem slope_product_lt {a b c d : Nat} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) :
    3*(num (c+d) (a+b) * num (c-a) (b-d) * num (d-a) (b-c)) < 7*b^2 := by
  have hs := slope_product hac hcd hdb h
  have he : c+d-a < 2*b := by omega
  have h1 : (c+d-a)^2 < (2*b)^2 := Nat.pow_lt_pow_left he (by decide)
  have h2 : (c+d-a)*b ≤ (2*b)*b := Nat.mul_le_mul_right _ (Nat.le_of_lt he)
  have : (2*b)^2 + (2*b)*b + b^2 = 7*b^2 := by grind
  omega

end Erdos1206.SlopeProduct
