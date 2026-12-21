import Erdos1206.ResidueRotation

/-!
Round 36. The inverse (87) of the normalized rotation row over residues,
by clearing denominators. Congruence modulo an arbitrary integer m is
written `Cg m a b := m ∣ a - b`; units are given by explicit inverse
witnesses, so no primality or Bezout argument is needed.

With z = x²+3y², u = (a+c)/2, v = (b+d)/2, k = (b-d)/6 the row determines
  z      from (b-d) z = c-a,
  t      from (z³-1) t = u+zv   or from   (u-zv) t = -(u²+3z²k²),
  y      from 6t y = b-d,
  x      from t x = t z² - v.
The second formula for t is the uniform replacement of the case z³=1 in
Astra_18 (87): it holds identically, and at a prime ℓ>3 at least one of
z³-1, u-zv is a unit unless the row vanishes mod ℓ (`one_unit_mod` in ResidueLift).
-/
namespace Erdos1206.ResidueInverse

open Erdos1206.ResidueRotation

def Cg (m a b : Int) : Prop := m ∣ a - b

theorem Cg.refl (m a : Int) : Cg m a a := by simp [Cg]

theorem Cg.add {m a b c d : Int} (h : Cg m a b) (k : Cg m c d) : Cg m (a+c) (b+d) := by
  have e : a+c-(b+d) = (a-b)+(c-d) := by grind
  unfold Cg; rw [e]; exact Int.dvd_add h k

theorem Cg.sub {m a b c d : Int} (h : Cg m a b) (k : Cg m c d) : Cg m (a-c) (b-d) := by
  have e : a-c-(b-d) = (a-b)-(c-d) := by grind
  unfold Cg; rw [e]; exact Int.dvd_sub h k

theorem Cg.mul {m a b c d : Int} (h : Cg m a b) (k : Cg m c d) : Cg m (a*c) (b*d) := by
  have e : a*c-b*d = (a-b)*c+b*(c-d) := by grind
  unfold Cg; rw [e]
  exact Int.dvd_add (Int.dvd_trans h (Int.dvd_mul_right _ _))
    (Int.dvd_trans k (Int.dvd_mul_left _ _))

theorem Cg.const {m a b : Int} (s : Int) (h : Cg m a b) : Cg m (s*a) (s*b) :=
  (Cg.refl m s).mul h

theorem Cg.congr {m a b a' b' : Int} (h : Cg m a b) (ea : a = a') (eb : b = b') :
    Cg m a' b' := ea ▸ eb ▸ h

/-- Cancellation of a unit: from D ≡ D', DX ≡ D'X' and eD ≡ 1 get X ≡ X'. -/
theorem cancel {m e D D' X X' : Int} (he : m ∣ e*D-1) (hD : Cg m D D')
    (hX : Cg m (D*X) (D'*X')) : Cg m X X' := by
  have h1 : m ∣ D*(X-X') := by
    have w : D*(X-X') = (D*X-D'*X')-(D-D')*X' := by grind
    rw [w]; exact Int.dvd_sub hX (Int.dvd_trans hD (Int.dvd_mul_right _ _))
  have w : X-X' = e*(D*(X-X'))-(e*D-1)*(X-X') := by grind
  unfold Cg; rw [w]
  exact Int.dvd_sub (Int.dvd_trans h1 (Int.dvd_mul_left _ _))
    (Int.dvd_trans he (Int.dvd_mul_right _ _))

/-- The five clearing identities, as polynomial identities in x,y,t. -/
theorem clear (x y t : Int) :
    let z := n x y
    let a := t*A x y
    let b := t*B x y
    let c := t*C x y
    let d := t*D x y
    (b-d)*z = c-a ∧
    2*(z^3-1)*t = (a+c)+z*(b+d) ∧
    6*((a+c)-z*(b+d))*t = -3*(a+c)^2-z^2*(b-d)^2 ∧
    6*t*y = b-d ∧
    2*t*x = 2*t*z^2-(b+d) := by
  simp only [A,B,C,D,n]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> grind

/-- **Residue inverse of (85).** If two normalized rows agree modulo m,
b-d = 6ty is a unit, and either 2(z³-1) or 6((a+c)-z(b+d)) is a unit,
then the inputs x,y,t agree modulo m. This covers the case z³ = 1 of
(87) via the second unit. -/
theorem inverse {m x y t x' y' t' : Int}
    (ha : Cg m (t*A x y) (t'*A x' y')) (hb : Cg m (t*B x y) (t'*B x' y'))
    (hc : Cg m (t*C x y) (t'*C x' y')) (hd : Cg m (t*D x y) (t'*D x' y'))
    (hu : ∃ e, m ∣ e*(6*t*y)-1)
    (ht : (∃ g, m ∣ g*(2*(n x y^3-1))-1) ∨
      (∃ g, m ∣ g*(6*((t*A x y+t*C x y)-n x y*(t*B x y+t*D x y)))-1)) :
    Cg m x x' ∧ Cg m y y' ∧ Cg m t t' := by
  obtain ⟨e1,e2,e3,e4,e5⟩ := clear x y t
  obtain ⟨f1,f2,f3,f4,f5⟩ := clear x' y' t'
  obtain ⟨e,he⟩ := hu
  have hbd := hb.sub hd
  have hac := ha.add hc
  have hbd' := hb.add hd
  -- z
  have he' : m ∣ e*(t*B x y-t*D x y)-1 := by rw [← e4]; exact he
  have hz : Cg m (n x y) (n x' y') :=
    cancel he' hbd (Cg.congr (hc.sub ha) e1.symm f1.symm)
  -- t
  have htt : Cg m t t' := by
    rcases ht with ⟨g,hg⟩ | ⟨g,hg⟩
    · have hD : Cg m (2*(n x y^3-1)) (2*(n x' y'^3-1)) :=
        Cg.const 2 ((hz.mul (hz.mul hz)).sub (Cg.refl m 1)) |>.congr
          (by grind) (by grind)
      refine cancel hg hD (Cg.congr (hac.add (hz.mul hbd')) ?_ ?_)
      · rw [← e2]
      · rw [← f2]
    · have hD := Cg.const 6 (hac.sub (hz.mul hbd'))
      refine cancel hg hD ?_
      have := ((hac.mul hac).const (-3)).sub ((hz.mul hz).mul (hbd.mul hbd))
      refine Cg.congr this ?_ ?_
      · rw [show 6*((t*A x y+t*C x y)-n x y*(t*B x y+t*D x y))*t =
          -3*(t*A x y+t*C x y)^2-n x y^2*(t*B x y-t*D x y)^2 from e3]; grind
      · rw [show 6*((t'*A x' y'+t'*C x' y')-n x' y'*(t'*B x' y'+t'*D x' y'))*t' =
          -3*(t'*A x' y'+t'*C x' y')^2-n x' y'^2*(t'*B x' y'-t'*D x' y')^2 from f3]; grind
  -- y
  have hy : Cg m y y' := by
    have h6 : m ∣ (e*y)*(6*t)-1 := by
      rw [show (e*y)*(6*t) = e*(6*t*y) by grind]; exact he
    exact cancel h6 (htt.const 6) (Cg.congr hbd e4.symm f4.symm)
  -- x
  have hx : Cg m x x' := by
    have h2 : m ∣ (3*e*y)*(2*t)-1 := by
      rw [show (3*e*y)*(2*t) = e*(6*t*y) by grind]; exact he
    refine cancel h2 (htt.const 2) (Cg.congr
      (((htt.const 2).mul (hz.mul hz)).sub hbd') ?_ ?_)
    · rw [e5]; grind
    · rw [f5]; grind
  exact ⟨hx,hy,htt⟩

/-- If m divides both z³-1 and (a+c)-z(b+d), then m divides 2(a+c) and
3(a+c)²+z²(b-d)². At a prime ℓ>3 this forces a+c ≡ 0, then b ≡ d
(z is a unit), then b+d ≡ 0 and c-a = (b-d)z ≡ 0: the row vanishes.
So on retained rows `inverse` always has one of its two units. -/
theorem both_vanish (x y t m : Int)
    (h1 : m ∣ n x y^3-1)
    (h2 : m ∣ (t*A x y+t*C x y)-n x y*(t*B x y+t*D x y)) :
    m ∣ 2*(t*A x y+t*C x y) ∧ m ∣ 3*(t*A x y+t*C x y)^2+n x y^2*(t*B x y-t*D x y)^2 := by
  obtain ⟨_,e2,e3,_,_⟩ := clear x y t
  constructor
  · have w : 2*(t*A x y+t*C x y) =
        (2*(n x y^3-1)*t)+((t*A x y+t*C x y)-n x y*(t*B x y+t*D x y)) := by
      rw [e2]; grind
    rw [w]
    exact Int.dvd_add (Int.dvd_trans h1 (by exact ⟨2*t, by grind⟩)) h2
  · have w : 3*(t*A x y+t*C x y)^2+n x y^2*(t*B x y-t*D x y)^2 =
        -(6*((t*A x y+t*C x y)-n x y*(t*B x y+t*D x y))*t) := by rw [e3]; grind
    rw [w]
    exact Int.dvd_neg.mpr (Int.dvd_trans h2 ⟨6*t, by grind⟩)

end Erdos1206.ResidueInverse
