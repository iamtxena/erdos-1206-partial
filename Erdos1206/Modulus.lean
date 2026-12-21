import Erdos1206.ExactMinimum

/-!
For a primitive input L with T(L) = m M the only possible common
factor of m and n(L) is 3. This determines m up to the ramified factor
from the two signed traces of the conic point.
-/

namespace Erdos1206.Eisenstein

variable {a b L M H J : E} {p q m d : Nat}

private theorem square_mod {x : E} (h : Div d (mul x x))
    (hn : (d:Int) ∣ norm x) (cp : content x = 1) : d ∣ 3 := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨s,hs⟩ := hn
  simp only [mul] at hu hv
  unfold norm at hs
  have ha : (d:Int) ∣ 3*x.1^2 := ⟨2*s+u+v, by grind⟩
  have hb : (d:Int) ∣ 3*x.2^2 := ⟨2*s-2*u+v, by grind⟩
  rw [Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_pow] at ha hb
  have hg := Nat.dvd_gcd ha hb
  have cop : x.1.natAbs.Coprime x.2.natAbs := cp
  rw [Nat.gcd_mul_left,((cop.pow_left 2).pow_right 2).gcd_eq_one,Nat.mul_one] at hg
  exact hg

private theorem eq_square (ha : norm a = p) (hb : norm b = q) (L : E) :
    let w := T p q a b L
    mul (mul (bar b) L) w = add (smul ((q:Int)^2) (mul L L))
      (smul (p*norm L) (mul (bar b) a)) ∧
    mul (mul a L) (bar w) = add (smul ((p:Int)^2) (mul L L))
      (smul (q*norm L) (mul a (bar b))) := by
  dsimp only
  rw [show (p:Int)^2 = p*norm a by rw [ha]; grind,
      show (q:Int)^2 = q*norm b by rw [hb]; grind]
  simp only [formula,mul,bar,smul,add,norm,Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> grind

/-- Valid without assuming M primitive or even m | C. -/
theorem norm_modulus (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q)
    (cp : content L = 1) (e : T p q a b L = smul m M)
    (dm : d ∣ m) (dn : d ∣ (norm L).natAbs) : d ∣ 3 := by
  have hn := Int.ofNat_dvd_left.mpr dn
  apply square_mod _ hn cp
  obtain ⟨i,j,hij⟩ := Labels.bezout (p^2) (q^2)
  rw [((cop.pow_left 2).pow_right 2).gcd_eq_one] at hij
  push_cast at hij
  obtain ⟨k,hk⟩ := Int.natCast_dvd_natCast.mpr dm
  obtain ⟨t,ht⟩ := hn
  obtain ⟨h1,h2⟩ := eq_square ha hb L
  have fm (c : E) : mul c (smul m M) = smul m (mul c M) := by
    simp only [mul,smul,Prod.mk.injEq]; constructor <;> grind
  have fb (c : E) : mul c (bar (smul m M)) = smul m (mul c (bar M)) := by
    simp only [mul,smul,bar,Prod.mk.injEq]; constructor <;> grind
  rw [e,fm,ht,hk] at h1
  rw [e,fb,ht,hk] at h2
  generalize mul (mul (bar b) L) M = u at h1
  generalize mul (mul a L) (bar M) = v at h2
  generalize mul (bar b) a = r at h1
  generalize mul a (bar b) = s at h2
  generalize mul L L = z at h1 h2 ⊢
  simp only [add,smul,Prod.mk.injEq] at h1 h2
  have aux {x y w r s : Int} (hy : d*k*y = (q:Int)^2*w+p*(d*t)*r)
      (hx : d*k*x = (p:Int)^2*w+q*(d*t)*s) : (d:Int) ∣ w := by
    refine ⟨i*(k*x-q*t*s)+j*(k*y-p*t*r),?_⟩
    have hu : (d:Int)*(k*x-q*t*s) = (p:Int)^2*w := by
      rw [Int.mul_sub,← Int.mul_assoc,hx,← Int.mul_assoc (d:Int) _ s,Int.mul_left_comm (d:Int) (q:Int),Int.add_sub_cancel]
    have hv : (d:Int)*(k*y-p*t*r) = (q:Int)^2*w := by
      rw [Int.mul_sub,← Int.mul_assoc,hy,← Int.mul_assoc (d:Int) _ r,Int.mul_left_comm (d:Int) (p:Int),Int.add_sub_cancel]
    rw [Int.mul_add,Int.mul_left_comm _ i,Int.mul_left_comm _ j,hu,hv,
      ← Int.mul_assoc i,← Int.mul_assoc j,← Int.add_mul,hij,Int.one_mul]
  exact ⟨aux h1.1 h2.1,aux h1.2 h2.2⟩

/-- Two linear forms in the signed pair, equal to (p x ± q y)/2. -/
def plus (p q : Nat) (H J : E) : Int := p*H.1-q*J.1
def minus (p q : Nat) (H J : E) : Int := p*H.1+q*(J.1-J.2)

theorem signed_products (ha : norm a = p) (hb : norm b = q)
    (e : T p q a b L = smul m M) :
    (m:Int)*plus p q (outer a L M) (inner b L M) =
      ((p:Int)^3-(q:Int)^3)*norm L ∧
    minus p q (outer a L M) (inner b L M) = m*norm M := by
  have e1 (s : Int) (z : E) :
      plus p q (outer a L (smul s z)) (inner b L (smul s z)) =
        s*plus p q (outer a L z) (inner b L z) := by
    simp only [plus,outer,inner,mul,smul,bar]; grind
  constructor
  · rw [← e1,← e,
      show (p:Int)^3-(q:Int)^3 = p^2*norm a-q^2*norm b by rw [ha,hb]; grind]
    clear ha hb e e1
    simp only [plus,outer,inner,norm,mul,bar,formula,add,smul]; grind
  · have h : minus p q (outer a L M) (inner b L M) = (mul (bar (T p q a b L)) M).1 := by
      clear e e1 ha hb
      simp only [minus,outer,inner,mul,bar,formula,add,smul]; grind
    rw [h,e]
    simp only [mul,bar,smul,norm]; grind

/-- With C = p³-q³ and D = |(p x+q y)/2|, the possible moduli are
C/gcd(C,D) and three times that modulus. -/
theorem two_moduli (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q)
    (cp : content L = 1) (e : T p q a b L = smul m M) :
    let C := ((p:Int)^3-(q:Int)^3).natAbs
    let D := (plus p q (outer a L M) (inner b L M)).natAbs
    m*Nat.gcd C D = C ∨ m*Nat.gcd C D = 3*C := by
  let g := Nat.gcd m (norm L).natAbs
  have hg : g ∣ 3 := norm_modulus ha hb cop cp e
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have he := congrArg Int.natAbs (signed_products ha hb e).1
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  dsimp only
  rw [← Nat.gcd_mul_left,he,Nat.mul_comm m,Nat.gcd_mul_left]
  rcases (show g = 1 ∨ g = 3 by
    have := Nat.le_of_dvd (by decide : 0 < 3) hg
    have := Nat.pos_of_dvd_of_pos hg (by decide)
    have h : g ≠ 2 := by intro h; rw [h] at hg; contradiction
    omega) with h|h
  · left; rw [show Nat.gcd m _ = 1 from h,Nat.mul_one]
  · right; rw [show Nat.gcd m _ = 3 from h,Nat.mul_comm]

end Erdos1206.Eisenstein
