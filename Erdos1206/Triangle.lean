import Erdos1206.Reduction

/-!
For E = A conjugate(L), F = B L, write E+F = s W. The dot product
and determinant of E and W give a positive binary quadratic equation.
For fixed p-q, comparing two labels with the same p gives an
indefinite binary equation. We factor its exceptional case exactly.
-/

namespace Erdos1206.Eisenstein

variable {p q s m : Nat} {a b L U V W : E}

/-- The part s dividing the slope gap divides the unweighted sum. -/
theorem sum_dvd (cop : p.Coprime q) (e : Div m (T p q a b L)) (d : s ∣ m)
    (h : (s:Int) ∣ (p:Int)-q) :
    Div s (add (mul a (bar L)) (mul b L)) := by
  have ds := Int.natCast_dvd_natCast.mpr d
  rw [formula] at e
  have aux {x y : Int} (hd : (m:Int) ∣ p*x+q*y) : (s:Int) ∣ x+y := by
    obtain ⟨i,j,hij⟩ := Labels.bezout p q
    rw [cop.gcd_eq_one] at hij
    obtain ⟨r,hr⟩ := Int.dvd_trans ds hd
    obtain ⟨t,ht⟩ := h
    refine ⟨i*(r+t*y)+j*(r-t*x),?_⟩
    have := congrArg (· * (x+y)) hij
    grind
  exact ⟨aux e.1,aux e.2⟩

/-- Norm bound from the first term of the exact height identity. -/
theorem small_input (ha : norm a = p) (hb : norm b = q) {X : Int}
    (h : height p q a b L ≤ m*X) :
    ((p:Int)^3-(q:Int)^3)*norm L ≤ p*(m*X) := by
  have hh := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ (p:Int))
  rw [height_norm ha hb] at hh
  have := norm_nn (T p q a b L)
  omega

def dot2 (U W : E) := real2 (mul U (bar W))

theorem triangle (U W : E) :
    4*norm U*norm W = dot2 U W^2+3*det U W^2 := by
  simp only [norm,dot2,det,real2,mul,bar]; grind

theorem weighted_triangle (ha : norm a = p) (hb : norm b = q)
    (e : add (mul a (bar L)) (mul b L) = smul s W) :
    let U := mul a (bar L)
    let R := norm L
    let K := norm W
    let h := (p:Int)-q
    h*R = s*(dot2 U W-s*K) ∧
    4*(p:Int)*R*K*s^2 = (s^2*K+h*R)^2+3*s^2*det U W^2 := by
  have hu : norm (mul a (bar L)) = p*norm L := by rw [norm_mul,ha,norm_bar]
  have hv : norm (mul b L) = q*norm L := by rw [norm_mul,hb]
  dsimp only
  generalize mul a (bar L) = U at hu e ⊢
  generalize mul b L = V at hv e
  have h1 : norm U-norm V = s*(dot2 U W-s*norm W) := by
    simp only [norm,dot2,mul,bar,real2,add,smul,Prod.mk.injEq] at e ⊢
    grind
  rw [hu,hv] at h1
  have h2 : (s:Int)^2*norm W+(p-q:Int)*norm L = s*dot2 U W := by grind
  refine ⟨by grind,?_⟩
  have ht := triangle U W
  rw [hu] at ht
  rw [h2]
  grind

/-- The two equal constants for fixed h have either identical or
reciprocal parameters. The fractions are z = u/v and z' = w/t. -/
theorem exceptional {h u v w t : Int} :
    (u+h*v)^2*w*t = (w+h*t)^2*u*v ↔ u*t=w*v ∨ u*w=h^2*v*t := by
  have e : (u+h*v)^2*w*t-(w+h*t)^2*u*v = (u*t-w*v)*(u*w-h^2*v*t) := by grind
  rw [← Int.sub_eq_zero,e,Int.mul_eq_zero,Int.sub_eq_zero,Int.sub_eq_zero]

/-- Comparison over one residue class on an indefinite conic. -/
theorem pell_unit {u v w z D n l : Int} (hn : u^2-D*v^2 = n) (hm : w^2-D*z^2 = n)
    (hu : n ∣ u-l*v) (hw : n ∣ w-l*z) (hl : n ∣ l^2-D) (nz : n ≠ 0) :
    ∃ a b : Int, u*w-D*v*z = n*a ∧ v*w-u*z = n*b ∧ a^2-D*b^2 = 1 := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hw
  obtain ⟨k,hk⟩ := hl
  have e1 : n ∣ u*w-D*v*z := ⟨i*w+j*l*v+k*v*z,by grind⟩
  have e2 : n ∣ v*w-u*z := ⟨j*v-i*z,by grind⟩
  obtain ⟨a,ha⟩ := e1
  obtain ⟨b,hb⟩ := e2
  refine ⟨a,b,ha,hb,?_⟩
  have e : (u*w-D*v*z)^2-D*(v*w-u*z)^2 = (u^2-D*v^2)*(w^2-D*z^2) := by grind
  rw [ha,hb,hn,hm] at e
  apply Int.eq_of_mul_eq_mul_left nz
  apply Int.eq_of_mul_eq_mul_left nz
  clear hn hm hi hj hk ha hb
  grind

/-- The rank-one case of the two-variable count. Proportional pairs
with a Bézout identity in O differ by a unit. -/
theorem proportional_unit {a b c d : E} (h : Bez a b) (k : Bez c d)
    (e : mul a d = mul c b) :
    ∃ u, norm u = 1 ∧ c = mul u a ∧ d = mul u b := by
  obtain ⟨i,j,f⟩ := h
  let u := add (mul i c) (mul j d)
  have hc : c = mul u a := by
    have eq : mul u a = mul (add (mul a i) (mul b j)) c := by
      simp only [u,mul,add,Prod.mk.injEq] at e ⊢
      constructor <;> grind
    rw [eq,f]; simp [mul]
  have hd : d = mul u b := by
    have eq : mul u b = mul (add (mul a i) (mul b j)) d := by
      simp only [u,mul,add,Prod.mk.injEq] at e ⊢
      constructor <;> grind
    rw [eq,f]; simp [mul]
  refine ⟨u,?_,hc,hd⟩
  obtain ⟨x,y,hxy⟩ := k
  rw [hc,hd,emul_assoc,emul_assoc] at hxy
  have inv : mul u (add (mul a x) (mul b y)) = (1,0) := by
    rw [← hxy]
    simp only [mul,add,Prod.mk.injEq]
    constructor <;> grind
  have dv : norm u ∣ 1 := ⟨_,by rw [← norm_mul,inv]; decide⟩
  have := Int.le_of_dvd (by decide : (0:Int) < 1) dv
  have := norm_nn u
  by_cases hn : norm u = 0
  · rw [hn] at dv; contradiction
  · omega

/-- At the entire modulus p³-q³ the conic congruence alone cannot
discard a single candidate x, even after fixing t. -/
theorem local_conic (cop : p.Coprime q) (x t : Int) :
    ∃ y : Int, ((p:Int)^3-(q:Int)^3) ∣
      q*x^2-p*y^2-3*((p:Int)^3-(q:Int)^3)*t^2 := by
  obtain ⟨i,j,e⟩ := Labels.bezout q (p^3)
  rw [(cop.symm.pow_right 3).gcd_eq_one] at e
  push_cast at e
  let u := i+j*(q:Int)^2
  let C := (p:Int)^3-(q:Int)^3
  have h : u*q+j*C = 1 := by unfold u C; grind
  refine ⟨u*p*x,x^2*(q*j*(1+u*q)-u^2)-3*t^2,?_⟩
  have f : 1-(u*q)^2 = j*C*(1+u*q) := by
    rw [show j*C = 1-u*q by omega]; grind
  have g : (q:Int)-u^2*p^3 = C*(q*j*(1+u*q)-u^2) := by
    have g1 := congrArg ((q:Int)* ·) f
    unfold C at g1 ⊢
    grind
  have := congrArg (· * x^2) g
  unfold C at this
  grind

end Erdos1206.Eisenstein
