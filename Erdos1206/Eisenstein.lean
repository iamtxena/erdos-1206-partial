import Erdos1206.Complement

/-!
Eisenstein coordinates for the cross-chart equations.
In the basis 1, ω with ω²+ω+1=0, consider the real-linear map
T(L) = p A conjugate(L) + q B L, for N(A)=p, N(B)=q.
It has determinant q³-p³ and primitive entries for coprime p,q.
Its kernel modulo m admits at most one direction of norm below √3 m/2.
-/

namespace Erdos1206.Eisenstein

abbrev E := Int × Int

def norm (a : E) := a.1^2-a.1*a.2+a.2^2
def det (a b : E) := a.1*b.2-a.2*b.1
def mul (a b : E) : E :=
  (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1-a.2*b.2)
def bar (a : E) : E := (a.1-a.2,-a.2)
def smul (v : Int) (a : E) : E := (v*a.1,v*a.2)
def add (a b : E) : E := (a.1+b.1,a.2+b.2)
def tau : E := (1,2)

theorem norm_mul (a b : E) : norm (mul a b) = norm a * norm b := by
  unfold norm mul; dsimp; grind

theorem norm_bar (a : E) : norm (bar a) = norm a := by
  unfold norm bar; dsimp; grind

theorem area (x y : E) : 3*det x y^2 ≤ 4*norm x*norm y := by
  have := Int.sq_nonneg (2*x.1*y.1-x.1*y.2-x.2*y.1+2*x.2*y.2)
  unfold det norm
  grind

/-- Columns of T in the integral basis. -/
def first (p q : Nat) (a b : E) : E := add (smul p a) (smul q b)
def second (p q : Nat) (a b : E) : E :=
  (p*(a.2-a.1)-q*b.2, q*(b.1-b.2)-p*a.1)
def lin (u v x : E) := add (smul x.1 u) (smul x.2 v)
def T (p q : Nat) (a b x : E) := lin (first p q a b) (second p q a b) x

theorem formula (p q : Nat) (a b x : E) :
    T p q a b x = add (smul p (mul a (bar x))) (smul q (mul b x)) := by
  simp only [T,lin,first,second,smul,add,mul,bar,Prod.mk.injEq]
  constructor <;> grind

variable {p q m : Nat} {a b u v x y : E}

theorem determinant (ha : norm a = p) (hb : norm b = q) :
    det (first p q a b) (second p q a b) = (q:Int)^3-(p:Int)^3 := by
  have form : det (first p q a b) (second p q a b) =
      (q:Int)^2*norm b-(p:Int)^2*norm a := by
    simp only [first,second,det,add,smul,norm]
    grind
  rw [form,ha,hb]
  grind

def Div (m : Nat) (x : E) := (m:Int) ∣ x.1 ∧ (m:Int) ∣ x.2

theorem Div.norm_sq (h : Div m x) : (m:Int)^2 ∣ norm x := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := h
  exact ⟨norm (s,t),by simp only [norm,hs,ht]; grind⟩

private theorem both_norms (ha : norm a = p) (hb : norm b = q)
    (hu : Div m (first p q a b)) (hv : Div m (second p q a b)) :
    m^2 ∣ 3*p^3 ∧ m^2 ∣ 3*q^3 := by
  generalize he : first p q a b = u at hu
  generalize hj : second p q a b = v at hv
  have dx : Div m (u.2+v.1, v.2+u.2-u.1) :=
    ⟨Int.dvd_add hu.2 hv.1,Int.dvd_sub (Int.dvd_add hv.2 hu.2) hu.1⟩
  have dy : Div m (v.1+u.1-u.2, v.2+u.1) :=
    ⟨Int.dvd_sub (Int.dvd_add hv.1 hu.1) hu.2,Int.dvd_add hv.2 hu.1⟩
  have ex : norm (u.2+v.1, v.2+u.2-u.1) = 3*(p:Int)^2*norm a := by
    simp only [← he,← hj,first,second,norm,add,smul]
    grind
  have ey : norm (v.1+u.1-u.2, v.2+u.1) = 3*(q:Int)^2*norm b := by
    simp only [← he,← hj,first,second,norm,add,smul]
    grind
  have i := dx.norm_sq
  have j := dy.norm_sq
  rw [ex,ha,Int.mul_assoc,← Int.pow_succ] at i
  rw [ey,hb,Int.mul_assoc,← Int.pow_succ] at j
  exact_mod_cast And.intro i j

/-- Even at 3 the content of this matrix is one. -/
theorem primitive (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q)
    (hu : Div m (first p q a b)) (hv : Div m (second p q a b)) : m = 1 := by
  obtain ⟨i,j⟩ := both_norms ha hb hu hv
  have e := Nat.dvd_gcd i j
  have co : Nat.gcd (p^3) (q^3) = 1 := (cop.pow_left 3).pow_right 3
  rw [Nat.gcd_mul_left,co,Nat.mul_one] at e
  have h := Nat.le_of_dvd (by decide : 0 < 3) e
  have := Nat.pos_of_dvd_of_pos e (by decide)
  by_cases hm : m = 0
  · subst m; contradiction
  by_cases ht : m = 1
  · exact ht
  have := Nat.pow_le_pow_left (show 2 ≤ m by omega) 2
  omega

private theorem combine {i j t : Int} (hi : (m:Int) ∣ i*t) (hj : (m:Int) ∣ j*t) :
    m ∣ Nat.gcd i.natAbs j.natAbs * t.natAbs := by
  rw [Int.ofNat_dvd_left,Int.natAbs_mul] at hi hj
  have := Nat.dvd_gcd hi hj
  rwa [Nat.gcd_mul_right] at this

private theorem minor {s t : Int} (hx : (m:Int) ∣ x.1*s+x.2*t)
    (hy : (m:Int) ∣ y.1*s+y.2*t) : (m:Int) ∣ s*det x y ∧ (m:Int) ∣ t*det x y := by
  constructor
  · rw [show s*det x y = (x.1*s+x.2*t)*y.2-(y.1*s+y.2*t)*x.2 by unfold det; grind]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hx) (Int.dvd_mul_of_dvd_left hy)
  · rw [show t*det x y = (y.1*s+y.2*t)*x.1-(x.1*s+x.2*t)*y.1 by unfold det; grind]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hy) (Int.dvd_mul_of_dvd_left hx)

theorem kernel_det (hp : ∀ d, Div d u → Div d v → d = 1)
    (hx : Div m (lin u v x)) (hy : Div m (lin u v y)) : (m:Int) ∣ det x y := by
  obtain ⟨a,b⟩ := minor (x := x) (y := y) (s := u.1) (t := v.1) hx.1 hy.1
  obtain ⟨c,d⟩ := minor (x := x) (y := y) (s := u.2) (t := v.2) hx.2 hy.2
  have h := Nat.dvd_gcd (combine a c) (combine b d)
  let g (w : E) := Nat.gcd w.1.natAbs w.2.natAbs
  have e : Nat.gcd (g u) (g v) = 1 := by
    apply hp
    · simp only [Div,Int.ofNat_dvd_left,← Nat.dvd_gcd_iff]
      exact Nat.gcd_dvd_left _ _
    · simp only [Div,Int.ofNat_dvd_left,← Nat.dvd_gcd_iff]
      exact Nat.gcd_dvd_right _ _
  rw [Nat.gcd_mul_right,show Nat.gcd _ _ = 1 from e,Nat.one_mul] at h
  exact Int.ofNat_dvd_left.mpr h

/-- Short vectors in T⁻¹(m O) lie on a single rational line. -/
theorem one_direction (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q)
    (hx : Div m (T p q a b x)) (hy : Div m (T p q a b y))
    (small : 4*norm x*norm y < 3*(m:Int)^2) : det x y = 0 := by
  have hd := kernel_det (fun _ => primitive ha hb cop) hx hy
  by_cases he : det x y = 0
  · exact he
  have lo := Nat.pow_le_pow_left (Nat.le_of_dvd (Int.natAbs_pos.mpr he)
    (Int.ofNat_dvd_left.mp hd)) 2
  have hi := Int.ofNat_le.mpr lo
  rw [Int.natCast_pow,Nat.pow_two (det x y).natAbs,Int.natAbs_mul_self,show det x y * det x y = det x y^2 by grind] at hi
  have := area x y
  omega

/-- For 3 dividing the cancelled gcd the other orientation uses -conjugate(B). -/
theorem compose (ha : norm a = p) (hb : norm b = q) (x : E) :
    T p q a (smul (-1) (bar b)) (T p q a b x) =
      smul ((p:Int)^3-(q:Int)^3) x := by
  have he : T p q a (smul (-1) (bar b)) (T p q a b x) =
      smul ((p:Int)^2*norm a-(q:Int)^2*norm b) x := by
    simp only [formula,add,smul,bar,mul,norm,Prod.mk.injEq]
    constructor <;> grind
  rw [he,ha,hb]
  congr 1

/-- In the other case divide both maps by τ. This version is cleared
of denominators and uses τ² = -3. -/
theorem compose_tau (ha : norm a = p) (hb : norm b = q) (x : E) :
    T p q a (bar b) (mul tau (T p q a b x)) =
      smul ((q:Int)^3-(p:Int)^3) (mul tau x) := by
  have he : T p q a (bar b) (mul tau (T p q a b x)) =
      smul ((q:Int)^2*norm b-(p:Int)^2*norm a) (mul tau x) := by
    simp only [formula,add,smul,bar,mul,norm,tau,Prod.mk.injEq]
    constructor <;> grind
  rw [he,ha,hb]
  congr 1

def spin (a b x : E) := smul (-1) (mul (mul (bar a) b) (mul x x))

theorem spin_norm (ha : norm a = p) (hb : norm b = q) (x : E) :
    norm (spin a b x) = (p:Int)*q*norm x^2 := by
  have hn (z : E) : norm (smul (-1) z) = norm z := by simp only [norm,smul]; grind
  simp only [spin,hn,norm_mul,norm_bar,ha,hb]
  grind

/-- Inverting the lattice condition. Twice the real part and twice
the coefficient of τ are represented by 2u-v and v in the integral basis. -/
def real2 (x : E) := 2*x.1-x.2

theorem raw_id (ha : norm a = p) (hb : norm b = q) (x : E) :
    let s := spin a b x
    let h := T p q a b x
    mul (mul (bar a) x) h = add ((p:Int)^2*norm x,0) (smul (-(q:Int)) s) ∧
    mul (mul b x) (bar h) = add ((q:Int)^2*norm x,0) (smul (-(p:Int)) s) := by
  have aux : mul (mul (bar a) x) (T p q a b x) =
      add ((p:Int)*norm a*norm x,0) (smul (-(q:Int)) (spin a b x)) ∧
      mul (mul b x) (bar (T p q a b x)) =
      add ((q:Int)*norm b*norm x,0) (smul (-(p:Int)) (spin a b x)) := by
    simp only [formula,add,smul,bar,mul,norm,spin,Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> grind
  rw [ha,hb,show (p:Int)*p = (p:Int)^2 by grind,show (q:Int)*q = (q:Int)^2 by grind] at aux
  exact aux

private theorem Div.times (h : Div m x) (y : E) : Div m (mul y x) :=
  ⟨Int.dvd_sub (Int.dvd_mul_of_dvd_right h.1) (Int.dvd_mul_of_dvd_right h.2),
    Int.dvd_sub (Int.dvd_add (Int.dvd_mul_of_dvd_right h.2) (Int.dvd_mul_of_dvd_right h.1))
      (Int.dvd_mul_of_dvd_right h.2)⟩

private theorem Div.real (h : Div m x) : (m:Int) ∣ real2 x :=
  Int.dvd_sub (Int.dvd_mul_of_dvd_right h.1) h.2

/-- All four raw base coordinates have the lattice modulus as a divisor.
No coprimality hypotheses or assumptions about signs are needed here. -/
theorem raw_dvd (ha : norm a = p) (hb : norm b = q) (h : Div m (T p q a b x)) :
    let s := spin a b x
    let U := p*real2 s-(q:Int)^2*(2*norm x)
    let V := (p:Int)^2*(2*norm x)-q*real2 s
    (m:Int) ∣ U-3*p*s.2 ∧ (m:Int) ∣ U+3*p*s.2 ∧
    (m:Int) ∣ V-3*q*s.2 ∧ (m:Int) ∣ V+3*q*s.2 := by
  have i := h.times (mul (bar a) x)
  have hc : Div m (bar (T p q a b x)) := ⟨Int.dvd_sub h.1 h.2,Int.dvd_neg.mpr h.2⟩
  have j := hc.times (mul b x)
  rw [(raw_id ha hb x).1] at i
  rw [(raw_id ha hb x).2] at j
  have h1 := Int.dvd_neg.mpr j.real
  have h2 := Int.dvd_mul_of_dvd_right (b := (3:Int)) (Int.dvd_neg.mpr j.2)
  have h3 := i.real
  have h4 := Int.dvd_mul_of_dvd_right (b := (3:Int)) (Int.dvd_neg.mpr i.2)
  simp only [real2,add,smul] at h1 h2 h3 h4 ⊢
  obtain ⟨s,hs⟩ := h1
  obtain ⟨t,ht⟩ := h2
  obtain ⟨u,hu⟩ := h3
  obtain ⟨v,hv⟩ := h4
  refine ⟨⟨s-t,?_⟩,⟨s+t,?_⟩,⟨u-v,?_⟩,⟨u+v,?_⟩⟩ <;> grind

/-! Polynomial identities with the denominators cleared. Signs can be
changed on any two coordinates of the homogeneous cubic. -/

def Surface (k x y z : Int) := k*(3*(x^2+y^2+z^2)+k^2) = 6*x*y*z

def Z (k x : Int) : E := (k-x,-2*x)
def L (k x y z : Int) : E := (k+3*x-y-z,-2*(y+z))
def W (k x y z : Int) : E := (x-k+y+z,2*(y+z))

variable {k i j l : Int}

theorem Surface.norm_L (h : Surface k i j l) :
    k*norm (L k i j l) = 6*(i+k)*(j*l+k*i) := by
  simp only [Surface,L,norm] at *
  grind

/-- The factor on the right includes BOTH Z_j and Z_l. -/
theorem Surface.WL (h : Surface k i j l) :
    smul k (mul (W k i j l) (L k i j l)) =
    smul (-2*(i+k)) (mul (Z k j) (Z k l)) := by
  simp only [Surface,smul,mul,W,L,Z,Prod.mk.injEq] at *
  constructor <;> grind

/-- The complex product lifting the three numerator norms. The
factor 4k+2τ(i+j+l+k) corresponds to the signed base (i+j+l-k)/4. -/
theorem Surface.triple (h : Surface k i j l) :
    smul k (mul (mul (L k i j l) (L k j l i)) (L k l i j)) =
      mul (add (4*k,0) (smul (2*(i+j+l+k)) tau))
        (mul (mul (Z k i) (Z k j)) (Z k l)) := by
  unfold Surface at h
  have h1 := congrArg (k * ·) h
  have h2 := congrArg ((i+j+l) * ·) h
  simp only [smul,mul,L,Z,add,tau,Prod.mk.injEq]
  constructor <;> grind

/-! Instead of the norm ball, use the actual coordinate V in the rotation.
On a basis of a kernel of index m, division by m preserves the discriminant. -/

def height (p q : Nat) (a b x : E) :=
  (p:Int)^2*(2*norm x)-q*real2 (spin a b x)

theorem height_dvd (ha : norm a = p) (hb : norm b = q) (h : Div m (T p q a b x)) :
    (m:Int) ∣ height p q a b x := by
  have i := h.times (mul (bar a) x)
  rw [(raw_id ha hb x).1] at i
  have h1 := i.real
  simp only [real2,add,smul] at h1
  unfold height real2
  obtain ⟨s,hs⟩ := h1
  exact ⟨s,by grind⟩

private def quad (a b c : Int) (x : E) := a*x.1^2+b*x.1*x.2+c*x.2^2

private theorem gram (a b c : Int) (x y : E) :
    4*quad a b c x*quad a b c y-(quad a b c (add x y)-quad a b c x-quad a b c y)^2 =
      (4*a*c-b^2)*det x y^2 := by
  simp only [quad,add,det]
  grind

/-- Minus the discriminant on arbitrary independent columns. No orientation
or sign assumptions on a,b or the columns are needed. -/
theorem discriminant (ha : norm a = p) (hb : norm b = q) (x y : E) :
    let Q := height p q a b
    4*Q x*Q y-(Q (add x y)-Q x-Q y)^2 =
      12*(p:Int)*((p:Int)^3-(q:Int)^3)*det x y^2 := by
  let t := smul (-1) (mul (bar a) b)
  have ht : norm t = (p:Int)*q := by
    have hn (z : E) : norm (smul (-1) z) = norm z := by simp only [norm,smul]; grind
    simp only [t,hn,norm_mul,norm_bar,ha,hb]
  let A := 2*(p:Int)^2-q*(2*t.1-t.2)
  let B := -2*(p:Int)^2+2*q*(t.1+t.2)
  let C := 2*(p:Int)^2-q*(2*t.2-t.1)
  have e : height p q a b = quad A B C := by
    funext w
    have es : spin a b w = mul t (mul w w) := by
      simp only [spin,t,mul,smul,Prod.mk.injEq]
      constructor <;> grind
    simp only [height,quad,A,B,C,es,real2,mul,norm]
    grind
  have de : 4*A*C-B^2 = 12*(p:Int)*((p:Int)^3-(q:Int)^3) := by
    have eq : 4*A*C-B^2 = 12*((p:Int)^4-(q:Int)^2*norm t) := by
      unfold A B C norm
      grind
    rw [eq,ht]
    grind
  dsimp only
  rw [e,gram,de]

/-- Short vectors in the sharper ellipse can still occupy just one
direction even when the ratio p/q is close to one. -/
theorem ellipse (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q) (lt : q < p)
    (hx : Div m (T p q a b x)) (hy : Div m (T p q a b y))
    (small : height p q a b x * height p q a b y <
      3*(p:Int)*((p:Int)^3-(q:Int)^3)*(m:Int)^2) : det x y = 0 := by
  have hd := kernel_det (fun _ => primitive ha hb cop) hx hy
  by_cases he : det x y = 0
  · exact he
  have lo := Nat.pow_le_pow_left (Nat.le_of_dvd (Int.natAbs_pos.mpr he)
    (Int.ofNat_dvd_left.mp hd)) 2
  have hi := Int.ofNat_le.mpr lo
  rw [Int.natCast_pow,Nat.pow_two (det x y).natAbs,Int.natAbs_mul_self,
    show det x y * det x y = det x y^2 by grind] at hi
  have hpos : (q:Int)^3 < (p:Int)^3 := by
    exact_mod_cast Nat.pow_lt_pow_left (n := 3) lt (by decide)
  have hmul := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ 3*(p:Int)*((p:Int)^3-(q:Int)^3)
    from Int.mul_nonneg (by omega) (by omega))
  have hg := discriminant ha hb x y
  have hsq := Int.sq_nonneg (height p q a b (add x y)-height p q a b x-height p q a b y)
  dsimp only at hg
  have hh : 12*(p:Int)*((p:Int)^3-(q:Int)^3)*det x y^2 =
      4*(3*(p:Int)*((p:Int)^3-(q:Int)^3)*det x y^2) := by grind
  rw [hh,Int.mul_assoc 4] at hg
  omega

/-- Positive definiteness and the exact relation to the two norms. -/
theorem height_norm (ha : norm a = p) (hb : norm b = q) (x : E) :
    (p:Int)*height p q a b x = ((p:Int)^3-(q:Int)^3)*norm x + norm (T p q a b x) := by
  have hn : norm (T p q a b x) =
      ((p:Int)^2*norm a+(q:Int)^2*norm b)*norm x-p*q*real2 (spin a b x) := by
    simp only [formula,norm,spin,real2,bar,mul,add,smul]
    grind
  rw [hn,ha,hb]
  unfold height
  grind

/-- The transformation T/m between complementary lattices preserves
the normalized quadratic form. Both denominators have been cleared. -/
theorem dual_height (ha : norm a = p) (hb : norm b = q) (hp : 0 < p) (x : E) :
    height p q a (smul (-1) (bar b)) (T p q a b x) =
      ((p:Int)^3-(q:Int)^3)*height p q a b x := by
  have hn (z : E) (n : Int) : norm (smul n z) = n^2*norm z := by
    simp only [norm,smul]
    grind
  have hb' : norm (smul (-1) (bar b)) = q := by rw [hn,norm_bar,hb]; grind
  apply Int.eq_of_mul_eq_mul_left (show (p:Int) ≠ 0 by omega)
  rw [height_norm ha hb',compose ha hb,hn,Int.mul_left_comm (p:Int),height_norm ha hb]
  grind

theorem spin_conic (ha : norm a = p) (hb : norm b = q) (x : E) :
    let s := spin a b x
    let U := p*real2 s-(q:Int)^2*(2*norm x)
    3*q*height p q a b x^2 = 3*p*U^2+((p:Int)^3-(q:Int)^3)*(3*s.2)^2 := by
  have e : real2 (spin a b x)^2+3*(spin a b x).2^2 =
      (p:Int)*q*(2*norm x)^2 := by
    have hh (w : E) : real2 w^2+3*w.2^2 = 4*norm w := by unfold real2 norm; grind
    rw [hh,spin_norm ha hb]; grind
  have eq := congrArg (3*((p:Int)^3-(q:Int)^3) * ·) e
  dsimp only [height]
  clear e
  grind

/-- The conic half of the example for sharpness of the factor six.
The least positive x on this conic is at least 5. -/
theorem first_seven_four (x y z : Nat) (hx : 0 < x)
    (h : 3*4*x^2 = 3*7*y^2+(7^3-4^3)*z^2) : 5 ≤ x := by
  by_cases hz : 0 < z
  · have := Nat.pow_le_pow_left (show 1 ≤ z from hz) 2
    by_cases hlt : x ≤ 4
    · have := Nat.pow_le_pow_left hlt 2; omega
    · omega
  · have he : z = 0 := by omega
    rw [he] at h
    by_cases hlt : x ≤ 4
    · have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> omega
    · omega

private theorem sq_pos {z : Int} (h : z ≠ 0) : 0 < z^2 := by
  rw [show z^2 = z*z by grind]
  rcases Int.lt_or_gt_of_ne h with h|h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

theorem norm_pos (h : x ≠ (0,0)) : 0 < norm x := by
  have he : 4*norm x = (2*x.1-x.2)^2+3*x.2^2 := by unfold norm; grind
  have := Int.sq_nonneg (2*x.1-x.2)
  have := Int.sq_nonneg x.2
  by_cases hx : x.2 = 0
  · have ne : 2*x.1-x.2 ≠ 0 := by
      intro e
      exact h (Prod.ext (by dsimp; omega) hx)
    have := sq_pos ne
    omega
  · have := sq_pos hx
    omega

/-- Each represented value of the integral lattice form is the first
coordinate of an integral conic point. -/
theorem conic_point (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q)
    (lt : q < p) (hm : 0 < m) (h : Div m (T p q a b x)) (hx : x ≠ (0,0)) :
    ∃ r s t : Int, 0 < r ∧ height p q a b x = m*r ∧
      3*q*r^2 = 3*p*s^2+((p:Int)^3-(q:Int)^3)*t^2 := by
  have pos : 0 < height p q a b x := by
    have hc : (q:Int)^3 < (p:Int)^3 := by
      exact_mod_cast Nat.pow_lt_pow_left (n := 3) lt (by decide)
    have hn : 0 ≤ norm (T p q a b x) := by
      by_cases he : T p q a b x = (0,0)
      · rw [he]; decide
      · exact Int.le_of_lt (norm_pos he)
    have hp := Int.add_pos_of_pos_of_nonneg
      (Int.mul_pos (Int.sub_pos_of_lt hc) (norm_pos hx)) hn
    rw [← height_norm ha hb] at hp
    exact Int.pos_of_mul_pos_right hp (by omega)
  have i := h.times (mul (bar a) x)
  have hc : Div m (bar (T p q a b x)) := ⟨Int.dvd_sub h.1 h.2,Int.dvd_neg.mpr h.2⟩
  have j := hc.times (mul b x)
  rw [(raw_id ha hb x).1] at i
  rw [(raw_id ha hb x).2] at j
  have hs : (m:Int) ∣ p*real2 (spin a b x)-(q:Int)^2*(2*norm x) := by
    obtain ⟨s,hs⟩ := j.real
    simp only [real2,add,smul] at hs ⊢
    exact ⟨-s,by grind⟩
  have ht : (m:Int) ∣ (spin a b x).2 := by
    have hq := i.2
    have hp := j.2
    simp only [add,smul,Int.zero_add,Int.neg_mul,Int.dvd_neg,Int.ofNat_dvd_left,
      Int.natAbs_mul,Int.natAbs_natCast] at hp hq
    have hg := Nat.dvd_gcd hp hq
    rw [Nat.gcd_mul_right,show Nat.gcd p q = 1 from cop,Nat.one_mul] at hg
    exact Int.ofNat_dvd_left.mpr hg
  obtain ⟨r,er⟩ := height_dvd ha hb h
  obtain ⟨s,es⟩ := hs
  obtain ⟨t,et⟩ := ht
  rw [er] at pos
  refine ⟨r,s,3*t,Int.pos_of_mul_pos_right pos (by omega),er,?_⟩
  have eq := spin_conic ha hb x
  dsimp only at eq
  rw [er,es,et] at eq
  apply Int.eq_of_mul_eq_mul_left (show (m:Int)^2 ≠ 0 by
    have := sq_pos (show (m:Int) ≠ 0 by omega)
    omega)
  grind

end Erdos1206.Eisenstein
