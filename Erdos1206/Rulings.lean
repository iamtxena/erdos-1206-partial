import Erdos1206.Rotation

/-!
Compare two binary quadratic forms at equal nonzero values. In the
square determinant case the two rational isometries through the point
have denominators with small product. All formulas are integral.
-/
namespace Erdos1206.Rulings
open Rotation

structure Bin where
  a : Int
  b : Int
  c : Int

def val (F : Bin) (x : Z) := F.a*x.1^2 + 2*F.b*x.1*x.2 + F.c*x.2^2
def det (F : Bin) := F.a*F.c - F.b^2
def J (F : Bin) (x : Z) : Z := (-(F.b*x.1+F.c*x.2),F.a*x.1+F.b*x.2)

/-- The form r N(γ) + t (X + 3sY) with X + θY = z γ². -/
def endpoint (r t s : Int) (z : Z) : Bin :=
  ⟨r+t*(z.1+3*s*z.2),3*t*(s*z.1-z.2),3*r-3*t*(z.1+3*s*z.2)⟩

theorem eval_endpoint (r t s : Int) (z x : Z) :
    val (endpoint r t s z) x = r*size x +
      t*((mul z (mul x x)).1 + 3*s*(mul z (mul x x)).2) := by
  simp only [val,endpoint,size,mul]
  grind

/-- Negative determinants for U ± 3pY and V ∓ 3qY. -/
theorem determinants {p q s : Int} {z : Z} (hz : size z = p*q) (hs : s^2 = 1) :
    -det (endpoint (-(q^2)) p s z) = 3*q*(4*p^3-q^3) ∧
    -det (endpoint (p^2) (-q) s z) = 3*p*(4*q^3-p^3) := by
  have key (r t : Int) : -det (endpoint r t s z) = 3*(4*t^2*(p*q)-r^2) := by
    rw [← hz]
    simp only [det,endpoint,size]
    grind
  rw [key,key]
  constructor <;> grind

variable {F G : Bin} {x y : Z} {n a b : Nat}

def coord (x : Z) (i : Bool) : Int := if i then x.2 else x.1

private theorem skew (h : val F x = n) (i j : Bool) :
    (n:Int) ∣ coord (J F x) i * coord x j - coord x i * coord (J F x) j := by
  unfold val at h
  cases i <;> cases j <;> simp only [coord,J,ite_true,ite_false,Bool.false_eq_true]
  · exact ⟨0,by grind⟩
  · exact ⟨-1,by grind⟩
  · exact ⟨1,by grind⟩
  · exact ⟨0,by grind⟩

private theorem square (h : val F x = n) (i j : Bool) :
    (n:Int) ∣ coord (J F x) i * coord (J F x) j + det F * coord x i * coord x j := by
  unfold val at h
  cases i <;> cases j <;> simp only [coord,J,det,ite_true,ite_false,Bool.false_eq_true]
  · exact ⟨F.c,by grind⟩
  · exact ⟨-F.b,by grind⟩
  · exact ⟨-F.b,by grind⟩
  · exact ⟨F.a,by grind⟩

abbrev Matrix := Bool → Bool → Int

/-- Numerator entries before swapping the columns and negating
the new second column, with denominator bn. -/
def num (F G : Bin) (x y : Z) (a b : Int) : Matrix := fun i j =>
  b*coord y i*coord (J F x) j - a*coord (J G y) i*coord x j

def act (M : Matrix) (v : Z) : Z :=
  (M false true*v.1-M false false*v.2,M true true*v.1-M true false*v.2)

/-- The two signs of a give the two isometries sending x to y. -/
theorem isometry (hx : val F x = n) (hy : val G y = n) {a b : Int}
    (hd : b^2*det F = a^2*det G) (v : Z) :
    act (num F G x y a b) x = (b*n*y.1,b*n*y.2) ∧
    val G (act (num F G x y a b) v) = (b*n)^2 * val F v := by
  let u := (J F x).2*v.1 - (J F x).1*v.2
  let t := x.1*v.2 - x.2*v.1
  have bound : u^2 + det F*t^2 = n*val F v := by
    simp only [val,J,det,u,t] at hx ⊢
    grind
  have orth (i j : Int) : val G (i*y.1+j*(J G y).1,i*y.2+j*(J G y).2) =
      (i^2+det G*j^2)*n := by
    simp only [val,J,det] at hy ⊢
    grind
  constructor
  · simp only [act,num,coord,J,val,Prod.mk.injEq,ite_true,ite_false,Bool.false_eq_true] at hx ⊢
    constructor <;> grind
  · have eq : act (num F G x y a b) v =
        (b*u*y.1+a*t*(J G y).1,b*u*y.2+a*t*(J G y).2) := by
      simp only [act,num,coord,u,t,Prod.mk.injEq,ite_true,ite_false,Bool.false_eq_true]
      constructor <;> grind
    rw [eq,orth]
    grind

/-- Every mixed entry product vanishes modulo n, even for
imprimitive vectors and at primes dividing either determinant. -/
theorem mixed (hx : val F x = n) (hy : val G y = n) {a b : Int}
    (hd : b^2*det F = a^2*det G) (i j k l : Bool) :
    (n:Int) ∣ num F G x y a b i j * num F G x y (-a) b k l := by
  have h1 := Int.dvd_mul_of_dvd_right (b := b^2*coord y i*coord y k) (square hx j l)
  have h2 := Int.dvd_mul_of_dvd_right (b := a^2*coord x j*coord x l) (square hy i k)
  have h3 := Int.dvd_mul_of_dvd_right (b := a*b*coord y i*coord (J G y) k) (skew hx j l)
  have h4 := Int.dvd_mul_of_dvd_right (b := a*b*coord x j*coord (J F x) l) (skew hy i k)
  have transfer {s t : Int} (hs : (n:Int) ∣ s) (he : t = s) : (n:Int) ∣ t := he ▸ hs
  apply transfer (Int.dvd_add (Int.dvd_sub h1 h2) (Int.dvd_sub h3 h4))
  unfold num
  grind

def content (m : Nat) (M : Matrix) :=
  Nat.gcd m (Nat.gcd (Nat.gcd (M false false).natAbs (M false true).natAbs)
     (Nat.gcd (M true false).natAbs (M true true).natAbs))

def denom (m : Nat) (M : Matrix) := m / content m M

private theorem combine {m t : Nat} {M : Matrix} (hm : n ∣ m)
    (h : ∀ i j, n ∣ t*(M i j).natAbs) : n ∣ t*content m M := by
  simp only [content,← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_trans hm (Nat.dvd_mul_left _ _))
    (Nat.dvd_gcd (Nat.dvd_gcd (h _ _) (h _ _)) (Nat.dvd_gcd (h _ _) (h _ _)))

private theorem reduce {M T : Matrix} (hn : 0 < n)
    (h : ∀ i j k l, (n:Int) ∣ M i j * T k l) :
    denom (b*n) M * denom (b*n) T ∣ b^2*n := by
  let m := b*n
  have hm : n ∣ m := Nat.dvd_mul_left _ _
  have both : n ∣ content m T * content m M := by
    apply combine hm
    intro i j
    rw [Nat.mul_comm]
    apply combine hm
    intro k l
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp (h i j k l)
  have he (A : Matrix) : content m A * denom m A = m :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  obtain ⟨v,hv⟩ := both
  refine ⟨v,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hn
  change n*(b^2*n) = n*(denom m M*denom m T*v)
  calc
    _ = m*m := by unfold m; grind
    _ = (content m T*denom m T)*(content m M*denom m M) := by rw [he,he]
    _ = _ := by grind

/-- If the determinant ratio is (a/b)², the reduced denominators
of the two maps have product dividing b²n. At least one of the
two denominators is therefore at most b times the square root of n. -/
theorem denominators (hn : 0 < n) (hx : val F x = n) (hy : val G y = n)
    (hd : (b:Int)^2*det F = (a:Int)^2*det G) :
    denom (b*n) (num F G x y a b) * denom (b*n) (num F G x y (-(a:Int)) b) ∣ b^2*n :=
  reduce hn (mixed hx hy hd)

end Erdos1206.Rulings
