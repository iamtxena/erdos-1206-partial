import Erdos1206.Rotation

/-!
Identities for the three coordinates x,y,t of a rotation at a prime
where the second and third norms are invertible. Here n = x²+3y².
Rows are ordered a,b,c,d so that a³+b³=c³+d³. Polynomial identities
are over the integers and can be reduced at any modulus.
-/
namespace Erdos1206.ResidueRotation

def n (x y : Int) := x^2 + 3*y^2
def A (x y : Int) := n x y*(x-3*y)-1
def B (x y : Int) := n x y^2-x+3*y
def C (x y : Int) := n x y*(x+3*y)-1
def D (x y : Int) := n x y^2-x-3*y

/-- t = q²R and (X,Y) = qR(x,y) in the original rotation. -/
theorem normalized (q R x y : Int) :
    let p := n x y*q
    let X := q*R*x
    let Y := q*R*y
    let t := q^2*R
    let U := p*X-q^2*R
    let V := p^2*R-q*X
    U-3*p*Y = t*A x y ∧ V+3*q*Y = t*B x y ∧
    U+3*p*Y = t*C x y ∧ V-3*q*Y = t*D x y := by
  simp only [A,B,C,D]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

/-- u,v are the two midpoints and k is the smaller signed gap divided by 6. -/
theorem conic (z u v k : Int) :
    (u-3*z*k)^3+(v+3*k)^3-((u+3*z*k)^3+(v-3*k)^3) =
      -18*k*(z*u^2-v^2+3*(z^3-1)*k^2) := by grind

/-- Dividing this identity by z³-1, when permitted, gives the norm
condition for the inverse x=(u+t)/(zt), y=k/t. -/
theorem inverse_norm (z u v k t : Int) :
    (z^3-1)*((u+t)^2+3*z^2*k^2-z^3*t^2) =
      z^2*(z*u^2-v^2+3*(z^3-1)*k^2) -
      ((z^3-1)*t-u-z*v)*((z^3-1)*t-u+z*v) := by grind

theorem inverse_linear (x y t : Int) :
    let z := n x y
    let u := t*(z*x-1)
    let v := t*(z^2-x)
    u+z*v = (z^3-1)*t ∧
    (u+t)^2+3*z^2*(t*y)^2 = z^3*t^2 ∧
    2*u*t+u^2+3*z^2*(t*y)^2 = (z^3-1)*t^2 := by
  simp only [n]
  refine ⟨?_,?_,?_⟩ <;> grind

abbrev Row := Int × Int × Int
def det (u v w : Row) :=
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1) - u.2.1*(v.1*w.2.2-v.2.2*w.1) +
  u.2.2*(v.1*w.2.1-v.2.1*w.1)

def gradA (x y t : Int) : Row :=
  (t*(2*x*(x-3*y)+n x y),t*(6*y*(x-3*y)-3*n x y),A x y)
def gradB (x y t : Int) : Row :=
  (t*(4*x*n x y-1),t*(12*y*n x y+3),B x y)
def gradC (x y t : Int) : Row :=
  (t*(2*x*(x+3*y)+n x y),t*(6*y*(x+3*y)+3*n x y),C x y)
def gradD (x y t : Int) : Row :=
  (t*(4*x*n x y-1),t*(12*y*n x y-3),D x y)

def dot (u v : Row) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

private theorem linearize (x y t i j k m : Int) :
    m^2 ∣ (t+m*k)*A (x+m*i) (y+m*j)-t*A x y-m*dot (gradA x y t) (i,j,k) ∧
    m^2 ∣ (t+m*k)*B (x+m*i) (y+m*j)-t*B x y-m*dot (gradB x y t) (i,j,k) := by
  let e := 2*x*i+6*y*j+m*n i j
  let f := i-3*j
  let a := e*(x-3*y)+n x y*f+m*e*f
  let b := 2*n x y*e+m*e^2-f
  have ea : A (x+m*i) (y+m*j) = A x y+m*a := by simp only [A,a,e,f,n]; grind
  have eb : B (x+m*i) (y+m*j) = B x y+m*b := by simp only [B,b,e,f,n]; grind
  rw [ea,eb]
  refine ⟨⟨k*a+t*(n i j*(x-3*y)+e*f),?_⟩,⟨k*b+t*(2*n x y*n i j+e^2),?_⟩⟩ <;>
    simp only [gradA,gradB,dot,a,b,e,f] <;> grind

theorem first_digit (x y t i j k m : Int) :
    m^2 ∣ (t+m*k)*A (x+m*i) (y+m*j)-t*A x y-m*dot (gradA x y t) (i,j,k) ∧
    m^2 ∣ (t+m*k)*B (x+m*i) (y+m*j)-t*B x y-m*dot (gradB x y t) (i,j,k) ∧
    m^2 ∣ (t+m*k)*C (x+m*i) (y+m*j)-t*C x y-m*dot (gradC x y t) (i,j,k) ∧
    m^2 ∣ (t+m*k)*D (x+m*i) (y+m*j)-t*D x y-m*dot (gradD x y t) (i,j,k) := by
  obtain ⟨ha,hb⟩ := linearize x y t i j k m
  have hc (x y : Int) : A x (-y) = C x y := by simp only [A,C,n]; grind
  have hd (x y : Int) : B x (-y) = D x y := by simp only [B,D,n]; grind
  have u : dot (gradA x (-y) t) (i,-j,k) = dot (gradC x y t) (i,j,k) := by
    simp only [dot,gradA,gradC,hc,n]; grind
  have v : dot (gradB x (-y) t) (i,-j,k) = dot (gradD x y t) (i,j,k) := by
    simp only [dot,gradB,gradD,hd,n]; grind
  have h := linearize x (-y) t i (-j) k m
  rw [show -y+m*(-j) = -(y+m*j) by grind,hc,hc,hd,hd,u,v] at h
  exact ⟨ha,hb,h⟩

/-- All four minors of the differential. A nonzero reduced coordinate
gives a unit minor in residue characteristic greater than 3. -/
theorem minors (x y t : Int) :
    det (gradA x y t) (gradB x y t) (gradC x y t) = 6*(t*D x y)^2 ∧
    det (gradA x y t) (gradB x y t) (gradD x y t) = -6*(t*C x y)^2 ∧
    det (gradA x y t) (gradC x y t) (gradD x y t) = -6*(t*B x y)^2 ∧
    det (gradB x y t) (gradC x y t) (gradD x y t) = 6*(t*A x y)^2 := by
  simp only [det,gradA,gradB,gradC,gradD,A,B,C,D,n]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

/-- At a zero row with x³=1, y=0 the simultaneous lift of a,b has
determinant 18t²x², invertible even after dividing both outputs by ℓ. -/
theorem root_pair (x t : Int) :
    (gradA x 0 t).1*(gradB x 0 t).2.1-(gradA x 0 t).2.1*(gradB x 0 t).1 =
      18*t^2*x^2 + 12*t^2*x^2*(x^3-1) := by
  simp only [gradA,gradB,n]; grind

end Erdos1206.ResidueRotation
