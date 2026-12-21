import Erdos1206.ExactSlopes
import Erdos1206.ResidueRotation

/-!
A cubic parametrization in three variables, with a quadratic projective
inverse. Work with the four signed linear combinations A, B, C, k of the
endpoints. The inverse has positive coordinates on every ordered collision.
-/
namespace Erdos1206.CubicChart
open Collisions

def P (x y z : Int) := 3*x^2 + y^2 + 3*z^2
def L (x y z : Int) := 3*x*(P x y z - 2*z^2)
def M (x y z : Int) := y*P x y z
def R (x y z : Int) := z*(P x y z + 6*x^2)
def K (x y z : Int) := 6*x*y*z

def a (x y z : Int) := L x y z - M x y z - R x y z - K x y z
def b (x y z : Int) := L x y z + M x y z + R x y z - K x y z
def c (x y z : Int) := L x y z + M x y z - R x y z + K x y z
def d (x y z : Int) := L x y z - M x y z + R x y z + K x y z

theorem collision (x y z : Int) :
    a x y z ^ 3 + b x y z ^ 3 = c x y z ^ 3 + d x y z ^ 3 := by
  simp only [a,b,c,d,L,M,R,K,P]
  grind

theorem gap (x y z : Int) :
    c x y z + d x y z - (a x y z + b x y z) = 24*x*y*z := by
  simp only [a,b,c,d,K]
  grind

def X (A B C k : Int) := k*C+B*A
def Y (B k : Int) := k^2+3*B^2
def Z (A B C k : Int) := 3*B*C-k*A

theorem surface {u v w t : Int} (e : u^3+v^3 = w^3+t^3) :
    let A := u+v+w+t
    let B := w-u+v-t
    let C := t-u+v-w
    let k := w+t-(u+v)
    6*A*B*C = k*(3*(A^2+B^2+C^2)+k^2) := by
  dsimp only
  grind

theorem z_identity {A B C k : Int}
    (e : 6*A*B*C = k*(3*(A^2+B^2+C^2)+k^2)) :
    2*A*Z A B C k = k*(A^2+3*B^2+3*C^2+k^2) := by
  unfold Z
  grind

/-- On the surface the same scalar occurs in all four linear coordinates. -/
theorem inverse_linear {A B C k : Int}
    (e : 6*A*B*C = k*(3*(A^2+B^2+C^2)+k^2)) :
    let x := X A B C k
    let y := Y B k
    let z := Z A B C k
    k*L x y z = K x y z*A ∧ k*M x y z = K x y z*B ∧ k*R x y z = K x y z*C := by
  let x := X A B C k
  let y := Y B k
  let z := Z A B C k
  have ep : k*P x y z = 6*B*x*z := by
    have := congrArg (y * ·) e
    simp only [P,x,y,z,X,Y,Z] at *
    grind
  have e1 : 3*B*x-k*z = A*y := by simp only [x,y,z,X,Y,Z]; grind
  have e2 : B*z+k*x = C*y := by simp only [x,y,z,X,Y,Z]; grind
  change k*L x y z = K x y z*A ∧ k*M x y z = K x y z*B ∧ k*R x y z = K x y z*C
  simp only [L,M,R,K]
  have h1 := congrArg (6*x*z * ·) e1
  have h2 := congrArg (6*x*z * ·) e2
  have l := congrArg (3*x * ·) ep
  have m := congrArg (y * ·) ep
  have r := congrArg (z * ·) ep
  clear e
  refine ⟨?_,?_,?_⟩ <;> grind

/-- The projective inverse works before any gcd cancellation. -/
theorem inverse {u v w t : Int} (e : u^3+v^3 = w^3+t^3) :
    let A := u+v+w+t
    let B := w-u+v-t
    let C := t-u+v-w
    let k := w+t-(u+v)
    let x := X A B C k
    let y := Y B k
    let z := Z A B C k
    k*a x y z = 24*x*y*z*u ∧ k*b x y z = 24*x*y*z*v ∧
    k*c x y z = 24*x*y*z*w ∧ k*d x y z = 24*x*y*z*t := by
  have recombine (x y z : Int)
      (el : (w+t-(u+v))*L x y z = K x y z*(u+v+w+t))
      (em : (w+t-(u+v))*M x y z = K x y z*(w-u+v-t))
      (er : (w+t-(u+v))*R x y z = K x y z*(t-u+v-w)) :
      let k := w+t-(u+v)
      k*a x y z = 24*x*y*z*u ∧ k*b x y z = 24*x*y*z*v ∧
      k*c x y z = 24*x*y*z*w ∧ k*d x y z = 24*x*y*z*t := by
    clear e
    dsimp only [a,b,c,d,K] at *
    refine ⟨?_,?_,?_,?_⟩ <;> grind
  obtain ⟨l,m,r⟩ := inverse_linear (surface e)
  exact recombine _ _ _ l m r

/-- Conversely the three quadratics recover the original ray. -/
theorem recover (x y z : Int) :
    let A := 4*L x y z
    let B := 4*M x y z
    let C := 4*R x y z
    let k := 4*K x y z
    y*X A B C k = x*Y B k ∧ y*Z A B C k = z*Y B k := by
  simp only [X,Y,Z,L,M,R,K,P]
  constructor <;> grind

theorem positive {N : Nat} {q : Quad} (h : Good N q) :
    let u : Int := q.a
    let v : Int := q.b
    let w : Int := q.c
    let t : Int := q.d
    let A := u+v+w+t
    let B := w-u+v-t
    let C := t-u+v-w
    let k := w+t-(u+v)
    0 < X A B C k ∧ 0 < Y B k ∧ 0 < Z A B C k := by
  obtain ⟨ha,hc,hd,hb,_,he⟩ := h
  have hg := Collisions.gap hc hd hb he
  let A : Int := q.a + (q.b : Int) + q.c + q.d
  let B : Int := (q.c : Int)-q.a+q.b-q.d
  let C : Int := (q.d : Int)-q.a+q.b-q.c
  let k : Int := (q.c : Int)+q.d-((q.a : Int)+q.b)
  have pa : 0 < A := by unfold A; omega
  have pb : 0 < B := by unfold B; omega
  have pc : 0 < C := by unfold C; omega
  have pk : 0 < k := by unfold k; omega
  have ee : (q.a : Int)^3+(q.b : Int)^3 = (q.c : Int)^3+(q.d : Int)^3 := by
    simpa using congrArg Int.ofNat he
  have ez : 2*A*Z A B C k = k*(A^2+3*B^2+3*C^2+k^2) := z_identity (surface ee)
  have sq {j : Int} (p : 0 < j) : 0 < j^2 := by have := Int.mul_pos p p; grind
  have := sq pa
  have := sq pb
  have := sq pc
  have := sq pk
  change 0 < X A B C k ∧ 0 < Y B k ∧ 0 < Z A B C k
  refine ⟨Int.add_pos (Int.mul_pos pk pc) (Int.mul_pos pb pa),by unfold Y; omega,?_⟩
  have hh : 0 < 2*A*Z A B C k := by rw [ez]; exact Int.mul_pos pk (by omega)
  exact Int.pos_of_mul_pos_right hh (by omega)

open ResidueRotation

/-- Rows of the differential of (a,b,c), in the x,y,z coordinates. -/
def grad (i j : Int) (x y z : Int) : Row :=
  (27*x^2+3*y^2+3*z^2 + i*(6*x*y) + j*(18*x*z) + i*j*(-6*y*z),
   6*x*y + i*(3*x^2+3*y^2+3*z^2) + j*(2*y*z) + i*j*(-6*x*z),
   6*x*z + i*(6*y*z) + j*(9*x^2+y^2+9*z^2) + i*j*(-6*x*y))

theorem jacobian (x y z : Int) :
    det (grad (-1) (-1) x y z) (grad 1 1 x y z) (grad 1 (-1) x y z) =
      -36*(d x y z)^2 := by
  simp only [det,grad,d,L,M,R,K,P]
  grind


def form (i j x y z : Int) := L x y z+i*M x y z+j*R x y z-i*j*K x y z

/-- The gradient row is the coefficient of h. The middle term is
obtained by interchanging base point and increment. -/
theorem expansion (i j x y z u v w h : Int) :
    form i j (x+h*u) (y+h*v) (z+h*w) =
      form i j x y z + h * dot (grad i j x y z) (u,v,w) +
        h^2 * dot (grad i j u v w) (x,y,z) + h^3 * form i j u v w := by
  simp only [form,L,M,R,K,P,dot,grad]
  grind

/-- Independent of angle, multiplying the three Jacobian rows by
the cube derivatives gives the same density in the four endpoints. -/
def cubeRow (f : Int) (g : Row) : Row :=
  (3*f^2*g.1,3*f^2*g.2.1,3*f^2*g.2.2)

theorem cube_jacobian (x y z : Int) :
    det (cubeRow (a x y z) (grad (-1) (-1) x y z))
        (cubeRow (b x y z) (grad 1 1 x y z))
        (cubeRow (c x y z) (grad 1 (-1) x y z)) =
      -972*(a x y z*b x y z*c x y z*d x y z)^2 := by
  have scale (u v w : Row) (i j k : Int) :
      det (cubeRow i u) (cubeRow j v) (cubeRow k w) =
        27*(i*j*k)^2*det u v w := by
    simp only [det,cubeRow]
    grind
  rw [scale,jacobian]
  grind

/-- Polynomial part of the linear change in (177), with common
scalars removed. The output order is a,b,c,d. -/
theorem rotation (u v H : Int) :
    let p := (u+H)^2+3*v^2
    let q := u^2+3*v^2
    let X := q+H*u
    let Y := -H*v
    let U := p*X-q^2
    let V := p^2-q*X
    let x := H+2*u
    let y := -6*v
    H*a x y H = 24*(U-3*p*Y) ∧ H*b x y H = 24*(V+3*q*Y) ∧
    H*c x y H = 24*(U+3*p*Y) ∧ H*d x y H = 24*(V-3*q*Y) := by
  simp only [a,b,c,d,L,M,R,K,P]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

end Erdos1206.CubicChart
