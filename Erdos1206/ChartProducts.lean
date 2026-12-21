import Erdos1206.ExactSlopes
import Erdos1206.TwoSlopes

/-!
Symmetric products for the three inverse rotations. In this file
D, M and F represent FOUR times the quantities in the Round 29 notes.
The identities need no primality or coprimality hypotheses once the
six variables satisfy the normalized surface equation.
-/
namespace Erdos1206.ChartProducts
open Collisions TwoSlopes

def Eqn (a b c u v w : Nat) :=
  3*(a^2*u^2+b^2*v^2+c^2*w^2)+(a*b*c)^2 = 6*u*v*w

def D (b c u : Nat) := 3*u^2+(b*c)^2
def M (a u v w : Nat) := v*w+a^2*u
def F (a u v w : Nat) := 3*v*w-a^2*u

variable {a b c u v w : Nat}

theorem normalize {e : Quad} (he : Good e.b e) (pr : Rotation.gcd e = 1) :
    let i := Nat.gcd (e.c+e.d) (e.a+e.b)
    let j := Nat.gcd (e.c-e.a) (e.b-e.d)
    let l := Nat.gcd (e.d-e.a) (e.b-e.c)
    K e = i*j*l ∧ X e = i*(X e/i) ∧ Y e = j*(Y e/j) ∧ Z e = l*(Z e/l) ∧
    Eqn i j l (X e/i) (Y e/j) (Z e/l) := by
  have hs := (sector he).eq
  have hk := (sector he).pos
  obtain ⟨_,ac,cd,db,_,h⟩ := he
  have hp : K e = _ := (SlopeProduct.gcd_product ac cd db h pr).symm
  have aux (x y : Nat) : x+y = Nat.gcd x y *((x+y)/Nat.gcd x y) :=
    (Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))).symm
  refine ⟨hp,aux _ _,aux _ _,aux _ _,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hk
  unfold Surface at hs
  have x : X e = _ := aux (e.c+e.d) (e.a+e.b)
  have y : Y e = _ := aux (e.c-e.a) (e.b-e.d)
  have z : Z e = _ := aux (e.d-e.a) (e.b-e.c)
  rw [hp,x,y,z] at hs
  rw [hp]
  simp only [X,Y,Z]
  clear hk h ac cd db pr x y z hp
  grind

theorem Eqn.cycle (h : Eqn a b c u v w) : Eqn b c a v w u := by
  unfold Eqn at *
  grind

theorem Eqn.restore (h : Eqn a b c u v w) (hu : 0 < u) :
    F a u v w + a^2*u = 3*v*w := by
  apply Nat.sub_add_cancel
  apply Nat.le_of_mul_le_mul_left _ hu
  unfold Eqn at h
  grind

theorem Eqn.products (h : Eqn a b c u v w) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    D b c u * M a u v w = F b v w u * F c w u v ∧
    D b c u * F a u v w = 3*M b v w u*M c w u v := by
  have ha := h.restore hu
  have hb := h.cycle.restore hv
  have hc := h.cycle.cycle.restore hw
  unfold D M
  unfold Eqn at h
  constructor <;> grind

/-- D₁ D₂ D₃ = 3 F₁ F₂ F₃ = 9 M₁ M₂ M₃. -/
theorem Eqn.total (h : Eqn a b c u v w) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    D b c u * D c a v * D a b w = 3*(F a u v w * F b v w u * F c w u v) ∧
    F a u v w * F b v w u * F c w u v = 3*(M a u v w * M b v w u * M c w u v) := by
  obtain ⟨x,x'⟩ := h.products hu hv hw
  obtain ⟨y,_⟩ := h.cycle.products hv hw hu
  obtain ⟨z,_⟩ := h.cycle.cycle.products hw hu hv
  have j : 0 < M b v w u := Nat.add_pos_left (Nat.mul_pos hw hu) _
  have l : 0 < M c w u v := Nat.add_pos_left (Nat.mul_pos hu hv) _
  clear h
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos j l)
    rw [show M b v w u*M c w u v*(D b c u*D c a v*D a b w) =
        (D c a v*M b v w u)*(D a b w*M c w u v)*D b c u by grind,
        y,z,show F c w u v*F a u v w*(F a u v w*F b v w u)*D b c u =
        F c w u v*F a u v w*F b v w u*(D b c u*F a u v w) by grind,x']
    grind
  · rw [Nat.mul_assoc,← x,show F a u v w*(D b c u*M a u v w) =
      (D b c u*F a u v w)*M a u v w by grind,x']
    grind

end Erdos1206.ChartProducts
