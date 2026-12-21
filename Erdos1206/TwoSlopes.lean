import Erdos1206.Rotation

/-!
Two slope projections have a quadratic ambiguity. Ordering picks a
unique branch, giving injectivity on primitive positive collisions.
-/

namespace Erdos1206.TwoSlopes
open Collisions

def Surface (k x y z : Nat) : Prop :=
  k*(3*(x^2+y^2+z^2)+k^2) = 6*x*y*z

structure Sector (k x y z : Nat) : Prop where
  pos : 0 < k
  left : k < y
  right : k < z
  big : y+z+k < x
  eq : Surface k x y z

def K (w : Quad) := w.c+w.d-(w.a+w.b)
def X (w : Quad) := w.c+w.d+(w.a+w.b)
def Y (w : Quad) := (w.c-w.a)+(w.b-w.d)
def Z (w : Quad) := (w.d-w.a)+(w.b-w.c)

theorem sector {w : Quad} (hw : Good w.b w) : Sector (K w) (X w) (Y w) (Z w) := by
  have he := symmetric hw
  obtain ⟨ha,hac,hcd,hdb,_,h⟩ := hw
  have hg := gap hac hcd hdb h
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold K; omega
  · unfold K Y; omega
  · unfold K Z; omega
  · unfold K X Y Z; omega
  · rw [show X w = 2*(params w).u+(params w).k by simp only [X,params]; omega,
        show Y w = 2*(params w).v+(params w).k by simp only [Y,params]; omega,
        show Z w = 2*(params w).w+(params w).k by simp only [Z,params]; omega]
    change Surface (params w).k _ _ _
    unfold Surface
    clear ha hac hcd hdb h hg
    grind

variable {k x y z x' y' z' : Nat}

theorem Sector.scale (h : Sector k x y z) {n : Nat} (hn : 0 < n) :
    Sector (n*k) (n*x) (n*y) (n*z) := by
  refine ⟨Nat.mul_pos hn h.pos,Nat.mul_lt_mul_of_pos_left h.left hn,
    Nat.mul_lt_mul_of_pos_left h.right hn,?_,?_⟩
  · rw [← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_lt_mul_of_pos_left h.big hn
  · have := congrArg (n^3 * ·) h.eq
    unfold Surface
    grind

theorem Sector.branches (h : Sector k x y z) :
    y*z < k*x ∧ k*y < x*z ∧ k*z < x*y := by
  obtain ⟨hk,hy,hz,hx,he⟩ := h
  have hi := Nat.pow_lt_pow_left (n := 2) hx (by decide)
  have ht : 3*(x^2+y^2+z^2)+k^2 < 6*x^2 := by grind
  have h1 := Nat.mul_lt_mul_of_pos_left ht hk
  unfold Surface at he
  rw [he] at h1
  refine ⟨Nat.lt_of_mul_lt_mul_left (a := 6*x) ?_,?_,?_⟩
  · grind
  · rw [Nat.mul_comm k]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  · rw [Nat.mul_comm k]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)

/-- Vieta's second root. -/
theorem other (h : Surface k x y z) (h' : Surface k x' y z) (hne : x ≠ x') :
    k*x+k*x' = 2*y*z := by
  have eq : x*(k*x+k*x') + x'*(2*y*z) = x'*(k*x+k*x') + x*(2*y*z) := by
    unfold Surface at h h'
    grind
  have aux {a b s t : Nat} (h : a < b) (e : a*s+b*t = b*s+a*t) : s = t := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d by omega)
    rw [Nat.add_mul,Nat.add_mul] at e
    omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact aux hlt eq
  · exact aux hlt eq.symm

theorem Sector.unique (h : Sector k x y z) (h' : Sector k x' y' z')
    (two : (x = x' ∧ y = y') ∨ (x = x' ∧ z = z') ∨ (y = y' ∧ z = z')) :
    x = x' ∧ y = y' ∧ z = z' := by
  have hb := h.branches
  have hb' := h'.branches
  have he := h.eq
  have he' := h'.eq
  unfold Surface at he he'
  rcases two with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases hn : z = z'
    · exact ⟨rfl,rfl,hn⟩
    have := other (k := k) (y := x) (z := y) (by unfold Surface; grind)
      (by unfold Surface; grind) hn
    rw [Nat.mul_assoc] at this
    omega
  · by_cases hn : y = y'
    · exact ⟨rfl,hn,rfl⟩
    have := other (k := k) (y := x) (z := z) (by unfold Surface; grind)
      (by unfold Surface; grind) hn
    rw [Nat.mul_assoc] at this
    omega
  · by_cases hn : x = x'
    · exact ⟨hn,rfl,rfl⟩
    have := other h.eq h'.eq hn
    rw [Nat.mul_assoc] at this
    omega

/-- Each column is (numerator + denominator)/(numerator - denominator)
before reducing fractions. This Mobius transformation is injective. -/
def Agree (f : Quad → Nat) (w v : Quad) := K v * f w = K w * f v

theorem slope_iff {a b a' b' : Nat} (h : b ≤ a) (h' : b' ≤ a') :
    (a'-b')*(a+b) = (a-b)*(a'+b') ↔ a*b' = a'*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h'
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  constructor <;> intro he <;> grind

private theorem restore {w : Quad} (hw : Good w.b w) :
    4*w.a + Y w + Z w + K w = X w ∧ 4*w.b+K w = X w+Y w+Z w ∧
    4*w.c+Z w = X w+Y w+K w ∧ 4*w.d+Y w = X w+Z w+K w := by
  obtain ⟨ha,hac,hcd,hdb,_,h⟩ := hw
  have := gap hac hcd hdb h
  simp only [K,X,Y,Z]
  omega

theorem injective {w v : Quad} (hw : Good w.b w) (hv : Good v.b v)
    (pw : Rotation.gcd w = 1) (pv : Rotation.gcd v = 1)
    (two : (Agree X w v ∧ Agree Y w v) ∨ (Agree X w v ∧ Agree Z w v) ∨
      (Agree Y w v ∧ Agree Z w v)) : w = v := by
  have kp := (sector hw).pos
  have lp := (sector hv).pos
  have h' := (sector hv).scale kp
  rw [Nat.mul_comm (K w) (K v)] at h'
  obtain ⟨ex,ey,ez⟩ := ((sector hw).scale lp).unique h' two
  have m : Narrow.dil (K v) w = Narrow.dil (K w) v := by
    obtain ⟨ea,eb,ec,ed⟩ := restore hw
    obtain ⟨fa,fb,fc,fd⟩ := restore hv
    have em := Nat.mul_comm (K w) (K v)
    replace ea := congrArg (K v * ·) ea
    replace eb := congrArg (K v * ·) eb
    replace ec := congrArg (K v * ·) ec
    replace ed := congrArg (K v * ·) ed
    replace fa := congrArg (K w * ·) fa
    replace fb := congrArg (K w * ·) fb
    replace fc := congrArg (K w * ·) fc
    replace fd := congrArg (K w * ·) fd
    simp only [Nat.mul_add,Nat.mul_left_comm (K v) 4,Nat.mul_left_comm (K w) 4]
      at ea eb ec ed fa fb fc fd
    simp only [Narrow.dil,Quad.mk.injEq]
    omega
  have eq := congrArg Rotation.gcd m
  have scale (t : Nat) (q : Quad) : Rotation.gcd (Narrow.dil t q) = t*Rotation.gcd q := by
    simp only [Rotation.gcd,Narrow.dil,Nat.gcd_mul_left]
  rw [scale,scale,pw,pv,Nat.mul_one,Nat.mul_one] at eq
  rw [eq] at m
  simp only [Narrow.dil,Quad.mk.injEq] at m
  have e1 := Nat.eq_of_mul_eq_mul_left kp m.1
  have e2 := Nat.eq_of_mul_eq_mul_left kp m.2.1
  have e3 := Nat.eq_of_mul_eq_mul_left kp m.2.2.1
  have e4 := Nat.eq_of_mul_eq_mul_left kp m.2.2.2
  cases w; cases v
  exact Quad.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨e1,e2,e3,e4⟩

end Erdos1206.TwoSlopes
