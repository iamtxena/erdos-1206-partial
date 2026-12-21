import Erdos1206.Rulings

/-!
The polar form of the determinant gives a projective invariant of two
binary quadratics. In the rotation boxes it recovers the ratio p/q even
if the two endpoint values are individually rescaled.
-/
namespace Erdos1206.PairInvariant
open Rulings Rotation

def pol (F H : Bin) : Int := F.a*H.c + F.c*H.a - 2*F.b*H.b

def scale (t : Int) (F : Bin) : Bin := ⟨t*F.a,t*F.b,t*F.c⟩

def pull (F : Bin) (x y : Z) : Bin :=
  ⟨val F x, F.a*x.1*y.1 + F.b*(x.1*y.2+x.2*y.1) + F.c*x.2*y.2,val F y⟩

def wedge (x y : Z) : Int := x.1*y.2 - x.2*y.1

theorem val_pull (F : Bin) (x y z : Z) :
    val (pull F x y) z = val F (x.1*z.1+y.1*z.2,x.2*z.1+y.2*z.2) := by
  simp only [pull,val]; grind

theorem det_pull (F : Bin) (x y : Z) :
    det (pull F x y) = wedge x y ^ 2 * det F := by
  simp only [pull,val,wedge,det]; grind

theorem pol_pull (F H : Bin) (x y : Z) :
    pol (pull F x y) (pull H x y) = wedge x y ^ 2 * pol F H := by
  simp only [pull,val,wedge,pol]; grind

def Same (F H G K : Bin) :=
  pol F H ^ 2 * (det G * det K) = pol G K ^ 2 * (det F * det H)

theorem invariant {F H G K : Bin} {x y : Z} {u v w : Int}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (left : scale u F = scale w (pull G x y))
    (right : scale v H = scale w (pull K x y)) : Same F H G K := by
  have ds (t : Int) (A : Bin) : det (scale t A) = t^2 * det A := by
    simp only [det,scale]; grind
  have ps (t s : Int) (A B : Bin) : pol (scale t A) (scale s B) = t*s * pol A B := by
    simp only [pol,scale]; grind
  have a := congrArg det left
  have b := congrArg det right
  have c : pol (scale u F) (scale v H) = pol (scale w (pull G x y)) (scale w (pull K x y)) := by rw [left,right]
  rw [ds,ds,det_pull] at a b
  rw [ps,ps,pol_pull] at c
  unfold Same
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (Int.mul_ne_zero hu hu) (Int.mul_ne_zero hv hv))
  calc
    _ = (u*v*pol F H)^2 * (det G * det K) := by grind
    _ = pol G K ^ 2 * ((u^2 * det F)*(v^2 * det H)) := by rw [a,b,c]; grind
    _ = _ := by grind

def U (p q s : Int) (z : Z) := endpoint (-(q^2)) p s z
def V (p q s : Int) (z : Z) := endpoint (p^2) (-q) s z

theorem polar {p q : Int} {z : Z} (hz : size z = p*q) (a b s c d t : Int) :
    pol (endpoint a b s z) (endpoint c d t z) =
      6 * (a*c - b*d*(1+3*s*t)*(p*q)) := by
  rw [← hz]
  simp only [pol,endpoint,size]; grind

theorem values {p q s t : Int} {z : Z} (hz : size z = p*q) (hs : s^2 = 1) :
    pol (U p q s z) (U p q (-s) z) = 6*q*(q^3+2*p^3) ∧
    pol (V p q s z) (V p q (-s) z) = 6*p*(p^3+2*q^3) ∧
    pol (U p q s z) (V p q t z) = 18*s*t*p^2*q^2 := by
  unfold U V
  rw [polar hz,polar hz,polar hz]
  have e : 1+3*s*(-s) = -2 := by grind
  rw [e]
  constructor
  · grind
  · constructor <;> grind

private theorem parallel {a b c d : Int} (_pa : 0 < a) (_pc : 0 < c)
    (pb : 0 < b) (pd : 0 < d) (ab : b < 4*a) (cd : d < 4*c)
    (eq : (b+2*a)^2 * (4*c-d)^2 = (d+2*c)^2 * (4*a-b)^2) :
    a*d = b*c := by
  have p := Int.mul_pos (show 0 < b+2*a by omega) (show 0 < 4*c-d by omega)
  have q := Int.mul_pos (show 0 < d+2*c by omega) (show 0 < 4*a-b by omega)
  have fac : ((b+2*a)*(4*c-d)-(d+2*c)*(4*a-b)) *
      ((b+2*a)*(4*c-d)+(d+2*c)*(4*a-b)) = 0 := by grind
  have := (Int.mul_eq_zero.mp fac).resolve_right (by omega)
  grind

private theorem cross {a b c d : Int} (pb : 0 < b) (pd : 0 < d)
    (ab : b < a) (cd : d < c)
    (eq : a*b*((4*c-d)*(4*d-c)) = c*d*((4*a-b)*(4*b-a))) :
    a*d = b*c := by
  have le := Int.mul_lt_mul_of_pos_left cd (show 0 < a by omega)
  have lt := Int.mul_lt_mul_of_pos_right ab pd
  have fac : (a*d-b*c)*(a*c-b*d) = 0 := by grind
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp fac).resolve_right (by omega))

private theorem cube {x y : Int} (px : 0 < x) (py : 0 < y) (eq : x^3 = y^3) : x = y := by
  have a := Int.mul_pos px py
  have b := Int.sq_nonneg x
  have c := Int.sq_nonneg y
  have fac : (x-y)*(x^2+x*y+y^2) = 0 := by grind
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp fac).resolve_right (by omega))

variable {p q r w s t : Int} {z y : Z}

private theorem recover (pp : 0 < p) (pq : 0 < q) (pr : 0 < r) (pw : 0 < w)
    (eq : p^3*w^3 = q^3*r^3) : p*w = q*r :=
  cube (Int.mul_pos pp pw) (Int.mul_pos pq pr) (by grind)

theorem recover_u (hz : size z = p*q) (hy : size y = r*w) (hs : s^2 = 1) (ht : t^2 = 1)
    (pp : 0 < p) (pq : 0 < q) (pr : 0 < r) (pw : 0 < w)
    (ab : q^3 < 4*p^3) (cd : w^3 < 4*r^3)
    (eq : Same (U p q s z) (U p q (-s) z) (U r w t y) (U r w (-t) y)) :
    p*w = q*r := by
  apply recover pp pq pr pw
  apply parallel (Int.pow_pos pp) (Int.pow_pos pr) (Int.pow_pos pq) (Int.pow_pos pw) ab cd
  unfold Same at eq
  rw [(values (t:=s) hz hs).1,(values (t:=t) hy ht).1] at eq
  have h (p q s : Int) (z : Z) (hz : size z = p*q) (hs : s^2 = 1) :
      det (U p q s z) = -(3*q*(4*p^3-q^3)) := by
    have := (determinants hz hs).1
    unfold U; omega
  rw [h _ _ _ _ hz hs,h _ _ (-s) _ hz (by grind),h _ _ _ _ hy ht,
    h _ _ (-t) _ hy (by grind)] at eq
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (324:Int) ≠ 0)
    (Int.mul_ne_zero (Int.ne_of_gt (Int.pow_pos (m:=2) pq)) (Int.ne_of_gt (Int.pow_pos (m:=2) pw))))
  grind

theorem recover_v (hz : size z = p*q) (hy : size y = r*w) (hs : s^2 = 1) (ht : t^2 = 1)
    (pp : 0 < p) (pq : 0 < q) (pr : 0 < r) (pw : 0 < w)
    (ab : p^3 < 4*q^3) (cd : r^3 < 4*w^3)
    (eq : Same (V p q s z) (V p q (-s) z) (V r w t y) (V r w (-t) y)) :
    p*w = q*r := by
  apply recover pp pq pr pw
  symm
  apply parallel (Int.pow_pos pq) (Int.pow_pos pw) (Int.pow_pos pp) (Int.pow_pos pr) ab cd
  unfold Same at eq
  rw [(values (t:=s) hz hs).2.1,(values (t:=t) hy ht).2.1] at eq
  have h (p q s : Int) (z : Z) (hz : size z = p*q) (hs : s^2 = 1) :
      det (V p q s z) = -(3*p*(4*q^3-p^3)) := by
    have := (determinants hz hs).2
    unfold V; omega
  rw [h _ _ _ _ hz hs,h _ _ (-s) _ hz (by grind),h _ _ _ _ hy ht,
    h _ _ (-t) _ hy (by grind)] at eq
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (324:Int) ≠ 0)
    (Int.mul_ne_zero (Int.ne_of_gt (Int.pow_pos (m:=2) pp)) (Int.ne_of_gt (Int.pow_pos (m:=2) pr))))
  grind

theorem recover_cross {s' t' : Int} (hz : size z = p*q) (hy : size y = r*w)
    (hs : s^2 = 1) (ht : t^2 = 1) (hs' : s'^2 = 1) (ht' : t'^2 = 1)
    (pp : 0 < p) (pq : 0 < q) (pr : 0 < r) (pw : 0 < w)
    (ab : q^3 < p^3) (cd : w^3 < r^3)
    (eq : Same (U p q s z) (V p q s' z) (U r w t y) (V r w t' y)) :
    p*w = q*r := by
  apply recover pp pq pr pw
  apply cross (Int.pow_pos pq) (Int.pow_pos pw) ab cd
  have pair (p q s t : Int) (z : Z) (hz : size z = p*q) (hs : s^2 = 1) (ht : t^2 = 1) :
      pol (U p q s z) (V p q t z) ^ 2 = 324*p^4*q^4 ∧
      det (U p q s z) * det (V p q t z) = 9*p*q*((4*p^3-q^3)*(4*q^3-p^3)) := by
    constructor
    · rw [(values hz hs).2.2]
      rw [show (18*s*t*p^2*q^2)^2 = s^2*t^2*(324*p^4*q^4) by grind,hs,ht]
      grind
    · unfold U V
      have := (determinants hz hs).1
      have := (determinants hz ht).2
      grind
  unfold Same at eq
  rw [(pair _ _ _ _ _ hz hs hs').1,(pair _ _ _ _ _ hz hs hs').2,
    (pair _ _ _ _ _ hy ht ht').1,(pair _ _ _ _ _ hy ht ht').2] at eq
  have pos := Int.mul_pos (Int.mul_pos pp pq) (Int.mul_pos pr pw)
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by decide : (2916:Int) ≠ 0)
    (Int.ne_of_gt pos))
  grind

end Erdos1206.PairInvariant
