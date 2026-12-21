import Erdos1206.PositivePoint

/-! Recover the slot type and p/q simultaneously from the invariant. -/
namespace Erdos1206.ShapeRecovery
open Rulings Rotation PairInvariant

private def num (a : Shape) : Slots → Int
  | .uu => (a.q^3+2*a.p^3)^2
  | .vv => (a.p^3+2*a.q^3)^2
  | .uv => 9*a.p^3*a.q^3

private def den (a : Shape) : Slots → Int
  | .uu => (4*a.p^3-a.q^3)^2
  | .vv => (4*a.q^3-a.p^3)^2
  | .uv => (4*a.p^3-a.q^3)*(4*a.q^3-a.p^3)

private def mult (a : Shape) : Slots → Int
  | .uu => 9*a.q^2
  | .vv => 9*a.p^2
  | .uv => 9*a.p*a.q

private theorem inv_eq (a : Shape) (i : Slots) :
    pol (first a i) (second a i) ^ 2 = 4*mult a i*num a i ∧
    det (first a i)*det (second a i) = mult a i*den a i := by
  have pm := values (t:=a.t) a.norm a.hs
  have e := determinants a.norm a.hs
  have f := determinants a.norm (s:= -a.s) (by have := a.hs; grind)
  have g := determinants a.norm a.ht
  cases i <;> simp only [first,second,mult,num,den,pm.1,pm.2.1,pm.2.2] <;> simp only [U,V]
  · constructor <;> grind
  · constructor <;> grind
  · constructor
    · rw [show (18*a.s*a.t*a.p^2*a.q^2)^2 =
        a.s^2*a.t^2*(324*a.p^4*a.q^4) by grind,a.hs,a.ht]
      grind
    · grind

private theorem mult_pos (a : Shape) (i : Slots) : 0 < mult a i := by
  cases i
  · exact Int.mul_pos (by decide) (Int.pow_pos a.pq)
  · exact Int.mul_pos (by decide) (Int.pow_pos a.pp)
  · exact Int.mul_pos (Int.mul_pos (by decide) a.pp) a.pq

private theorem same_value (a b : Shape) (i j : Slots)
    (eq : Same (first a i) (second a i) (first b j) (second b j)) :
    num a i * den b j = num b j * den a i := by
  unfold Same at eq
  rw [(inv_eq a i).1,(inv_eq b j).1,(inv_eq a i).2,(inv_eq b j).2] at eq
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt
    (Int.mul_pos (Int.mul_pos (by decide : (0:Int) < 4) (mult_pos a i)) (mult_pos b j)))
  grind

private theorem not_uv (a b : Shape) (i : Slots) (hi : i ≠ .uv) :
    num a i * den b .uv ≠ num b .uv * den a i := by
  have h := a.lo
  have h' := a.hi
  have := Int.pow_pos (m:=3) a.pq
  intro eq
  cases i with
  | uv => contradiction
  | uu =>
    exact Descent.mixed_nonsquare (u:=a.q^3+2*a.p^3) (v:=4*a.p^3-a.q^3)
      (Int.pow_pos b.pq) b.lo b.hi (by omega) ((Int.mul_comm _ _).trans eq)
  | vv =>
    exact Descent.mixed_nonsquare (u:=a.p^3+2*a.q^3) (v:=4*a.q^3-a.p^3)
      (Int.pow_pos b.pq) b.lo b.hi (by omega) ((Int.mul_comm _ _).trans eq)

private theorem not_vv (a b : Shape) :
    num a .uu * den b .vv ≠ num b .vv * den a .uu := by
  have la := a.lo
  have lb := b.lo
  have hb := b.hi
  have := Int.pow_pos (m:=3) a.pq
  have := Int.pow_pos (m:=3) b.pq
  have sq {x y : Int} (hx : 0 < x) (h : x < y) : x^2 < y^2 := by
    have := Int.mul_lt_mul_of_pos_left h hx
    have := Int.mul_lt_mul_of_pos_right h (show 0 < y by omega)
    grind
  have l : num a .uu < den a .uu := sq (by omega) (by omega)
  have r : den b .vv < num b .vv := sq (by omega) (by omega)
  have m := Int.mul_lt_mul_of_pos_right l
    (show 0 < den b .vv from Int.pow_pos (by omega))
  have n := Int.mul_lt_mul_of_pos_right r
    (show 0 < den a .uu from Int.pow_pos (by omega))
  rw [Int.mul_comm (den a .uu)] at m
  omega

theorem recover_types (a b : Shape) (i j : Slots)
    (eq : Same (first a i) (second a i) (first b j) (second b j)) :
    i = j ∧ a.p*b.q = a.q*b.p := by
  have v := same_value a b i j eq
  have ij : i = j := by
    cases i <;> cases j <;> first
      | rfl
      | exact False.elim (not_vv _ _ v)
      | exact False.elim (not_vv _ _ v.symm)
      | exact False.elim (not_uv _ _ _ (by intro h; cases h) v)
      | exact False.elim (not_uv _ _ _ (by intro h; cases h) v.symm)
  subst j
  exact ⟨rfl,recover a b i eq⟩

/-- The two pairs of slots can be specified independently. -/
theorem recover_three_types (a b : Shape) (i j : Slots)
    {c l m n u v w : Int} {P Q R : Z}
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (points : ∀ t S, (t = l ∧ S = P ∨ t = m ∧ S = Q ∨ t = n ∧ S = R) →
      u * val (first a i) (c,t) = w * val (first b j) S ∧
      v * val (second a i) (c,t) = w * val (second b j) S)
    (bound : small (scale u (first a i)) (scale v (second a i))
      (scale w (first b j)) (scale w (second b j)) l m n P Q R) :
    i = j ∧ a.p*b.q = a.q*b.p :=
  recover_types a b i j (same hu hv hc lm ln mn points bound)

end Erdos1206.ShapeRecovery
