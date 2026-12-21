import Erdos1206.ThreePoint

/-!
A finite version of the short-interval argument. Expand the two
quadratics exactly at the first solution and apply Cramer's rule to the
second differences. The hypotheses bound only the two resulting
numerators. No inverse at unobserved values of the parameter is needed.
All affine interpolation denominators are cleared in the proof.
-/
namespace Erdos1206.ShapeRecovery
open Rulings Rotation PairInvariant ThreePoint

def dx (G : Bin) (P : Z) := 2*(G.a*P.1+G.b*P.2)
def dy (G : Bin) (P : Z) := 2*(G.b*P.1+G.c*P.2)
def diff (P Q : Z) : Z := (Q.1-P.1,Q.2-P.2)

theorem exact_expansion (G : Bin) (P Q : Z) :
    val G Q - val G P = dx G P * (Q.1-P.1) + dy G P * (Q.2-P.2) + val G (diff P Q) := by
  simp only [val,dx,dy,diff]; grind

def residual (F G : Bin) (l m : Int) (P Q : Z) :=
  F.c * (m-l)^2 - val G (diff P Q)

def error (F G : Bin) (l m n : Int) (P Q R : Z) :=
  (m-l) * residual F G l n P R - (n-l) * residual F G l m P Q

theorem difference {F G : Bin} {c l m n : Int} {P Q R : Z}
    (h : val F (c,l) = val G P) (i : val F (c,m) = val G Q) (j : val F (c,n) = val G R) :
    dx G P * det3 l m n P.1 Q.1 R.1 + dy G P * det3 l m n P.2 Q.2 R.2 =
      error F G l m n P Q R := by
  have step (x : Int) (X : Z) (eq : val F (c,x) = val G X) :
      dx G P * (X.1-P.1) + dy G P * (X.2-P.2) =
        dy F (c,l) * (x-l) + residual F G l x P X := by
    have a := exact_expansion G P X
    rw [← h,← eq,exact_expansion] at a
    have b : val F (diff (c,l) (c,x)) = F.c * (x-l)^2 := by simp [diff,val]
    rw [b] at a
    unfold residual
    simp only [Int.sub_self,Int.mul_zero,Int.zero_add] at a
    omega
  have a := step m Q i
  have b := step n R j
  unfold det3 error
  calc
    _ = (m-l)*(dx G P * (R.1-P.1) + dy G P * (R.2-P.2)) -
        (n-l)*(dx G P * (Q.1-P.1) + dy G P * (Q.2-P.2)) := by grind
    _ = _ := by rw [a,b]; grind

def budget (a b c d r s : Int) :=
  (d*r-b*s).natAbs < (a*d-b*c).natAbs ∧ (a*s-c*r).natAbs < (a*d-b*c).natAbs

theorem cramer {a b c d x y r s : Int}
    (f : a*x+b*y = r) (g : c*x+d*y = s) (h : budget a b c d r s) : x = 0 ∧ y = 0 := by
  have small (t u : Int) (eq : (a*d-b*c)*t = u) (lt : u.natAbs < (a*d-b*c).natAbs) : t = 0 := by
    rw [← eq,Int.natAbs_mul] at lt
    by_cases hz : t = 0
    · exact hz
    have := Nat.mul_le_mul_left (a*d-b*c).natAbs (by omega : 1 ≤ t.natAbs)
    omega
  subst r s
  exact ⟨small x _ (by grind) h.1,small y _ (by grind) h.2⟩

def small (F H G K : Bin) (l m n : Int) (P Q R : Z) :=
  budget (dx G P) (dy G P) (dx K P) (dy K P)
    (error F G l m n P Q R) (error H K l m n P Q R)

theorem interpolate {l m n p q r : Int} (c : Int) (h : det3 l m n p q r = 0)
    (t s : Int) (ht : t = l ∧ s = p ∨ t = m ∧ s = q ∨ t = n ∧ s = r) :
    (m*p-l*q)*c + (c*(q-p))*t = (c*(m-l))*s := by
  unfold det3 at h
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · grind
  · grind
  · have := congrArg (c * ·) h
    grind

theorem same {F H G K : Bin} {c l m n u v w : Int} {P Q R : Z}
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (points : ∀ t S, (t = l ∧ S = P ∨ t = m ∧ S = Q ∨ t = n ∧ S = R) →
      u * val F (c,t) = w * val G S ∧ v * val H (c,t) = w * val K S)
    (bound : small (scale u F) (scale v H) (scale w G) (scale w K) l m n P Q R) :
    Same F H G K := by
  have e := points l P (by simp)
  have f := points m Q (by simp)
  have g := points n R (by simp)
  obtain ⟨x,y⟩ := cramer (x:=det3 l m n P.1 Q.1 R.1) (y:=det3 l m n P.2 Q.2 R.2)
    (difference (F:=scale u F) (G:=scale w G) (c:=c)
      (by rw [val_scale,val_scale,e.1]) (by rw [val_scale,val_scale,f.1])
      (by rw [val_scale,val_scale,g.1]))
    (difference (F:=scale v H) (G:=scale w K) (c:=c)
      (by rw [val_scale,val_scale,e.2]) (by rw [val_scale,val_scale,f.2])
      (by rw [val_scale,val_scale,g.2])) bound
  let X : Z := (m*P.1-l*Q.1,m*P.2-l*Q.2)
  let Y : Z := (c*(Q.1-P.1),c*(Q.2-P.2))
  let D := c*(m-l)
  have dn : D ≠ 0 := Int.mul_ne_zero hc (by omega)
  have nz : D^2 ≠ 0 := by rw [Int.pow_succ,Int.pow_one]; exact Int.mul_ne_zero dn dn
  have pullAt (t : Int) (ht : t = l ∨ t = m ∨ t = n) :
      D^2*u * val F (c,t) = w * val G (X.1*c+Y.1*t,X.2*c+Y.2*t) ∧
      D^2*v * val H (c,t) = w * val K (X.1*c+Y.1*t,X.2*c+Y.2*t) := by
    obtain ⟨S,hs⟩ : ∃ S : Z, t = l ∧ S = P ∨ t = m ∧ S = Q ∨ t = n ∧ S = R := by
      rcases ht with rfl|rfl|rfl
      · exact ⟨P,by simp⟩
      · exact ⟨Q,by simp⟩
      · exact ⟨R,by simp⟩
    have eq (B : Bin) : val B (X.1*c+Y.1*t,X.2*c+Y.2*t) = D^2 * val B S := by
      have ex : X.1*c+Y.1*t = D*S.1 := interpolate c x _ _ (by grind)
      have ey : X.2*c+Y.2*t = D*S.2 := interpolate c y _ _ (by grind)
      rw [ex,ey]
      simp only [val]; grind
    rw [eq,eq] -- simplify products after clearing D
    have := points t S hs
    grind
  exact same_of_three (x:=X) (y:=Y) (w:=w) (Int.mul_ne_zero nz hu) (Int.mul_ne_zero nz hv)
    hc lm ln mn (fun t ht => (pullAt t ht).1) (fun t ht => (pullAt t ht).2)

inductive Slots where
  | uu | vv | uv

structure Shape where
  p : Int
  q : Int
  z : Z
  s : Int
  t : Int
  norm : size z = p*q
  hs : s^2 = 1
  ht : t^2 = 1
  pp : 0 < p
  pq : 0 < q
  lo : q^3 < p^3
  hi : p^3 < 4*q^3

def first (a : Shape) : Slots → Bin
  | .uu | .uv => U a.p a.q a.s a.z
  | .vv => V a.p a.q a.s a.z

def second (a : Shape) : Slots → Bin
  | .uu => U a.p a.q (-a.s) a.z
  | .vv => V a.p a.q (-a.s) a.z
  | .uv => V a.p a.q a.t a.z

theorem recover (a b : Shape) (i : Slots)
    (h : Same (first a i) (second a i) (first b i) (second b i)) : a.p*b.q = a.q*b.p := by
  cases i with
  | uu =>
    have u := a.lo
    have v := b.lo
    have := Int.pow_pos (m:=3) a.pp
    have := Int.pow_pos (m:=3) b.pp
    exact recover_u a.norm b.norm a.hs b.hs a.pp a.pq b.pp b.pq (by omega) (by omega) h
  | vv => exact recover_v a.norm b.norm a.hs b.hs a.pp a.pq b.pp b.pq a.hi b.hi h
  | uv => exact recover_cross a.norm b.norm a.hs b.hs a.ht b.ht a.pp a.pq b.pp b.pq a.lo b.lo h

/-- Two arbitrary rational scalings, expressed over the common denominator
w. Three solutions satisfying the residual bound force the same shape ratio. -/
theorem recover_three (a b : Shape) (i : Slots)
    {c l m n u v w : Int} {P Q R : Z}
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (points : ∀ t S, (t = l ∧ S = P ∨ t = m ∧ S = Q ∨ t = n ∧ S = R) →
      u * val (first a i) (c,t) = w * val (first b i) S ∧
      v * val (second a i) (c,t) = w * val (second b i) S)
    (bound : small (scale u (first a i)) (scale v (second a i))
      (scale w (first b i)) (scale w (second b i)) l m n P Q R) :
    a.p*b.q = a.q*b.p :=
  recover a b i (same hu hv hc lm ln mn points bound)

/-! Two polynomial steps of the rational square test for the mixed
invariant. The height bound and finite enumeration are separate. -/
namespace SquareTest

/-- Write w = p/q. If 9w/((4w-1)(4-w)) = (u/v)^2, the positive
number X = 4(4q-p)/(4p-q) has X(X+1)(X+16) square. -/
theorem mixed {p q u v : Int} (eq : (4*p-q)*(4*q-p)*u^2 = 9*p*q*v^2) :
    let a := 4*(4*q-p)
    let b := 4*p-q
    (a*(a+b)*(a+16*b)*b)*u^2 = (180*p*q*v)^2 := by
  dsimp only
  have := congrArg (fun z => 3600*p*q*z) eq
  grind

/-- Translate the common square class 5 to the trivial class. -/
theorem translate {a b c d : Int} (hc : 5*c^2 = a^2+b^2) (hd : 5*d^2 = a^2+16*b^2) :
    (10*(c*d-a*b))^2 + (a^2-4*b^2)^2 = (5*(a*d-4*b*c))^2 ∧
    (10*(c*d-a*b))^2 + 16*(a^2-4*b^2)^2 = (10*(a*c-b*d))^2 := by
  constructor <;> grind

/-- Halving identities with all denominators cleared. -/
theorem identities {r s t b : Int} (hs : s^2 = r^2+b^2) (ht : t^2 = r^2+16*b^2) :
    let k := (s+r)*(t+r)
    k + b^2 = (s+r)*(s+t) ∧ k + 16*b^2 = (t+r)*(s+t) ∧
    k^2 - 16*b^4 = 2*r*k*(s+t) := by
  dsimp only
  constructor
  · grind
  constructor
  · grind
  · have eq : (s+r)*(s-r)*((t+r)*(t-r)) = 16*b^4 := by
      rw [show (s+r)*(s-r) = b^2 by grind, show (t+r)*(t-r) = 16*b^2 by grind]
      grind
    grind

end SquareTest
end Erdos1206.ShapeRecovery
