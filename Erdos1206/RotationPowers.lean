import Erdos1206.ResidueLift

/-!
For polynomial tests of the endpoints, a character can be identically
constant at degree j only by the cubic equation. Specialize the second
and third rotation inputs to 1. Evaluate on y = 0, then compute the
first variation by reducing a divided difference modulo y.
-/
namespace Erdos1206.RotationPowers
open ResidueRotation ResidueInverse

private def geom (a b : Int) : Nat → Int
  | 0 => 0
  | k+1 => a^k + b*geom a b k

private theorem gap (a b : Int) (k : Nat) :
    a^k - b^k = (a-b)*geom a b k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom,Int.pow_succ,Int.pow_succ]
    grind

private theorem limit {a b u m : Int} (ha : Cg m a u) (hb : Cg m b u) (k : Nat) :
    Cg m (geom a b (k+1)) (((k : Int)+1)*u^k) := by
  induction k with
  | zero => simp [geom,Cg]
  | succ k ih =>
    have h : Cg m (a^(k+1)) (u^(k+1)) := by
      unfold Cg
      rw [gap]
      exact Int.dvd_mul_of_dvd_left ha
    rw [geom, Int.natCast_succ]
    exact (h.add (hb.mul ih)).congr rfl (by rw [Int.pow_succ]; grind)

private theorem all_zero {z : Int} (h : ∀ m : Int, 0 < m → m ∣ z) : z = 0 := by
  rcases Int.lt_trichotomy z 0 with hz|hz|hz
  · have := Int.le_of_dvd (show 0 < -z by omega) (Int.dvd_neg.mpr (h (1-z) (by omega)))
    omega
  · exact hz
  · have := Int.le_of_dvd hz (h (z+1) (by omega))
    omega

private theorem variation {a b : Int} {k : Nat}
    (h : ∀ x y, a*(A x y^(k+1)-C x y^(k+1)) + b*(B x y^(k+1)-D x y^(k+1)) = 0)
    (x : Int) (hx : x^3-1 ≠ 0) : a*x^2 = b*x^k := by
  let u := x^3-1
  have H : ((k : Int)+1)*u^k * (a*x^2-b*x^k) = 0 := by
    refine all_zero fun y hy => ?_
    have eA : Cg y (A x y) u := ⟨3*(x*y-n x y),by simp only [A,u,n]; grind⟩
    have eC : Cg y (C x y) u := ⟨3*(x*y+n x y),by simp only [C,u,n]; grind⟩
    have eB : Cg y (B x y) (x*u) := ⟨3*(y*(n x y+x^2)+1),by simp only [B,u,n]; grind⟩
    have eD : Cg y (D x y) (x*u) := ⟨3*(y*(n x y+x^2)-1),by simp only [D,u,n]; grind⟩
    have ez : Cg y (n x y) (x^2) := ⟨3*y,by unfold n; grind⟩
    have hh := h x y
    rw [gap,gap,show A x y-C x y = -6*y*n x y by simp only [A,C]; grind,
      show B x y-D x y = 6*y by simp only [B,D]; grind] at hh
    have hz : a*(n x y*geom (A x y) (C x y) (k+1)) -
        b*geom (B x y) (D x y) (k+1) = 0 := by
      apply Int.eq_of_mul_eq_mul_left (show 6*y ≠ 0 by omega)
      grind
    have ht := ((ez.mul (limit eA eC k)).const a).sub ((limit eB eD k).const b)
    rw [hz,Int.mul_pow] at ht
    exact (ht.symm.congr (by grind) rfl).left (Int.dvd_zero _)
  have hk : (k : Int)+1 ≠ 0 := by omega
  have hu : u^k ≠ 0 := Int.pow_ne_zero hx
  have := (Int.mul_eq_zero.mp H).resolve_left (Int.mul_ne_zero hk hu)
  omega

/-- All integral linear relations among like positive powers of the
four entries of the normalized chart, with exponent written as k+1. -/
theorem classify (a b c d : Int) (k : Nat) :
    (∀ x y, a*A x y^(k+1)+b*B x y^(k+1)+c*C x y^(k+1)+d*D x y^(k+1) = 0) ↔
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (k = 2 ∧ a = b ∧ c = -a ∧ d = -a) := by
  constructor
  · intro h
    have h0 := h 0 0
    rw [show A 0 0 = -1 from rfl,show B 0 0 = 0 from rfl,show C 0 0 = -1 from rfl,
        show D 0 0 = 0 from rfl,Int.pow_succ (0:Int)] at h0
    have h1 := Int.pow_ne_zero (m := k+1) (by decide : (-1:Int) ≠ 0)
    have ca : c = -a := by
      have eq : (-1:Int)^(k+1)*(c+a) = 0 := by grind
      have := (Int.mul_eq_zero.mp eq).resolve_left h1
      omega
    subst c
    have h2 := h 2 0
    rw [show A 2 0 = 7 from rfl,show B 2 0 = 14 from rfl,show C 2 0 = 7 from rfl,
        show D 2 0 = 14 from rfl] at h2
    have db : d = -b := by
      have eq : (14:Int)^(k+1)*(d+b) = 0 := by grind
      have := (Int.mul_eq_zero.mp eq).resolve_left (Int.pow_ne_zero (by decide))
      omega
    subst d
    have rel (x y : Int) : a*(A x y^(k+1)-C x y^(k+1)) +
        b*(B x y^(k+1)-D x y^(k+1)) = 0 := by have := h x y; grind
    have htwo := variation rel 2 (by decide)
    have hfour := variation rel 4 (by decide)
    rw [show (4:Int) = 2*2 from rfl,Int.mul_pow,Int.mul_pow] at hfour
    by_cases hb : b = 0
    · have ha : a = 0 := by grind
      exact Or.inl ⟨ha,hb,by omega,by omega⟩
    have hk : (2:Int)^k = 2^2 := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hb
        (Int.pow_ne_zero (m := k) (by decide : (2:Int) ≠ 0)))
      grind
    have he : k = 2 := by
      rcases Nat.lt_trichotomy k 2 with ht|ht|ht
      · exact absurd hk (Int.ne_of_lt (Int.pow_lt_pow_of_lt (by decide) ht))
      · exact ht
      · exact absurd hk (Int.ne_of_gt (Int.pow_lt_pow_of_lt (by decide) ht))
    rw [hk] at htwo
    have : a = b := by omega
    exact Or.inr ⟨he,this,rfl,by omega⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩) x y
    · simp
    · have h := cubic x y 1
      simp only [Int.one_mul] at h
      grind

end Erdos1206.RotationPowers
