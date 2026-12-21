import Erdos1206.ProgressionDual

/-!
Sharpness of the exponent 7/3 for the minimum of the three shifted scores.
A one-parameter family of primitive rows with all three full steps equal to
one. The lower bound is uniform over all nonnegative integer shifts.
-/
namespace Erdos1206.SharpScores
open Collisions ProgressionScores ProgressionShift

def row (t : Nat) : Quad :=
  ⟨216*t^3+12*t^2, 4320*t^3+780*t^2+48*t+1,
   1584*t^3+192*t^2+6*t, 4248*t^3+780*t^2+48*t+1⟩

def n (t : Nat) := 648*t^3+90*t^2+3*t

def J₁ (t : Nat) := 1093824*t^6+430704*t^5+67176*t^4+5184*t^3+198*t^2+3*t
def J₂ (t : Nat) := 34198848*t^6+12759120*t^5+1983528*t^4+164592*t^3+7692*t^2+192*t+2
def J₃ (t : Nat) := 4852224*t^6+1342656*t^5+150984*t^4+8640*t^3+252*t^2+3*t

variable {t s x y l r m J i j δ b : Nat}

theorem good (ht : 0 < t) : Good (row t).b (row t) := by
  have := Nat.pow_pos (n := 3) ht
  simp only [Good,row]
  refine ⟨by omega,by omega,by omega,by omega,Nat.le_refl _,?_⟩
  grind

/-- Bézout identity with constant one, independent of t. -/
theorem primitive (t : Nat) : Rotation.gcd (row t) = 1 := by
  let q := row t
  let g := Rotation.gcd q
  have h1 : g ∣ Nat.gcd q.a q.b := Nat.gcd_dvd_left _ _
  have h2 : g ∣ Nat.gcd q.c q.d := Nat.gcd_dvd_right _ _
  have ha := Nat.dvd_trans h1 (Nat.gcd_dvd_left _ _)
  have hb := Nat.dvd_trans h1 (Nat.gcd_dvd_right _ _)
  have hc := Nat.dvd_trans h2 (Nat.gcd_dvd_left _ _)
  have hd := Nat.dvd_trans h2 (Nat.gcd_dvd_right _ _)
  have eq : 63*q.a + 73*q.d = 72*q.b + 8*q.c + 1 := by simp only [q,row]; grind
  have h := Nat.dvd_add (Nat.dvd_trans ha (Nat.dvd_mul_left _ 63))
    (Nat.dvd_trans hd (Nat.dvd_mul_left _ 73))
  rw [eq] at h
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_add
    (Nat.dvd_trans hb (Nat.dvd_mul_left _ 72)) (Nat.dvd_trans hc (Nat.dvd_mul_left _ 8)))).mpr h)

private theorem bezout {a b c d : Nat} (e : a*l + b*r = c*x + d*r + 1) :
    Nat.gcd x (Nat.gcd l r) = 1 := by
  let g := Nat.gcd x (Nat.gcd l r)
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dl : g ∣ l := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have dr : g ∣ r := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have h := Nat.dvd_add (Nat.dvd_trans dl (Nat.dvd_mul_left _ a))
    (Nat.dvd_trans dr (Nat.dvd_mul_left _ b))
  rw [e] at h
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_add
    (Nat.dvd_trans dx (Nat.dvd_mul_left _ c)) (Nat.dvd_trans dr (Nat.dvd_mul_left _ d)))).mpr h)

private theorem two (full : Nat.gcd x (Nat.gcd l r) = 1)
    (hy : r = l+y) (hk : l+r = x+2*m) :
    Nat.gcd x (Nat.gcd y (2*1*m)) ∣ 2 := by
  let g := Nat.gcd x (Nat.gcd y (2*1*m))
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dy : g ∣ y := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have dk : g ∣ 2*m := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have dl : g ∣ 2*l := (Nat.dvd_add_iff_left dy).mpr (by
    rw [show 2*l+y = x+2*m by omega]; exact Nat.dvd_add dx dk)
  have dr : g ∣ 2*r := by
    rw [hy,Nat.mul_add]; exact Nat.dvd_add dl (Nat.dvd_trans dy (Nat.dvd_mul_left _ _))
  have h := Nat.dvd_gcd (Nat.dvd_trans dx (Nat.dvd_mul_left _ 2)) (Nat.dvd_gcd dl dr)
  rwa [Nat.gcd_mul_left,Nat.gcd_mul_left,full,Nat.mul_one] at h

/-- A chart is specified by its lower sum s and three differences
x = B−A, l = C−A, r = D−A. The variable y equals D−C. -/
structure Large (b s x y l r m J : Nat) : Prop where
  full : Nat.gcd x (Nat.gcd l r) = 1
  inner : r = l+y
  gap : l+r = x+2*m
  pos : 0 < m
  label : 0 < J
  balance : 3*s*J = m*(4*m^2+3*y^2)
  rem : x^2 = y^2+2*m*(s+2*m)+2*J
  high : ∀ j δ, Dist j 1 m J δ → b^7 ≤ 100000000000 * (Nat.lcm m δ)^3

private theorem away
    (lo : (5*i+1)*m^2 ≤ 5*J) (hi : 5*J ≤ (5*i+4)*m^2)
    (hd : Dist j 1 m J δ) : m^2 ≤ 5*δ := by
  rw [Nat.add_mul,Nat.one_mul] at lo
  rw [Nat.add_mul] at hi
  simp only [Dist,Nat.one_mul] at hd
  by_cases he : j ≤ i
  · have := Nat.mul_le_mul_right (m^2) he
    rw [Nat.mul_assoc 5] at lo
    omega
  · have := Nat.mul_le_mul_right (m^2) (show i+1 ≤ j by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    rw [Nat.mul_assoc 5] at hi
    omega

private theorem scale (hb : b ≤ 4400*t^3) (hm : 648*t^3 ≤ m)
    (hu : 6*t ≤ 4*mult m J) (hp : 0 < m)
    (hd : Dist j 1 m J δ) (hw : m^2 ≤ 5*δ) :
    b^7 ≤ 100000000000 * (Nat.lcm m δ)^3 := by
  have h := Nat.mul_le_mul hu (Nat.le_trans (Nat.pow_le_pow_left hm 2) hw)
  have v : 125000*t^7 ≤ mult m J*δ := by grind
  have h' := Nat.pow_le_pow_left v 3
  have h'' := Nat.pow_le_pow_left hb 7
  rw [lcm_eq hp hd]
  grind

private theorem large (ht : 0 < t) (hb : b ≤ 4400*t^3)
    (hm : 648*t^3 ≤ m) (hj : 0 < J)
    (full : Nat.gcd x (Nat.gcd l r) = 1) (hy : r = l+y) (hk : l+r = x+2*m)
    (f : 3*s*J = m*(4*m^2+3*y^2)) (e : x^2 = y^2+2*m*(s+2*m)+2*J)
    (hG : ∃ G, 6*t ≤ G ∧ G ∣ s ∧ G ∣ 2*m)
    (lo : (5*i+1)*m^2 ≤ 5*J) (hi : 5*J ≤ (5*i+4)*m^2) :
    Large b s x y l r m J := by
  have mp : 0 < m := by have := Nat.pow_pos (n := 3) ht; omega
  refine ⟨full,hy,hk,mp,hj,f,e,fun j δ hd => ?_⟩
  have d : Nat.gcd s (2*m) ∣ 4*mult m J := by
    have hh := gcd_dvd (m := 1) (x := x) (y := y) mp
      (by simpa using f : 3*s*J = m*(4*m^2*1^2+3*y^2))
      (by simpa using e) (by simp) (two full hy hk)
    simpa using hh
  obtain ⟨G,hs,h1,h2⟩ := hG
  have u : 0 < mult m J := Nat.pos_of_mul_pos_left (show 0 < Nat.gcd m J * mult m J by
    unfold mult; rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)])
  exact scale hb hm (Nat.le_trans hs (Nat.le_of_dvd (Nat.mul_pos (by decide) u)
    (Nat.dvd_trans (Nat.dvd_gcd h1 h2) d))) mp hd (away lo hi hd)


private theorem height (ht : 24 ≤ t) : (row t).b ≤ 4400*t^3 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
  simp only [row]
  grind

/-- All charts at once. The second and third arrangements use differences
from −d and −c respectively, so their three offsets stay nonnegative. -/
theorem sharp (ht : 24 ≤ t) :
    let q := row t
    Good q.b q ∧ Rotation.gcd q = 1 ∧ q.c+q.d = q.a+q.b + 2*n t ∧
    Large q.b (q.a+q.b) (q.b-q.a) (q.d-q.c) (q.c-q.a) (q.d-q.a) (n t) (J₁ t) ∧
    Large q.b (q.b-q.d) (q.b+q.d) (q.c+q.a) (q.d-q.a) (q.c+q.d) (n t) (J₂ t) ∧
    Large q.b (q.b-q.c) (q.b+q.c) (q.d+q.a) (q.c-q.a) (q.d+q.c) (n t) (J₃ t) := by
  have hp : 0 < t := by omega
  have hm : 648*t^3 ≤ n t := by unfold n; omega
  refine ⟨good hp,primitive t,by simp only [row,n]; grind,?_,?_,?_⟩
  · have x : (row t).b-(row t).a = 4104*t^3+768*t^2+48*t+1 := by simp only [row]; omega
    have y : (row t).d-(row t).c = 2664*t^3+588*t^2+42*t+1 := by simp only [row]; omega
    have l : (row t).c-(row t).a = 1368*t^3+180*t^2+6*t := by simp only [row]; omega
    have r : (row t).d-(row t).a = 4032*t^3+768*t^2+48*t+1 := by simp only [row]; omega
    rw [x,y,l,r]
    apply large (i := 2) hp (height ht) hm (by unfold J₁; omega)
    · apply bezout (a := 256*t) (b := 185+2128*t) (c := 184+2176*t) (d := 0)
      grind
    · omega
    · unfold n; omega
    · simp only [row,n,J₁]; grind
    · simp only [row,n,J₁]; grind
    · exact ⟨18*t+1,by omega,⟨252*t^2+30*t+1,by simp only [row]; grind⟩,
        ⟨6*t*(12*t+1),by unfold n; grind⟩⟩
    · unfold J₁ n; grind
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
      unfold J₁ n; grind
  · have s : (row t).b-(row t).d = 72*t^3 := by simp only [row]; omega
    have l : (row t).d-(row t).a = 4032*t^3+768*t^2+48*t+1 := by simp only [row]; omega
    rw [s,l]
    apply large (i := 81) hp (height ht) hm (by unfold J₂; omega)
    · apply bezout (a := 513+7344*t) (b := 0) (c := 216+3456*t) (d := 80)
      simp only [row]; grind
    · simp only [row]; omega
    · simp only [row,n]; omega
    · simp only [row,n,J₂]; grind
    · simp only [row,n,J₂]; grind
    · exact ⟨6*t,by omega,⟨12*t^2,by grind⟩,
        ⟨(18*t+1)*(12*t+1),by unfold n; grind⟩⟩
    · unfold J₂ n; grind
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
      unfold J₂ n; grind
  · have s : (row t).b-(row t).c = 2736*t^3+588*t^2+42*t+1 := by simp only [row]; omega
    have l : (row t).c-(row t).a = 1368*t^3+180*t^2+6*t := by simp only [row]; omega
    rw [s,l]
    apply large (i := 11) hp (height ht) hm (by unfold J₃; omega)
    · apply bezout (a := 48+1476*t) (b := 67) (c := 66+342*t) (d := 0)
      simp only [row]; grind
    · simp only [row]; omega
    · simp only [row,n]; omega
    · simp only [row,n,J₃]; grind
    · simp only [row,n,J₃]; grind
    · exact ⟨12*t+1,by omega,⟨228*t^2+30*t+1,by grind⟩,
        ⟨6*t*(18*t+1),by unfold n; grind⟩⟩
    · unfold J₃ n; grind
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
      unfold J₃ n; grind

end Erdos1206.SharpScores
