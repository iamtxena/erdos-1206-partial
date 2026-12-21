import Erdos1206.Binary

/-!
Projective spacing on A X² = 3 p Y² + C Z² with (p,C) = 1.
For each of a few divisor labels, p C divides six times the polar
form on two points. The resulting lower bound for the determinant of
(Y,Z) gives a count on the chart J ≤ Z < 2J.
-/

namespace Erdos1206.Spacing

structure Point where
  x : Nat
  y : Nat
  z : Nat

def Eqn (A p C : Nat) (u : Point) := A*u.x^2 = 3*p*u.y^2 + C*u.z^2
def s (p C : Nat) (u : Point) := 3*p*u.y+C*u.z
def Same (A p C : Nat) (u v : Point) :=
  ((p*C : Nat) : Int) ∣ 2*(((3*p+C)*A : Nat)*(u.x : Int)*v.x-(s p C u : Int)*s p C v)

variable {A p C : Nat} {u v : Point}

private theorem congruence (hu : Eqn A p C u) :
    ((p*C : Nat) : Int) ∣ ((3*p+C)*A : Nat)*(u.x : Int)^2-(s p C u : Int)^2 := by
  refine ⟨3*((u.y : Int)-u.z)^2,?_⟩
  have he := congrArg (fun x : Nat => (x : Int)) (show A*u.x^2 = _ from hu)
  simp [s] at he ⊢
  grind

private theorem remove (hc : Nat.gcd p C = 1) {b : Nat}
    (h : p*C ∣ (3*p+C)*(2*b)) : p*C ∣ 6*b := by
  have hp := Nat.dvd_trans (Nat.dvd_mul_right _ _) h
  have hd := Nat.dvd_trans (Nat.dvd_mul_left _ _) h
  rw [Nat.add_mul] at hp hd
  have h1 := Binary.cancel hc ((Nat.dvd_add_iff_right
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))).mpr hp)
  have h2 := (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr hd
  rw [show 3*p*(2*b) = p*(6*b) by grind] at h2
  obtain ⟨n,hn⟩ := Binary.cancel (by rw [Nat.gcd_comm]; exact hc) h2
  have h3 : p ∣ C*n := by
    rw [← hn,show 6*b = 3*(2*b) by grind]
    exact Nat.dvd_trans h1 (Nat.dvd_mul_left _ _)
  obtain ⟨t,ht⟩ := Binary.cancel hc h3
  exact ⟨t,by rw [hn,ht]; grind⟩

private theorem polar (hc : Nat.gcd p C = 1) (hs : Same A p C u v)
    {b : Nat} (hb : A*u.x*v.x = 3*p*u.y*v.y+C*u.z*v.z+b) : p*C ∣ 6*b := by
  apply remove hc
  rw [← Int.natCast_dvd_natCast]
  have h := congrArg (fun x : Nat => (x : Int)) hb
  obtain ⟨d,hd⟩ := hs
  refine ⟨d-6*((u.y : Int)-u.z)*((v.y : Int)-v.z),?_⟩
  simp [s] at h hd ⊢
  grind

private theorem sqle {x y : Nat} (h : x^2 ≤ y^2) : x ≤ y :=
  Nat.le_of_not_gt fun he => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left he (by decide))

/-- Distinct rays in a single group have large determinant. -/
theorem apart (hp : 0 < p) (hC : 0 < C) (hc : Nat.gcd p C = 1)
    (hu : Eqn A p C u) (hv : Eqn A p C v) (hs : Same A p C u v)
    {d : Nat} (hd : u.y*v.z = v.y*u.z+d) (hpos : 0 < d) :
    C*u.z*v.z ≤ 18*d^2 := by
  let a := A*u.x*v.x
  let b := 3*p*u.y*v.y+C*u.z*v.z
  have he : a^2 = b^2 + 3*(p*C)*d^2 := by
    have h1 : a^2 = (3*p*u.y^2+C*u.z^2)*(3*p*v.y^2+C*v.z^2) := by
      unfold a
      rw [show (A*u.x*v.x)^2 = A*u.x^2*(A*v.x^2) by grind,hu,hv]
    have h2 := congrArg (· ^ 2) hd
    rw [h1]
    unfold b
    grind
  have hm := Nat.mul_pos hp hC
  have ht := Nat.mul_pos (Nat.mul_pos (show 0 < 3 by decide) hm) (Nat.pow_pos (n := 2) hpos)
  have hba := sqle (show b^2 ≤ a^2 by omega)
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le hba
  have he0 : 0 < e := by
    by_cases hz : e = 0
    · rw [hz,Nat.add_zero] at he'
      rw [he'] at he
      omega
    omega
  have hdv := polar hc hs (show A*u.x*v.x = 3*p*u.y*v.y+C*u.z*v.z+e from he')
  have h1 := Nat.le_of_dvd (show 0 < 6*e by omega) hdv
  have hb : C*u.z*v.z ≤ a+b := by unfold b; omega
  have h2 := Nat.mul_le_mul h1 hb
  have h3 : e*(a+b) = 3*(p*C)*d^2 := by rw [he'] at he ⊢; grind
  apply Nat.le_of_mul_le_mul_left _ hm
  exact Nat.le_trans h2 (by rw [Nat.mul_assoc 6,h3]; grind)

def bin (J U : Nat) (u : Point) := 32*J*u.y/(u.z*U)

private theorem ordered {U J : Nat} (hU : 0 < U) (hUC : U^2 ≤ C)
    (hp : 0 < p) (hc : Nat.gcd p C = 1)
    (hu : Eqn A p C u) (hv : Eqn A p C v) (hs : Same A p C u v)
    (hz : J ≤ u.z) (hz' : u.z < 2*J) (hw : J ≤ v.z) (hw' : v.z < 2*J)
    (he : bin J U u = bin J U v) : u.y*v.z ≤ v.y*u.z := by
  apply Nat.le_of_not_gt
  intro hlt
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
  have hC := Nat.lt_of_lt_of_le (Nat.pow_pos hU) hUC
  have hl := apart hp hC hc hu hv hs hd (by omega)
  have hu' := Nat.lt_mul_div_succ (32*J*u.y) (Nat.mul_pos (show 0 < u.z by omega) hU)
  unfold bin at he
  rw [he] at hu'
  have h1 := Nat.mul_lt_mul_of_pos_right hu' (show 0 < v.z by omega)
  have h2 := Nat.mul_le_mul_left u.z (Nat.mul_div_le (32*J*v.y) (v.z*U))
  have h3 : 32*J*d < u.z*v.z*U := by
    have := congrArg (32*J * ·) hd
    grind
  have h4 := Nat.mul_le_mul_right U (Nat.mul_le_mul (Nat.le_of_lt hz') (Nat.le_of_lt hw'))
  have h5 : 8*d < J*U := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*J)
    grind
  have h6 := Nat.pow_lt_pow_left h5 (by decide : 2 ≠ 0)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two J] at h6
  have h7 := Nat.mul_le_mul (Nat.mul_le_mul hz hw) hUC
  rw [Nat.mul_right_comm C,Nat.mul_comm C,Nat.mul_assoc] at hl
  grind

/-- Count a set with at most one element per projective ray in the chart. -/
theorem rays {α : Type} {P : α → Prop} {B T J U W : Nat}
    (ht : FewDivisors B T) (hb : (p*C)^3 ≤ B)
    (hJ : 0 < J) (hU : 0 < U) (hUC : U^2 ≤ C)
    (hp : 0 < p) (hc : Nat.gcd p C = 1) (f : α → Point)
    (he : ∀ i, P i → Eqn A p C (f i) ∧ J ≤ (f i).z ∧ (f i).z < 2*J ∧ (f i).y ≤ W)
    (hi : ∀ i, P i → ∀ j, P j → (f i).y*(f j).z = (f j).y*(f i).z → i = j) :
    Count P (T*(T*(32*W/U+1))) := by
  have hC := Nat.lt_of_lt_of_le (Nat.pow_pos hU) hUC
  apply Binary.cover ht (Nat.mul_pos hp hC) hb (fun i => (f i).x) (fun i => s p C (f i))
    (fun i h => congruence (he i h).1)
  intro Q hQ same
  apply (Count.interval (32*W/U+1)).pull (fun i => bin J U (f i)+1)
  · intro i h
    obtain ⟨_,hz,_,hy⟩ := he i (hQ i h)
    refine ⟨by omega,Nat.succ_le_succ ?_⟩
    have h1 := Nat.mul_div_le (32*J*(f i).y) ((f i).z*U)
    have h2 := Nat.mul_le_mul_right U hz
    have h3 := Nat.mul_le_mul_right (bin J U (f i)) h2
    have h4 := Nat.mul_le_mul_left (32*J) hy
    apply (Nat.le_div_iff_mul_le hU).mpr
    apply Nat.le_of_mul_le_mul_left _ hJ
    unfold bin at *
    grind
  · intro i h j h' hh
    obtain ⟨hu,hz,hz',_⟩ := he i (hQ i h)
    obtain ⟨hv,hw,hw',_⟩ := he j (hQ j h')
    exact hi _ (hQ i h) _ (hQ j h') (Nat.le_antisymm
      (ordered hU hUC hp hc hu hv (same i h j h') hz hz' hw hw' (Nat.succ.inj hh))
      (ordered hU hUC hp hc hv hu (same j h' i h) hw hw' hz hz' (Nat.succ.inj hh.symm)))

end Erdos1206.Spacing
