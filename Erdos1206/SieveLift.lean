import Erdos1206.ExactMinimum

/-! Retain all three coordinates of a conic point through the inverse
rotation. This lets a sieve on the reduced binary form test the actual
endpoints. A height bound by itself would not give that conclusion. -/
namespace Erdos1206.Eisenstein

variable {p q m : Nat} {a b L M : E}

private theorem spin_pair (ha : norm a = p) (hb : norm b = q)
    (ht : T p q a b L = smul m M) :
    let s := spin a b L
    height p q a b L = m * real2 (outer a L M) ∧
    (p:Int)*real2 s-(q:Int)^2*(2*norm L) = -(m:Int) * real2 (inner b L M) ∧
    (p:Int)*s.2 = -(m:Int) * (inner b L M).2 := by
  have hh := (raw_id ha hb L).2
  rw [ht,show mul (mul b L) (bar (smul m M)) = smul m (inner b L M) by
    simp only [inner,mul,bar,smul,Prod.mk.injEq]; constructor <;> grind] at hh
  refine ⟨height_id ha hb ht,?_⟩
  simp only [smul,add,Prod.mk.injEq,real2] at hh ⊢
  grind

/-- On a proper chart, all three conic entries are recovered up to the
same scalar. The primitive spin vector and the modulus are part of the
conclusion. A prime above 3 dividing k must divide the whole triple. -/
theorem chart_spin {x y z : Int} (cop : p.Coprime q) (lt : q < p) (hx : 0 < x)
    (h : 3*q*x^2 = 3*p*y^2+((p:Int)^3-(q:Int)^3)*z^2)
    (h1 : 2 ∣ x-q*z) (h2 : 2 ∣ y-p*z) :
    ∃ (a b L M : E) (m k : Nat), norm a = p ∧ norm b = q ∧ content L = 1 ∧
      0 < m ∧ (m:Int) ∣ (p:Int)^3-(q:Int)^3 ∧ T p q a b L = smul m M ∧
      0 < k ∧ (k:Int) ∣ 3*x ∧ (k:Int) ∣ 3*y ∧ (k:Int) ∣ q*z ∧ (k:Int) ∣ p*z ∧
      k * height p q a b L = m*(3*x) ∧
      k * ((p:Int)*real2 (spin a b L)-(q:Int)^2*(2*norm L)) = m*(3*y) ∧
      k * (spin a b L).2 = m*z := by
  obtain ⟨r,hr⟩ := h1
  obtain ⟨s,hs⟩ := h2
  have ha : Admissible p q (3*x) (3*y) z := ⟨by grind,⟨x+r,by omega⟩,⟨y+s,by omega⟩⟩
  obtain ⟨H,J,ex,ey,eq,ep,bal⟩ := admissible_pair ha
  obtain ⟨U,V,k,hk,e1,e2,joint,hb⟩ := reduce_pair (by omega) bal
  rw [e1] at ex eq
  rw [e2] at ey ep
  have er (w : E) : real2 (smul k w) = k * real2 w := by simp only [real2,smul]; grind
  rw [er] at ex ey
  change (k:Int)*U.2 = _ at eq
  change (k:Int)*V.2 = _ at ep
  have hu : 0 < real2 U := Int.pos_of_mul_pos_right (by rw [ex]; omega : 0 < (k:Int)*real2 U)
    (by omega)
  obtain ⟨a,b,L,M,m,na,nb,_,cl,_,ho,hi,pm,dm,ht,_⟩ := primitive_lift cop lt hu hb joint
  refine ⟨a,b,L,M,m,k,na,nb,cl,pm,dm,ht,hk,⟨_,ex.symm⟩,⟨-real2 V,by grind⟩,
    ⟨-U.2,by grind⟩,⟨-V.2,by grind⟩,?_⟩
  obtain ⟨hV,hU,hY⟩ := spin_pair na nb ht
  rw [← ho] at hV
  rw [← hi] at hU hY
  refine ⟨by rw [hV,Int.mul_left_comm,ex],by rw [hU,Int.mul_left_comm,ey]; grind,?_⟩
  apply Int.eq_of_mul_eq_mul_left (show (p:Int) ≠ 0 by omega)
  rw [Int.mul_left_comm,hY,Int.mul_left_comm (k:Int),ep,Int.mul_left_comm (p:Int)]
  grind

/-- The box for the two coordinates in a reduced basis. -/
theorem reduced_box {a b c u v : Int} (hb : -a ≤ b) (hb' : b ≤ a) (hc : a ≤ c) :
    a*u^2+c*v^2 ≤ 2*(a*u^2+b*u*v+c*v^2) := by
  have ha : 0 ≤ a := by omega
  have h := Int.mul_nonneg (Int.sub_nonneg_of_le hc) (Int.sq_nonneg v)
  rcases Int.le_total 0 (u*v) with h0 | h0
  · have := Int.mul_nonneg (Int.sub_nonneg_of_le hb) h0
    have := Int.mul_nonneg ha (Int.sq_nonneg (u-v))
    grind
  · have := Int.mul_nonneg (Int.sub_nonneg_of_le hb') (Int.neg_nonneg_of_nonpos h0)
    have := Int.mul_nonneg ha (Int.sq_nonneg (u+v))
    grind

end Erdos1206.Eisenstein
