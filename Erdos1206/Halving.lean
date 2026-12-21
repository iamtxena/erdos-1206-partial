import Erdos1206.SquareClasses
import Erdos1206.ShapeRecovery

/-!
Halve the translated point using the ratio (t+r)/(s-r). The common
factor of these two linear expressions controls the reduced numerator
directly, without estimating cancellation in a quartic.
-/
namespace Erdos1206.Descent

def Triple (r s t w : Nat) := s^2 = r^2+w^2 ∧ t^2 = r^2+16*w^2

private theorem larger {a b : Nat} (h : a^2 < b^2) : a < b := by
  by_cases e : b ≤ a
  · have := Nat.pow_le_pow_left e 2; omega
  · omega

/-- Cancellation for the linear forms. Here k = gcd(t+r,s-r). -/
theorem linear_bound {i j k v : Nat} (hk : 0 < k) (co : i.Coprime j)
    (e : (i+16*j)*v = 16*j*(k*(i+j))) : i^2 ≤ 240*(k*i) := by
  have c : (i+16*j).Coprime j := by
    unfold Nat.Coprime; rw [Nat.gcd_add_mul_right_left]; exact co
  have d : i+16*j ∣ 16*k*(i+j) := c.dvd_of_dvd_mul_left
    ⟨v,by rw [e]; grind⟩
  have f : i+16*j ∣ 240*k := by
    apply c.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_iff_right d).mpr
    exact ⟨16*k,by grind⟩
  have l := Nat.le_of_dvd (by omega) f
  rw [Nat.pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Halving gives another positive point distinct from 4. -/
theorem halve {r s t w : Nat} (hr : 0 < r) (hw : 0 < w) (h : Triple r s t w) :
    ∃ i j : Nat, 0 < j ∧ j < i ∧ i ≠ 4*j ∧ i.Coprime j ∧
      Point i j ∧ i^2 ≤ 240*(t+r) := by
  obtain ⟨hs,ht⟩ := h
  have w2 := Nat.pow_pos (n:=2) hw
  have rs : r < s := larger (by omega)
  have st : s < t := larger (by omega)
  obtain ⟨k,i,j,hk,hi,hj,co⟩ := reduce (m:=t+r) (n:=s-r) (by omega)
  have jp : 0 < j := Nat.pos_of_mul_pos_left (show 0 < k*j by omega)
  have ji : j < i := Nat.lt_of_mul_lt_mul_left (show k*j < k*i by omega)
  let v := t-r
  have ev : v+r = t := by unfold v; omega
  have ej : k*j+r = s := by omega
  have f : i*v = 16*j*(s+r) := by
    apply Nat.eq_of_mul_eq_mul_left hk
    calc k*(i*v) = (t+r)*v := by rw [← Nat.mul_assoc,← hi]
      _ = 16*w^2 := by grind
      _ = 16*(k*j)*(s+r) := by grind
      _ = _ := by grind
  have ht4 : i ≠ 4*j := by
    intro he
    have e : v = 4*(s+r) := Nat.eq_of_mul_eq_mul_left (show 0 < 4*j by omega) (by grind)
    rw [he,Nat.mul_left_comm] at hi
    omega
  have sum : k*(i+j) = s+t := by rw [Nat.mul_add]; omega
  have e1 : (i+16*j)*(s+r) = i*(s+t) := by grind
  have e2 : (i+16*j)*v = 16*j*(k*(i+j)) := by rw [sum]; grind
  refine ⟨i,j,jp,ji,ht4,co,?_,by rw [hi]; exact linear_bound hk co e2⟩
  have b : k*j*(s+r) = w^2 := by grind
  refine clear_square hk ⟨w*(i+16*j),?_⟩
  calc
    k^2*(i*j*(i+j)*(i+16*j)) = k*j*(i*(k*(i+j)))*(i+16*j) := by grind
    _ = k*j*(i+16*j)*(s+r)*(i+16*j) := by rw [sum,← e1]; grind
    _ = _ := by rw [Nat.mul_pow,← b]; grind

private theorem sq_abs (x : Int) : (↑(x.natAbs^2) : Int) = x^2 := by
  rw [Nat.pow_two,Int.natAbs_mul_self]; grind

private theorem abs_triple {r s t w : Int}
    (h : s^2 = r^2+w^2 ∧ t^2 = r^2+16*w^2) :
    Triple r.natAbs s.natAbs t.natAbs w.natAbs := by
  constructor <;> apply Int.ofNat_inj.mp <;>
    simp only [Int.natCast_add,Int.natCast_mul,sq_abs] <;> first | exact h.1 | exact h.2

private theorem pos_sq {a : Nat} (h : 0 < a^2) : 0 < a :=
  Nat.pos_of_ne_zero (fun e => by rw [e] at h; contradiction)

/-- Translation at common class 5. Include the unreduced height bounds. -/
theorem translate_five {a b c d H : Nat}
    (ha : a^2 ≤ H) (hb : b^2 ≤ H) (ne : a^2 ≠ 4*b^2)
    (hc : 5*c^2 = a^2+b^2) (hd : 5*d^2 = a^2+16*b^2) :
    ∃ r s t w, 0 < r ∧ 0 < w ∧ Triple r s t w ∧
      r^2 ≤ 136*H^2 ∧ w^2 ≤ 16*H^2 := by
  have hc' : 5*(c:Int)^2 = (a:Int)^2+(b:Int)^2 := by
    have := congrArg (fun z : Nat => (z:Int)) hc; push_cast at this; exact this
  have hd' : 5*(d:Int)^2 = (a:Int)^2+16*(b:Int)^2 := by
    have := congrArg (fun z : Nat => (z:Int)) hd; push_cast at this; exact this
  let W := (a:Int)^2-4*(b:Int)^2
  let R := 10*((c:Int)*d-(a:Int)*b)
  have p := ShapeRecovery.SquareTest.translate hc' hd'
  have tr := abs_triple (r:=R) (w:=W) ⟨p.1.symm,p.2.symm⟩
  have nn : 0 < W.natAbs := by
    apply Int.natAbs_pos.mpr
    unfold W
    rw [← Int.natCast_pow,← Int.natCast_pow]
    omega
  have id : 25*((c*d)^2-(a*b)^2 : Int) = W^2 := by unfold W; grind
  have pos : 0 < W^2 := by rw [← sq_abs]; have := Nat.pow_pos (n:=2) nn; omega
  have lt : a*b < c*d := by
    apply larger
    have : ((a:Int)*b)^2 < ((c:Int)*d)^2 := by omega
    apply Int.ofNat_lt.mp
    push_cast; exact this
  have hR : R.natAbs = 10*(c*d-a*b) := by
    have e : (↑(10*(c*d-a*b):Nat) : Int) = R := by
      rw [Int.natCast_mul,Int.natCast_sub (by omega)]; push_cast; rfl
    rw [← e,Int.natAbs_natCast]
  refine ⟨_,_,_,_,by rw [hR]; omega,nn,tr,?_,?_⟩
  · calc
      R.natAbs^2 ≤ (10*(c*d))^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4*((5*c^2)*(5*d^2)) := by grind
      _ ≤ 4*((2*H)*(17*H)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 136*H^2 := by grind
  · have hw : W.natAbs ≤ 4*H := by
      unfold W
      rw [← Int.natCast_pow,← Int.natCast_pow]
      omega
    exact Nat.le_trans (Nat.pow_le_pow_left hw 2) (by grind)

theorem step_bound {a b : Nat} (ha : 0 < a^2) (hb : 0 < b^2)
    (co : (a^2).Coprime (b^2)) (ne : a^2 ≠ 4*b^2)
    (p : Sq ((a^2+b^2)*(a^2+16*b^2))) :
    ∃ i j : Nat, 0 < j ∧ j < i ∧ i ≠ 4*j ∧ i.Coprime j ∧
      Point i j ∧ i^2 ≤ 7680*max (a^2) (b^2) := by
  let H := max (a^2) (b^2)
  have u := Nat.le_max_left (a^2) (b^2)
  have v := Nat.le_max_right (a^2) (b^2)
  have input : ∃ r s t w, 0 < r ∧ 0 < w ∧ Triple r s t w ∧
      r^2 ≤ 136*H^2 ∧ w^2 ≤ 16*H^2 := by
    obtain ⟨c,d,k,hk,hc,hd⟩ := residual ha co p
    rcases hk with rfl|rfl
    · have hH : H ≤ H^2 := by
        rw [Nat.pow_two]
        exact Nat.le_mul_of_pos_right _ (by unfold H; omega)
      exact ⟨a,c,d,b,pos_sq ha,pos_sq hb,⟨by omega,by omega⟩,by unfold H at *; omega,
        by unfold H at *; omega⟩
    · exact translate_five u v ne hc hd
  obtain ⟨r,s,t,w,hr,hw,tr,pr,pw⟩ := input
  obtain ⟨i,j,hj,hij,nij,cij,q,bd⟩ := halve hr hw tr
  have ht := tr.2
  have hp := Nat.pow_pos (n:=2) (show 0 < H by unfold H; omega)
  have rt : r < 12*H := larger (by rw [Nat.mul_pow]; omega)
  have tt : t < 20*H := larger (by rw [Nat.mul_pow]; omega)
  exact ⟨i,j,hj,hij,nij,cij,q,by change i^2 ≤ 7680*H; omega⟩

end Erdos1206.Descent
