import Erdos1206.ClosureCount

/-! A primitive obstruction at fixed small cube sum gives a reduced
rational point on one Mordell curve. The numerator and denominator
recover the modulus, including factors shared with the small sum. -/
namespace Erdos1206.PrefixTree.ClosureMordell
open Sieve ClosureFactors ThinCopies

variable {w m h X K T : Nat} {x y : Int}

def Point (m X : Nat) (q : Nat × Nat) :=
  0 < q.1 ∧ 0 < q.2 ∧ q.1 ≤ m*X ∧ q.2 ≤ X^2 ∧ q.1.Coprime q.2 ∧
  ∃ z : Nat, 4*q.1^3*q.2 = m^2*q.2^4 + 3*z^2

def recover (m : Nat) (q : Nat × Nat) := Nat.sqrt q.2 * (q.1 / Nat.gcd q.1 m)

private theorem separate (k : Code w m x y) (pw : 0 < w)
    (big : ∀ p, Prime p → p ∣ w → 5 ≤ p)
    (pr : ∀ p, Prime p → p ∣ w → p ∣ x.natAbs → p ∣ y.natAbs → False) :
    k.c.Coprime (k.t*k.d) ∧ k.d.Coprime k.s := by
  have split (p : Nat) (hp : Prime p) (dv : p ∣ w)
      (ls : p ∣ lin x y) (qt : p ∣ quad x y) : False := by
    have l : (p:Int) ∣ x+y := Int.ofNat_dvd_left.mpr ls
    have q : (p:Int) ∣ x^2-x*y+y^2 := Int.ofNat_dvd_left.mpr qt
    have z : (p:Int) ∣ 3*x^2 := by
      rw [show 3*x^2 = (x^2-x*y+y^2)+(x+y)*(2*x-y) by grind]
      exact Int.dvd_add q (Int.dvd_mul_of_dvd_left l)
    rw [Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_pow,Nat.pow_two] at z
    have pp := big p hp dv
    have r := (hp.split z).resolve_left (by
      intro d; have := Nat.le_of_dvd (by decide : 0 < (3:Int).natAbs) d; omega)
    have a := (hp.split r).elim id id
    have b := Int.dvd_sub l (Int.ofNat_dvd_left.mpr a)
    rw [show x+y-x = y by omega] at b
    exact pr p hp dv a (Int.ofNat_dvd_left.mp b)
  have cw : k.c ∣ w := ⟨_,k.modulus.symm⟩
  have dw : k.d ∣ w := ⟨k.c,by rw [Nat.mul_comm,k.modulus]⟩
  have cl : k.c ∣ lin x y := by
    rw [k.linear,Nat.pow_succ,Nat.mul_comm (k.c^2),Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have tq : k.t*k.d ∣ quad x y := by
    rw [k.quadratic,Nat.pow_succ]
    exact ⟨k.d^2,by ac_rfl⟩
  constructor
  · apply Nat.gcd_eq_one_iff.mpr
    intro j jc jt
    by_cases one : j = 1
    · exact one
    have jw := Nat.dvd_trans jc cw
    have := Nat.pos_of_dvd_of_pos jw pw
    obtain ⟨p,hp,pj⟩ := Representative.factor (show 1 < j by omega)
    exact (split p hp (Nat.dvd_trans pj jw) (Nat.dvd_trans pj (Nat.dvd_trans jc cl))
      (Nat.dvd_trans pj (Nat.dvd_trans jt tq))).elim
  apply Nat.gcd_eq_one_iff.mpr
  intro j jd js
  by_cases one : j = 1
  · exact one
  have jw := Nat.dvd_trans jd dw
  have := Nat.pos_of_dvd_of_pos jw pw
  obtain ⟨p,hp,pj⟩ := Representative.factor (show 1 < j by omega)
  exact (split p hp (Nat.dvd_trans pj jw)
    (Nat.dvd_trans pj (Nat.dvd_trans js (by rw [k.linear]; exact Nat.dvd_mul_left _ _)))
    (Nat.dvd_trans pj (Nat.dvd_trans jd (Nat.dvd_trans (Nat.dvd_mul_left _ _) tq)))).elim

theorem point_eq (k : Code w m x y) :
    4*(k.t*k.d)^3*k.c^2 = m^2*(k.c^2)^4 + 3*(k.t*k.c*(x-y).natAbs)^2 := by
  have e : 4*quad x y = (lin x y)^2+3*(x-y).natAbs^2 := by
    have f : 4*(x^2-x*y+y^2) = (x+y)^2+3*(x-y)^2 := by grind
    have nn : 0 ≤ x^2-x*y+y^2 := Eisenstein.norm_nn (x,y)
    unfold quad lin
    rw [← Int.ofNat_inj,Int.natCast_mul,Int.natCast_add,Int.natCast_mul,
      Int.natCast_pow,Int.natCast_pow,Int.natAbs_pow_two,Int.natAbs_pow_two,
      Int.natAbs_of_nonneg nn]
    exact f
  rw [k.linear,k.quadratic] at e
  have b := congrArg (fun z => z*(k.t*k.c)^2) e
  have a := k.product
  grind

theorem encode_point (k : Code w m x y) (pw : 0 < w) (pm : 0 < m) (b : w ≤ X)
    (big : ∀ p, Prime p → p ∣ w → 5 ≤ p)
    (pr : ∀ p, Prime p → p ∣ w → p ∣ x.natAbs → p ∣ y.natAbs → False) :
    Point m X (k.t*k.d,k.c^2) ∧ recover m (k.t*k.d,k.c^2) = w := by
  obtain ⟨cop,ds⟩ := separate k pw big pr
  have cw : k.c ∣ w := ⟨_,k.modulus.symm⟩
  have dw : k.d ∣ w := ⟨k.c,by rw [Nat.mul_comm,k.modulus]⟩
  have tm : k.t ∣ m := ⟨k.s,by rw [Nat.mul_comm,k.product]⟩
  have pt := Nat.pos_of_dvd_of_pos tm pm
  have g : Nat.gcd (k.t*k.d) m = k.t := by
    have j : m = k.t*k.s := by rw [Nat.mul_comm,k.product]
    conv => lhs; rhs; rw [j]
    rw [Nat.gcd_mul_left,ds,Nat.mul_one]
  refine ⟨⟨Nat.mul_pos pt (Nat.pos_of_dvd_of_pos dw pw),
    Nat.pow_pos (Nat.pos_of_dvd_of_pos cw pw),Nat.mul_le_mul (Nat.le_of_dvd pm tm)
      (Nat.le_trans (Nat.le_of_dvd pw dw) b),
    Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_dvd pw cw) b) 2,
    cop.symm.pow_right 2,_,point_eq k⟩,?_⟩
  have root : Nat.sqrt (k.c^2) = k.c := by
    have le := Nat.sqrt_le (k.c^2)
    have lt := Nat.lt_succ_sqrt (k.c^2)
    rw [← Nat.pow_two] at le lt
    have := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp le
    have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp lt
    omega
  simp only [recover,g,Nat.mul_div_cancel_left _ pt,root,k.modulus]

theorem bad_point (bad : obstruction h K X w) :
    ∃ u v : Int, u.natAbs ≤ h ∧ v.natAbs ≤ h ∧ 0 < (u^3+v^3).natAbs ∧
      ∃ q, Point (u^3+v^3).natAbs X q ∧ recover (u^3+v^3).natAbs q = w := by
  obtain ⟨hw,b,r⟩ := bad
  obtain ⟨u,v,x,y,hu,hv,pm,_,_,pr,eq⟩ := bad_signed hw
  have big := fun p hp dv => (r p hp dv).1
  have pw := Nat.lt_trans Nat.zero_lt_one hw.1
  obtain ⟨k⟩ := encode (m := (u^3+v^3).natAbs) pw big pr
    (by rw [eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast])
  exact ⟨u,v,hu,hv,pm,_,encode_point k pw pm b big pr⟩

/-- Uniform rational point bounds apply once per signed pair, with
no divisor-function factor. -/
theorem count (pts : ∀ m, 0 < m → m ≤ 2*h^3 → Count (Point m X) T) :
    Count (obstruction h K X) ((2*h+1)*((2*h+1)*T)) := by
  have signed : Count (fun i : Int => i.natAbs ≤ h) (2*h+1) := by
    refine ⟨(List.range (2*h+1)).map fun j : Nat => (j:Int)-h,by simp,?_⟩
    intro i hi
    exact List.mem_map.mpr ⟨(i+h).toNat,List.mem_range.mpr (by omega),by omega⟩
  let hit (u v : Int) (w : Nat) := 0 < (u^3+v^3).natAbs ∧
    ∃ q, Point (u^3+v^3).natAbs X q ∧ recover (u^3+v^3).natAbs q = w
  apply signed.index (fun u w => ∃ v, v.natAbs ≤ h ∧ hit u v w)
  · intro w hw
    obtain ⟨u,v,hu,hv,hv'⟩ := bad_point hw
    exact ⟨u,hu,v,hv,hv'⟩
  intro u hu
  apply signed.index (fun v w => hit u v w) (fun _ hw => hw.2)
  intro v hv
  have small : (u^3+v^3).natAbs ≤ 2*h^3 := by
    have a := Int.natAbs_add_le (u^3) (v^3)
    rw [Int.natAbs_pow,Int.natAbs_pow] at a
    have := Nat.pow_le_pow_left hu 3
    have := Nat.pow_le_pow_left hv 3
    omega
  by_cases pm : 0 < (u^3+v^3).natAbs
  · rw [← Nat.mul_one T]
    apply (pts _ pm small).index (fun q w => recover (u^3+v^3).natAbs q = w)
    · exact fun _ hw => hw.2.2
    intro q _
    apply Count.single
    exact fun _ i _ j => i.2.symm.trans j.2
  exact Count.empty fun _ hw => pm hw.2.1

end Erdos1206.PrefixTree.ClosureMordell
