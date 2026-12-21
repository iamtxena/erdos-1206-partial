import Erdos1206.FactorBudget

/-! The cubic linear-form restriction on the Eisenstein parameter.
Two parameters in the same projective class modulo c give a
determinant divisible by c^3, provided the common norm is a unit
at all primes of c. -/
namespace Erdos1206.PrefixTree.ClosureSlope
open Eisenstein Sieve

def twist (m z : E) := mul m (mul z (mul z z))

def traceSlot (z : E) := z.1 + z.2

theorem cube_det (m z w : E) :
    let a := (mul z (bar w)).1
    det (twist m z) (twist m w) = 3 * norm m * a * (a + det z w) * det z w := by
  simp only [twist,mul,bar,det,norm]
  grind

variable {m z w : E} {c : Nat}

theorem three_lines (hz : (c:Int)^3 ∣ traceSlot (twist m z))
    (hw : (c:Int)^3 ∣ traceSlot (twist m w)) :
    let a := (mul z (bar w)).1
    c^3 ∣ (3 * norm m * a * (a + det z w)).natAbs * (det z w).natAbs := by
  let X := twist m z
  let Y := twist m w
  have dv : (c:Int)^3 ∣ det (twist m z) (twist m w) := by
    change (c:Int)^3 ∣ det X Y
    rw [show det X Y = traceSlot X * Y.2 - X.2 * traceSlot Y by
      unfold traceSlot det; grind]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hz) (Int.dvd_mul_of_dvd_right hw)
  rw [cube_det,← Int.natCast_pow,Int.ofNat_dvd_left,Int.natAbs_mul] at dv
  exact dv

/-- At each prime of c, relative to one invertible solution, the new
parameter is in one of just three projective classes. -/
theorem residue {p : Nat} (hp : Prime p) (dv : p ∣ c)
    (unit : ¬ p ∣ (3*norm m).natAbs)
    (hz : (c:Int)^3 ∣ traceSlot (twist m z))
    (hw : (c:Int)^3 ∣ traceSlot (twist m w)) :
    let a := (mul z (bar w)).1
    p ∣ a.natAbs ∨ p ∣ (a + det z w).natAbs ∨ p ∣ (det z w).natAbs := by
  have k := Nat.dvd_trans (Nat.dvd_trans dv
    (show c ∣ c^3 by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)) (three_lines hz hw)
  rw [Int.natAbs_mul,Int.natAbs_mul] at k
  rcases hp.split k with h|h
  · rcases hp.split h with l|l
    · exact Or.inl ((hp.split l).resolve_left unit)
    exact Or.inr (Or.inl l)
  exact Or.inr (Or.inr h)

theorem slope_lift (hc : 0 < c) (hz : (c:Int)^3 ∣ traceSlot (twist m z))
    (hw : (c:Int)^3 ∣ traceSlot (twist m w))
    (unit : c.Coprime (3*norm m*norm z*norm w).natAbs)
    (same : c ∣ (det z w).natAbs) : c^3 ∣ (det z w).natAbs := by
  let a := (mul z (bar w)).1
  have cancel : c.Coprime (3*norm m*a*(a+det z w)).natAbs := by
    apply Nat.gcd_eq_one_iff.mpr
    intro k kc kd
    by_cases one : k = 1
    · exact one
    have kn := Nat.pos_of_dvd_of_pos kc hc
    obtain ⟨p,hp,pd⟩ := Representative.factor (show 1 < k by omega)
    have pc := Nat.dvd_trans pd kc
    have dt : (p:Int) ∣ det z w := Int.ofNat_dvd_left.mpr (Nat.dvd_trans pc same)
    have no : ¬p ∣ (3*norm m*norm z*norm w).natAbs :=
      fun h => Nat.ne_of_gt hp.1 (Nat.gcd_eq_one_iff.mp unit _ pc h)
    have dv := Nat.dvd_trans pd kd
    rw [Int.natAbs_mul,Int.natAbs_mul] at dv
    have da : (p:Int) ∣ a := by
      rcases hp.split dv with h|h
      · rcases hp.split h with u|u
        · exact False.elim (no (Int.ofNat_dvd_left.mp (Int.dvd_mul_of_dvd_left
            (Int.dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr u)))))
        exact Int.ofNat_dvd_left.mpr u
      have := Int.dvd_sub (Int.ofNat_dvd_left.mpr h) dt
      rwa [Int.add_sub_cancel] at this
    have dn : (p:Int) ∣ norm z * norm w := by
      rw [← norm_bar w,← norm_mul]
      have eh : (mul z (bar w)).2 = -det z w := by simp only [mul,bar,det]; grind
      rw [norm,eh]
      have square {v : Int} (a : (p:Int) ∣ v) : (p:Int) ∣ v^2 := by
        rw [Int.pow_succ,Int.pow_one]
        exact Int.dvd_mul_of_dvd_left a
      exact Int.dvd_add (Int.dvd_sub (square da) (Int.dvd_mul_of_dvd_left da))
        (square (Int.dvd_neg.mpr dt))
    apply False.elim
    apply no
    rw [Int.mul_assoc (3*norm m)]
    exact Int.ofNat_dvd_left.mp (Int.dvd_mul_of_dvd_right dn)
  exact (cancel.pow_left 3).dvd_of_dvd_mul_left (three_lines hz hw)

theorem slope_unique (hc : 0 < c) (hz : (c:Int)^3 ∣ traceSlot (twist m z))
    (hw : (c:Int)^3 ∣ traceSlot (twist m w))
    (unit : c.Coprime (3*norm m*norm z*norm w).natAbs)
    (same : c ∣ (det z w).natAbs)
    (small : 4*norm z*norm w < 3*((c:Int)^3)^2) : det z w = 0 := by
  have h := slope_lift hc hz hw unit same
  by_cases zero : det z w = 0
  · exact zero
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr zero) h
  have b : ((c:Int)^3)^2 ≤ (det z w)^2 := by
    have e : ((c^3)^2:Nat) ≤ (det z w).natAbs^2 := Nat.pow_le_pow_left le _
    rw [← Int.ofNat_le,Int.natCast_pow,Int.natCast_pow,Int.natCast_pow,Int.natAbs_pow_two] at e
    exact e
  have := area z w
  omega

end Erdos1206.PrefixTree.ClosureSlope
