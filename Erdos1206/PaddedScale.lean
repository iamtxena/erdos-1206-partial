import Erdos1206.LocalSlope
import Erdos1206.Representative

/-! A common rough factor can prevent every proper ancestor of a
closed scale. Its prime factors must lie in a sufficiently narrow band. -/
namespace Erdos1206.PrefixTree
open Sieve
variable {N t g a b u v L : Nat}

/-- The factor g is large enough that an ancestor must use one of its
primes. Even the shortest possible nontrivial ascent makes that prime
too small for the ancestor's roughness test. -/
theorem padded_child (node : Node N t) (proper : 1 < t) (eq : t = g*a)
    (size : a ≤ g) (lower : ∀ p, Prime p → p ∣ t → L ≤ p)
    (upper : ∀ p, Prime p → p ∣ g → p ≤ L*(N/t)) : Child N t := by
  refine ⟨node,proper,?_⟩
  intro u anc pu du
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨k,ek⟩ := du
  have large : 1 < k := by
    apply Nat.lt_of_not_ge
    intro hk
    have := Nat.mul_le_mul_left u hk
    omega
  obtain ⟨r,pr,rk⟩ := Representative.factor large
  have lk := Nat.le_trans (lower r pr (Nat.dvd_trans rk ⟨u,by rw [ek,Nat.mul_comm]⟩))
    (Nat.le_of_dvd (by omega) rk)
  have length : L*(N/t) ≤ N/u := by
    apply (Nat.le_div_iff_mul_le anc.pos).mpr
    calc
      _ ≤ k*(N/t)*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lk)
      _ = t*(N/t) := by rw [ek]; ac_rfl
      _ ≤ N := Nat.mul_div_le _ _
  have cop : u.Coprime g := by
    apply Nat.gcd_eq_one_iff.mpr
    intro d ud gd
    have := Nat.pos_of_dvd_of_pos ud anc.pos
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,hp,pd⟩ := Representative.factor (show 1 < d by omega)
    have sm := Nat.le_trans (upper p hp (Nat.dvd_trans pd gd)) length
    have := (anc.rough p (Nat.lt_trans (by decide) hp.1) sm).symm.eq_one_of_dvd
      (Nat.dvd_trans pd ud)
    have := hp.1
    omega
  have ua : u ∣ a := cop.dvd_of_dvd_mul_left ⟨k,eq.symm.trans ek⟩
  have le : u ≤ a := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (eq ▸ node.pos : 0 < g*a)) ua
  have small : u ≤ N/u := (Nat.le_div_iff_mul_le anc.pos).mpr
    (Nat.le_trans (Nat.mul_le_mul (Nat.le_trans le size) le) (eq ▸ node.bound))
  have := (anc.rough u anc.pos small).eq_one_of_dvd (Nat.dvd_refl u)
  omega

/-- The factor g is recoverable from the scale, even if different rows
use different numbers of primes in that band. -/
theorem padded_unique (hg : 0 < g) (eq : g*a = u*b)
    (h : g.Coprime b) (k : u.Coprime a) : g = u ∧ a = b := by
  have gu : g ∣ u := h.dvd_of_dvd_mul_right ⟨a,eq.symm⟩
  have ug : u ∣ g := k.dvd_of_dvd_mul_right ⟨b,eq⟩
  obtain rfl := Nat.dvd_antisymm gu ug
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hg eq⟩

/-- A factor of a residual coordinate supported below the child length
cannot come from the scale. Used for the simultaneous prime exclusions. -/
theorem residual_dvd_iff (node : Node N t) {j m : Nat} (pj : 0 < j) (bj : j ≤ N/t)
    (pm : 0 < m) (eq : t*j = m*a) (pv : 0 < v) (bv : v ≤ N/t) :
    v ∣ a ↔ v ∣ LocalSlope.residual j m := by
  have co := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left t m))
    (node.rough v pv bv)
  rw [(LocalSlope.split_entry node pj bj pm eq).2.1]
  exact ⟨co.symm.dvd_of_dvd_mul_left,fun h => Nat.dvd_trans h (Nat.dvd_mul_left _ _)⟩

namespace LocalSlope

/-- Count primes from an arbitrary test list, one per occurrence. -/
def hits (S : List Nat) (x : Nat) := (S.filter fun p => decide (p ∣ x)).length

variable {S : List Nat} {m j x : Nat}

theorem hits_split (pr : ∀ p ∈ S, Prime p)
    (sq : ∀ p ∈ S, ¬ p^2 ∣ m*x) :
    hits S (m*x) = hits S m + hits S x := by
  induction S with
  | nil => simp [hits]
  | cons p S ih =>
    have main := ih (fun q h => pr q (.tail _ h)) (fun q h => sq q (.tail _ h))
    have iff : p ∣ m*x ↔ p ∣ m ∨ p ∣ x :=
      ⟨(pr p (.head _)).split,fun h => h.elim
        (fun a => Nat.dvd_trans a (Nat.dvd_mul_right _ _))
        (fun a => Nat.dvd_trans a (Nat.dvd_mul_left _ _))⟩
    have ne (a : p ∣ m) (b : p ∣ x) : False :=
      sq p (.head _) (by rw [Nat.pow_two]; exact Nat.mul_dvd_mul a b)
    unfold hits at *
    by_cases h : p ∣ m
    · have k : ¬ p ∣ x := ne h
      simp [iff,h,k,main,Nat.add_right_comm]
    · by_cases k : p ∣ x <;> simp [iff,h,k,main,Nat.add_assoc]

theorem hits_empty (node : Node N t) (pj : 0 < j) (bj : j ≤ N/t)
    (pm : 0 < m) (eq : t*j = m*a)
    (band : ∀ p ∈ S, residual j m < p ∧ p ≤ N/t) : hits S a = 0 := by
  have pos : 0 < residual j m := Nat.pos_of_mul_pos_left
    (show 0 < m / Nat.gcd t m * residual j m by
      rw [← (split_entry node pj bj pm eq).2.2]; exact pj)
  unfold hits
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro p hp
  obtain ⟨lo,hi⟩ := band p hp
  have no : ¬ p ∣ a := fun e => Nat.not_le.mpr lo (Nat.le_of_dvd pos
    ((residual_dvd_iff node pj bj pm eq (Nat.lt_trans pos lo) hi).mp e))
  simp [no]

/-- If one primitive slot misses the band, concentration on the actual
vertices bounds the total number of hits across all primitive slots.
No slope is specified or selected in this estimate. -/
theorem four_hits {b c d l w : Nat} (pr : ∀ p ∈ S, Prime p)
    (empty : hits S a = 0) (lo : l ≤ hits S (m*a))
    (ok : ∀ v ∈ [a,b,c,d], (∀ p ∈ S, ¬ p^2 ∣ m*v) ∧ hits S (m*v) ≤ l+w) :
    hits S a + hits S b + hits S c + hits S d ≤ 3*w := by
  rw [hits_split pr (ok a (by simp)).1,empty] at lo
  have bound (v) (hv : v ∈ [a,b,c,d]) : hits S v ≤ w := by
    obtain ⟨f,h⟩ := ok v hv
    rw [hits_split pr f] at h
    omega
  have := bound b (by simp)
  have := bound c (by simp)
  have := bound d (by simp)
  omega

end LocalSlope

end Erdos1206.PrefixTree
