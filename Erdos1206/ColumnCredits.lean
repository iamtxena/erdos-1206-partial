import Erdos1206.ColumnMass
import Erdos1206.PrimeEscape

/-! A partial prime-cost test for the first k columns of the actual
closed partition. For each complementary scale it is enough to exhibit
a divisor of m that is larger than the coordinate and is supported on
affordable primes. The divisor may depend on the scale. -/
namespace Erdos1206.PrefixTree.PrimeEscape
open Sieve
variable {N k t i b m : Nat} {c : Nat → Nat}

def Credit (c : Nat → Nat) (N k m : Nat) :=
  ∀ t i, 1 < t → k < i → t*i = m →
    ∃ b, b ∣ m ∧ i < b ∧ ∀ p, Prime p → p ∣ b → t*c p ≤ N*p

theorem credit_small (valid : ∀ p, Prime p → Valid p (c p))
    (cred : Credit c N k (t*i)) (node : Node N t) (proper : 1 < t) (pi : 0 < i) :
    i ≤ k := by
  apply Nat.le_of_not_gt
  intro hi
  obtain ⟨b,dv,gt,low⟩ := cred t i proper hi rfl
  have cop : b.Coprime t := by
    apply Nat.gcd_eq_one_iff.mpr
    intro j jb jt
    have := Nat.pos_of_dvd_of_pos jt node.pos
    by_cases one : j = 1
    · exact one
    obtain ⟨p,hp,pj⟩ := Representative.factor (show 1 < j by omega)
    obtain ⟨u,eu⟩ := Nat.dvd_trans pj jt
    have e : t = u*p := eu.trans (Nat.mul_comm ..)
    have h := low p hp (Nat.dvd_trans pj jb)
    rw [e, Nat.mul_right_comm] at h
    have bound := Nat.le_of_mul_le_mul_right h (Nat.lt_trans Nat.zero_lt_one hp.1)
    exact (exclude hp (valid p hp) bound (e ▸ node)).elim
  exact Nat.not_lt_of_ge (Nat.le_of_dvd pi (cop.dvd_of_dvd_mul_left dv)) gt

/-- Distinct test points give an additive lower bound on B_k. -/
theorem credit_columns (valid : ∀ p, Prime p → Valid p (c p))
    {D : List Nat} (nd : D.Nodup) (ran : ∀ m ∈ D, 0 < m ∧ m ≤ N)
    (test : ∀ m ∈ D, Credit c N k m) :
    D.length ≤ columnMass k N := by
  let B := fun m => decide (m ∈ D)
  have sub : D ⊆ (List.range' 1 N).filter B := by
    intro m hm
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by have := ran m hm; omega),decide_eq_true hm⟩
  apply Nat.le_trans (nd.length_le_of_subset sub)
  apply mask_size
  intro t ht
  have child := mem_children.mp ht
  have take : (block N t).filter B ⊆ (List.range' 1 k).map (t*·) := by
    intro m hm
    obtain ⟨h,ok⟩ := List.mem_filter.mp hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have pi := (List.mem_range'_1.mp hi).1
    have small := credit_small valid (test _ (of_decide_eq_true ok)) child.1 child.2.1 pi
    exact List.mem_map.mpr ⟨i,List.mem_range'_1.mpr ⟨pi,by omega⟩,rfl⟩
  have dis : (block N t).Nodup := by
    rw [block,List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun ne e => ne (Nat.eq_of_mul_eq_mul_left child.1.pos e))
      List.nodup_range'
  simpa only [List.length_map,List.length_range'] using
    (dis.sublist List.filter_sublist).length_le_of_subset take

end Erdos1206.PrefixTree.PrimeEscape
