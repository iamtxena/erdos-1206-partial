import Erdos1206.PrefixTree

/-! A charge on a whole band of the prefix tree. Any two nested
nodes have lengths m, k with k² < m, so a band [H,H²] meets each
path at most once. Only losses strictly above the band have to be paid. -/
namespace Erdos1206.PrefixTree
open Half
noncomputable section

/-- The portion of the tree sum from lengths strictly above B. -/
def above (B : Nat) (w : Nat → Nat) (m : Nat) := if B < m then w m else 0

/-- Separate the root even when the summand depends on the scale itself. -/
theorem sum_scales {N : Nat} (p : 0 < N) (F : Nat → Nat) :
    sum (scales N) F = F 1 + sum (children N) (fun d =>
      sum (scales (N/d)) (fun e => F (d*e))) := by
  have h : (scales N).Perm (1 :: (children N).flatMap (fun d =>
      (scales (N/d)).map (d*·))) := decompose p
  rw [sum,(h.map F).sum_nat,List.map_cons,List.sum_cons]
  congr 1
  generalize children N = l
  induction l with
  | nil => simp [sum]
  | cons d l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp [sum,Function.comp_def]

/-- The flow S may increase at each split by at most w at that node.
At a cut given by [H,H²], its total is bounded by the initial flow and
the charges above that cut. Nodes that jump across the band can be ignored. -/
theorem band_charge {N H : Nat} (p : 0 < N) (S w : Nat → Nat)
    (step : ∀ t ∈ scales N, sum (children (N/t)) (fun d => S (t*d)) ≤ S t + w (N/t)) :
    sum (scales N) (fun t => if H ≤ N/t ∧ N/t ≤ H^2 then S t else 0) ≤
      S 1 + total (above (H^2) w) N := by
  induction N using Nat.strongRecOn generalizing S with
  | ind N ih =>
    rw [sum_scales p]
    by_cases small : N ≤ H^2
    · have z : sum (children N) (fun d => sum (scales (N/d))
          (fun e => if H ≤ N/(d*e) ∧ N/(d*e) ≤ H^2 then S (d*e) else 0)) ≤ 0 := by
        suffices ∀ d ∈ children N, sum (scales (N/d))
            (fun e => if H ≤ N/(d*e) ∧ N/(d*e) ≤ H^2 then S (d*e) else 0) ≤ 0 by
          simpa only [const,Nat.mul_zero] using mono (g := fun _ => 0) this
        intro d hd
        have a := mem_children.mp hd
        have b := a.1.small a.2.1
        have r : N/d < H := Nat.lt_of_not_ge (fun le =>
          Nat.not_le_of_lt b (Nat.le_trans small (Nat.pow_le_pow_left le 2)))
        have q (e) (_ : e ∈ scales (N/d)) :
            (if H ≤ N/(d*e) ∧ N/(d*e) ≤ H^2 then S (d*e) else 0) ≤ 0 := by
          rw [← Nat.div_div_eq_div_mul]
          have := Nat.div_le_self (N/d) e
          split <;> omega
        simpa only [const,Nat.mul_zero] using mono (g := fun _ => 0) q
      split <;> omega
    have top := step 1 (mem_scales.mpr (root p))
    simp only [Nat.div_one,Nat.one_mul] at top
    change sum (children N) S ≤ S 1 + w N at top
    have below (d) (hd : d ∈ children N) :
        sum (scales (N/d)) (fun e =>
          if H ≤ N/(d*e) ∧ N/(d*e) ≤ H^2 then S (d*e) else 0) ≤
        S d + total (above (H^2) w) (N/d) := by
      have a := mem_children.mp hd
      simp only [← Nat.div_div_eq_div_mul]
      have k := ih _ (Nat.div_lt_self p a.2.1) (Nat.div_pos a.1.bound a.1.pos)
        (fun e => S (d*e)) (by
          intro t ht
          have s := step (d*t) (mem_scales.mpr (a.1.nested.mpr (mem_scales.mp ht)))
          simpa only [Nat.div_div_eq_div_mul,Nat.mul_assoc] using s)
      simpa only [Nat.mul_one] using k
    have b := mono below
    rw [Half.add] at b
    rw [split _ p, show above (H^2) w N = w N by simp [above,Nat.lt_of_not_ge small]]
    simp only [Nat.div_one,small,and_false,↓reduceIte,Nat.zero_add,subtotal]
    omega

end
end Erdos1206.PrefixTree
