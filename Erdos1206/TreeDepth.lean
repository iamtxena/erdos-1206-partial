import Erdos1206.PrunedTree
import Erdos1206.TransversalSearch

namespace Erdos1206.PrefixTree
noncomputable section

def product (Z : Nat → Nat) (n : Nat) :=
  ((children n).map fun d => Z (n/d)).prod

/-- A multiplicative form of the tree identity. If every legal query
costs a factor at least a/b, charges at all node sizes telescope. -/
theorem product_bound (Z w : Nat → Nat) {a b c N : Nat}
    (pay : ∀ n, 0 < n → n ≤ N →
      a^(w n) * Z n ≤ b^(w n) * c^(n-volume n) * product Z n)
    (p : 0 < N) : a^(total w N) * Z N ≤ b^(total w N) * c^N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have sub (L : List Nat) (s : L ⊆ children N) :
        a^(Half.sum L (fun d => total w (N/d))) * (L.map fun d => Z (N/d)).prod ≤
        b^(Half.sum L (fun d => total w (N/d))) * c^(Half.sum L (fun d => N/d)) := by
      induction L with
      | nil => simp [Half.sum]
      | cons d L h =>
        have r := mem_children.mp (s (.head _))
        have v := Nat.div_le_self N d
        have u := ih _ (Nat.div_lt_self p r.2.1)
          (fun n pn l => pay n pn (Nat.le_trans l v)) (Nat.div_pos r.1.bound r.1.pos)
        have z := Nat.mul_le_mul u (h (fun _ m => s (.tail _ m)))
        simp only [Half.sum,List.map_cons,List.sum_cons,List.prod_cons,Nat.pow_add] at *
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))
    have below : a^(subtotal (total w) N) * product Z N ≤
        b^(subtotal (total w) N) * c^(volume N) := sub _ (List.Subset.refl _)
    have rootCost := pay N p (Nat.le_refl _)
    rw [split _ p,Nat.pow_add,Nat.pow_add]
    calc
      _ = a^(subtotal (total w) N) * (a^(w N) * Z N) := by ac_rfl
      _ ≤ a^(subtotal (total w) N) * (b^(w N) * c^(N-volume N) * product Z N) :=
        Nat.mul_le_mul_left _ rootCost
      _ = (b^(w N) * c^(N-volume N)) * (a^(subtotal (total w) N) * product Z N) := by ac_rfl
      _ ≤ (b^(w N) * c^(N-volume N)) * (b^(subtotal (total w) N) * c^(volume N)) :=
        Nat.mul_le_mul_left _ below
      _ = b^(w N) * b^(subtotal (total w) N) * (c^(N-volume N) * c^(volume N)) := by ac_rfl
      _ = _ := by rw [← Nat.pow_add c,Nat.sub_add_cancel (volume_le _)]

open TransversalSearch

/-- The state lists may encode integer multiplicities. Only their
cardinalities and surviving counts enter the telescope. -/
theorem depth_bound {α : Type} (Z w : Nat → Nat) (W : Nat → List α) (g : Nat → α → Bool)
    {k d c N : Nat}
    (sz : ∀ n, 0 < n → n ≤ N → (W n).length = c^(n-volume n) * product Z n)
    (ok : ∀ n, 0 < n → n ≤ N → count (g n) (W n) = Z n)
    (run : ∀ n, 0 < n → n ≤ N → Deep (g n) k d (w n) (W n))
    (p : 0 < N) :
    (k^4)^(total w N) * Z N ≤ (k^4-1)^(total w N) * c^N := by
  apply product_bound Z w _ p
  intro n hn le
  have t := decay (run n hn le)
  rw [ok n hn le,sz n hn le,← Nat.mul_assoc] at t
  exact t

end
end Erdos1206.PrefixTree
