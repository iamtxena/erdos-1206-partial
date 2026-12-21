import Erdos1206.PrefixTree

/-!
Cost of ignoring up to k coordinates chosen separately in each part.
The count for the first k columns majorizes every such mask and has
an exact global budget on the tree, even when some scales fail closure.
-/
namespace Erdos1206.PrefixTree
noncomputable section
open Half

def columnMass (k n : Nat) := separate (min k) n

theorem columnMass_eq (n : Nat) :
    columnMass 1 n = n - volume n + (children n).length := by
  unfold columnMass separate subtotal
  have eq : sum (children n) (fun d => min 1 (n/d)) = sum (children n) (fun _ => 1) := by
    apply congr_sum
    intro t ht
    have a := (mem_children.mp ht).1
    have := Nat.div_pos a.bound a.pos
    omega
  rw [eq,Half.const,Nat.mul_one]

theorem columnMass_bound (k n : Nat) : min k n ≤ columnMass k n := by
  have h : min k (volume n) ≤ subtotal (min k) n := by
    unfold volume subtotal
    generalize children n = L
    induction L with
    | nil => simp [sum]
    | cons t L ih =>
      simp only [sum,List.map_cons,List.sum_cons] at *
      generalize n/t = x
      omega
  unfold columnMass separate
  have := volume_le n
  omega

/-- At every other node the first k columns pay only for the
increase over the k coordinates already charged by the parent. -/
theorem columnMass_telescope {n : Nat} (p : 0 < n) (k : Nat) :
    min k n + total (fun h => columnMass k h - k) n = n := by
  have eq : loss (min k) = fun h => columnMass k h - k := by
    funext h
    change columnMass k h - min k h = columnMass k h - k
    have b : subtotal (min k) h ≤ volume h := Half.mono (fun _ _ => Nat.min_le_right _ _)
    have := volume_le h
    unfold columnMass separate
    omega
  rw [← eq]
  exact telescope (min k) (fun m _ => columnMass_bound k m) p

/-- The mask can be chosen after seeing all the blocks. No condition is
needed at uncovered singleton points. -/
theorem mask_size {k n : Nat} {B : Nat → Bool}
    (cap : ∀ t ∈ children n, ((block n t).filter B).length ≤ k) :
    ((List.range' 1 n).filter B).length ≤ columnMass k n := by
  have u := union_spec n
  have sub : ((blocks n).flatten.filter (fun x => !B x)) ⊆
      (List.range' 1 n).filter (fun x => !B x) := by
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨u.2.1 a,b⟩
  have le := (u.1.sublist List.filter_sublist).length_le_of_subset sub
  have cut (V : List Nat) : (V.filter B).length + (V.filter fun x => !B x).length = V.length := by
    induction V with
    | nil => rfl
    | cons x V ih => cases h : B x <;> simp only [List.filter_cons,h,Bool.not_false,
        Bool.not_true,↓reduceIte,Bool.false_eq_true,List.length_cons] <;> omega
  have size : ((blocks n).flatten.filter B).length ≤ subtotal (min k) n := by
    unfold blocks subtotal
    generalize children n = L at *
    induction L with
    | nil => simp
    | cons t L ih =>
      have a := cap t (.head _)
      have b := List.length_filter_le B (block n t)
      rw [show (block n t).length = n/t by simp [block]] at b
      have c := ih (fun s hs => cap _ (.tail _ hs))
      simp only [List.map_cons,List.flatten_cons,List.filter_append,List.length_append,
        sum,List.sum_cons] at c ⊢
      omega
  have b := cut (List.range' 1 n)
  rw [List.length_range'] at b
  have c := cut (blocks n).flatten
  rw [u.2.2] at c
  unfold columnMass separate
  omega

end
end Erdos1206.PrefixTree

namespace Erdos1206.PrefixTree.Drift

/-! Rational generator inequality with beta = 99/200 and gamma = 2/5.
At v = a/b, phi(v) = v + 5v/(10v+3) + 50v/(10v+9).
We clear the positive denominator 200 b s² t² r w. -/

private def pos (x y : Nat) :=
  60000000*x^7 + 65500000*x^6*y + 129945000*x^3*y^4 +
  35366850*x^2*y^5 + 968841*y^7
private def neg (x y : Nat) :=
  136000000*x^5*y^2 + 78470000*x^4*y^3 + 4373190*x*y^6

private theorem large (u y : Nat) : neg (u+y) y ≤ pos (u+y) y := by
  have eq : pos (u+y) y = neg (u+y) y +
      (60000000*u^7 + 485500000*u^6*y + 1517000000*u^5*y^2 + 2324030000*u^4*y^3 +
       1866065000*u^3*y^4 + 836881850*u^2*y^5 + 275315510*u*y^6 + 72937501*y^7) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

private theorem small (x u : Nat) : neg x (x+u) ≤ pos x (x+u) := by
  have eq : pos x (x+u) = neg x (x+u) +
      (72937501*x^7 + 235246997*x^6*u + 716676311*x^5*u^2 + 741424135*x^4*u^3 +
       275090835*x^3*u^4 + 29473371*x^2*u^5 + 2408697*x*u^6 + 968841*u^7) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

theorem scalar (a b : Nat) :
    let s := 10*a+3*b
    let t := 10*a+9*b
    let r := s+10*b
    let w := t+10*b
    80*a*(s^2*t^2+5*b*s*t^2+50*b*t*s^2)*r*w +
      200*b*(s^2*t^2*r*w+15*b^2*s*t^2*w+450*b^2*s^2*t*r) ≤
    (200*a+99*b)*(s^2*t^2+15*b^2*t^2+450*b^2*s^2)*r*w := by
  intro s t r w
  have p : neg a b ≤ pos a b := by
    rcases Nat.le_total a b with h | h
    · simpa only [Nat.add_sub_of_le h] using small a (b-a)
    · simpa only [Nat.sub_add_cancel h] using large (a-b) b
  have eq : (200*a+99*b)*(s^2*t^2+15*b^2*t^2+450*b^2*s^2)*r*w + 2*neg a b =
      80*a*(s^2*t^2+5*b*s*t^2+50*b*t*s^2)*r*w +
      200*b*(s^2*t^2*r*w+15*b^2*s*t^2*w+450*b^2*s^2*t*r) + 2*pos a b := by
    unfold neg pos
    dsimp [w,r,t,s]
    grind
  omega

end Erdos1206.PrefixTree.Drift
