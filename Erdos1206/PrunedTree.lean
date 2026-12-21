import Erdos1206.PrefixTree

/-!
Select any sublist of proper children at every size. The path estimate
charges omitted vertices at unit cost and the remaining interactions
relative to the capacity of the selected children alone.
-/
namespace Erdos1206.PrefixTree
open Collisions RowExcess Half
noncomputable section

/-- Pruning may depend on the whole instance at each node size. -/
def Pruning (S : Nat → List Nat) := ∀ n, (S n).Sublist (children n)

def retained (S : Nat → List Nat) (n : Nat) := (S n).map (block n)
def mass (S : Nat → List Nat) (f : Nat → Nat) (n : Nat) := sum (S n) (fun d => f (n/d))
def missing (S : Nat → List Nat) (n : Nat) := n - mass S id n

variable {N t : Nat} {S : Nat → List Nat}

theorem mass_le (h : Pruning S) (f : Nat → Nat) (n : Nat) :
    mass S f n ≤ subtotal f n := by
  suffices ∀ {L M : List Nat}, L.Sublist M →
      sum L (fun d => f (n/d)) ≤ sum M (fun d => f (n/d)) from this (h n)
  intro L M s
  induction s with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (Nat.le_add_left _ (f (n/a)))
  | cons_cons a _ ih => exact Nat.add_le_add_left ih (f (n/a))

theorem retained_spec (h : Pruning S) (n : Nat) :
    (retained S n).flatten.Nodup ∧ (retained S n).flatten ⊆ List.range' 1 n ∧
    (retained S n).flatten.length = mass S id n := by
  have flat {L M : List (List Nat)} (s : L.Sublist M) : L.flatten.Sublist M.flatten := by
    induction s with
    | slnil => exact .slnil
    | cons a _ ih =>
      rw [List.flatten_cons]
      exact (List.nil_sublist (l := a)).append ih
    | cons_cons a _ ih =>
      rw [List.flatten_cons,List.flatten_cons]
      exact (List.Sublist.refl a).append ih
  have sub : (retained S n).flatten.Sublist (blocks n).flatten := flat ((h n).map _)
  have ⟨nd,r,_⟩ := union_spec n
  exact ⟨nd.sublist sub,fun _ m => r (sub.subset m),by
    simp [retained,mass,sum,List.length_flatten,Function.comp_def,block]⟩

/-- The factor left in x after cancellation of any divisor shared
with an outside point exceeds the length of the copy. -/
theorem Node.large_quotient (a : Node N t) {x y d : Nat} (px : 0 < x)
    (tx : t ∣ x) (out : ¬t ∣ y) (dx : d ∣ x) (dy : d ∣ y) :
    N/t < x/d := by
  apply Nat.lt_of_not_ge
  intro sm
  have p := Nat.div_pos (Nat.le_of_dvd px dx) (Nat.pos_of_dvd_of_pos dx px)
  have td : t ∣ d := (a.rough _ p sm).dvd_of_dvd_mul_right
    (by rw [Nat.mul_div_cancel' dx]; exact tx)
  exact out (Nat.dvd_trans td dy)

theorem Node.large_ratio (a : Node N t) {x y : Nat} (px : 0 < x)
    (tx : t ∣ x) (out : ¬t ∣ y) : N/t < x / Nat.gcd x y :=
  a.large_quotient px tx out (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- If x in a node is on a row leaving the node, even the primitive
entry corresponding to x exceeds the length of the node. -/
theorem Node.large_entry (a : Node N t) {q : Quad} (g : Good N q)
    {z : Nat} (hz : z ∈ support q) (out : ¬t ∣ z) {x : Nat}
    (hx : x ∈ support q) (dx : t ∣ x) :
    N/t < x / Rotation.gcd q ∧ x / Rotation.gcd q ≤ q.b / Rotation.gcd q := by
  let m := Rotation.gcd q
  have dv (y) (hy : y ∈ support q) : m ∣ y := by
    simp only [support,List.mem_cons,List.not_mem_nil,or_false] at hy
    have d := Nat.dvd_refl m
    unfold m Rotation.gcd at d
    simp only [Nat.dvd_gcd_iff] at d
    rcases hy with rfl|rfl|rfl|rfl
    · exact d.1.1
    · exact d.1.2
    · exact d.2.1
    · exact d.2.2
  have bounds : 0 < x ∧ x ≤ q.b := by
    simp [support] at hx
    unfold Good at g
    omega
  exact ⟨a.large_quotient bounds.1 dx out (dv x hx) (dv z hz),Nat.div_le_div_right bounds.2⟩

private theorem prune_step {n D K a b u w : Nat} (p : 0 < a)
    (base : D*n ≤ D*K*b+u) (pay : D*n*(b-a) ≤ b*w) :
    D*n ≤ D*K*a+(w+u) := by
  by_cases le : a ≤ b
  · exact path_step p le base pay
  · exact Nat.le_trans base (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left _ _))

/-- The extra term for omitted children does not get divided by f or
by the selected capacity. Empty selections are allowed. -/
theorem pruned_path (h : Pruning S) (f w u : Nat → Nat) {K D : Nat}
    (pos : ∀ n, 0 < n → 0 < f n)
    (pay : ∀ n, K ≤ n → n ≤ N →
      D*n*(mass S f n - f n) ≤ mass S f n*w n ∧ D*missing S n + w n ≤ u n)
    (p : 0 < N) : D*N ≤ D*K*f N + total u N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases large : K ≤ N
    · have step : D*mass S id N ≤ D*K*mass S f N + mass S (total u) N := by
        unfold mass
        rw [← Half.mul,← Half.mul,← Half.add]
        apply Half.mono
        intro d hd
        have a := mem_children.mp ((h N).subset hd)
        exact ih _ (Nat.div_lt_self p a.2.1) (fun n g b =>
          pay n g (Nat.le_trans b (Nat.div_le_self _ _))) (Nat.div_pos a.1.bound a.1.pos)
      have v : mass S id N ≤ N := Nat.le_trans (mass_le h id N) (volume_le N)
      have eq := congrArg (D*·) (Nat.sub_add_cancel v)
      rw [Nat.mul_add] at eq
      have m := mass_le h (total u) N
      have base : D*N ≤ D*K*mass S f N + (D*missing S N + subtotal (total u) N) := by
        unfold missing
        omega
      obtain ⟨cost,ok⟩ := pay N large (Nat.le_refl _)
      have := prune_step (pos N p) base cost
      rw [split _ p]
      omega
    · have a := Nat.mul_le_mul_left D (Nat.le_trans (by omega : N ≤ K)
        (Nat.le_mul_of_pos_right K (pos N p)))
      rw [← Nat.mul_assoc] at a
      exact Nat.le_trans a (Nat.le_add_right _ _)

end
end Erdos1206.PrefixTree
