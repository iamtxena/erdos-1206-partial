import Erdos1206.Pressure
import Erdos1206.Polarization

/-! Average over restrictions by successively deleting a uniform vertex.
The total is unnormalized, so every deletion order has weight one.
Integer precision D is eliminated at the end. -/
namespace Erdos1206.Partition
noncomputable section
open Classical Polarization

variable {α : Type}

def orders : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*orders n

theorem orders_pos (n : Nat) : 0 < orders n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- Sum of scores over the nonempty suffixes, summed over all
permutations. At each step all choices of the next deleted point
have the same multiplicity. -/
def chain [DecidableEq α] (s : List α → Nat) (V : List α) : Nat :=
  match V with
  | [] => 0
  | x::T =>
    orders (x::T).length * s (x::T) +
    ((x::T).attach.map fun y => chain s ((x::T).erase y.val)).sum
termination_by V.length
decreasing_by
  rw [List.length_erase_of_mem y.property]
  simp

private theorem tangent_sum (a : Nat) (f : α → Nat) (V : List α) :
    80*(V.map f).sum*a^79 ≤ (V.map (fun x => f x ^ 80)).sum + 79*V.length*a^80 := by
  induction V with
  | nil => simp
  | cons x V ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons]
    have h : 80*f x*a^79 ≤ f x ^ 80 + 79*a^80 := tangent 79 a (f x)
    grind

variable [DecidableEq α] {V : List α} {F : List (List α)} {s : List α → Nat}
  {W : Nat}

theorem power_step (nd : V.Nodup) (pz : 0 < Z 1 1 V F)
    (pay : W*(V.map (excess V F)).sum ≤ Z 1 1 V F * s V) (D : Nat) :
    W*V.length*(V.length+1)*(rate D F V)^80 ≤
      W*(V.length-1)*(V.map (fun x => (rate D F (V.erase x))^80)).sum + 2*s V*D^80 := by
  cases V with
  | nil => simp
  | cons x V =>
    let U := x::V
    have r := Nat.mul_le_mul_right (2*(rate D F U)^79) (rate_step nd pz pay D)
    have t := Nat.mul_le_mul_left (W*(U.length-1)) (tangent_sum (rate D F U)
      (fun x => rate D F (U.erase x)) U)
    have h := Nat.mul_le_mul_left (2*s U*D) (Nat.pow_le_pow_left (rate_le D F U) 79)
    unfold U at *
    simp only [List.length_cons,Nat.add_sub_cancel] at *
    rw [show 80 = 79+1 from rfl, Nat.pow_succ (rate _ _ (x::V)) 79,Nat.pow_succ D 79]
    rw [Nat.pow_succ (rate _ _ (x::V)) 79] at t
    grind

theorem chain_cons (x : α) (T : List α) (s : List α → Nat) :
    chain s (x::T) = orders (x::T).length*s (x::T) +
      ((x::T).map fun y => chain s ((x::T).erase y)).sum := by
  rw [chain]
  simp

omit [DecidableEq α] in
private theorem sum_bound (V : List α) (a b : Nat) (f g : α → Nat)
    (h : ∀ x ∈ V, a*f x ≤ b*g x) :
    a*(V.map f).sum ≤ b*(V.map g).sum := by
  induction V with
  | nil => simp
  | cons x V ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

/-- The factor n(n+1) corresponds to sampling a restriction of size j
with probability 2j/(n(n+1)). -/
theorem chain_power (nd : V.Nodup) (ok : free F [])
    (pay : ∀ S : List α, S.Nodup → S ⊆ V → W*(S.map (excess S F)).sum ≤ Z 1 1 S F * s S)
    (D : Nat) :
    W*orders V.length*V.length*(V.length+1)*(rate D F V)^80 ≤
      2*D^80 * chain s V := by
  induction V using (measure List.length).wf.induction with
  | h V ih =>
    cases V with
    | nil => simp
    | cons x T =>
      let U := x::T
      have l (y) (hy : y ∈ U) :
          W*orders T.length*T.length*(T.length+1)*(rate D F (U.erase y))^80 ≤
          2*D^80 * chain s (U.erase y) := by
        have len : (U.erase y).length = T.length := by
          rw [List.length_erase_of_mem hy]; simp [U]
        have small : (U.erase y).length < U.length := by rw [len]; simp [U]
        have r := ih (U.erase y) small (nd.erase y)
          (fun S ns ss => pay S ns (List.Subset.trans ss List.erase_subset))
        rw [len] at r
        exact r
      have b := sum_bound U _ _ _ _ l
      have pz : 0 < Z 1 1 U F := subsets_lower (B := []) (by simp) (by simp) ok
      have r := Nat.mul_le_mul_left (orders U.length) (power_step nd pz
        (pay _ nd (List.Subset.refl _)) D)
      rw [chain_cons]
      unfold U at *
      simp only [List.length_cons,Nat.add_sub_cancel,orders] at r b ⊢
      grind

end
end Erdos1206.Partition

namespace Erdos1206.Partition
noncomputable section
open Classical Polarization

/-- Eliminate an additive error c in the lower bound for arbitrarily
precise rates. One explicit choice of scale suffices. -/
private theorem remove_error {a b c f : Nat}
    (scale : ∀ X : Nat, ∃ r : Nat, f*X ≤ r+c ∧ a*r^80 ≤ b*X^80) :
    a*f^80 ≤ b := by
  obtain ⟨X,hX⟩ : ∃ X : Nat, X = a*80*c*f^79+1 := ⟨_,rfl⟩
  have pos : 0 < X := by omega
  obtain ⟨r,h,u⟩ := scale X
  have t : 80*r*(f*X)^79 ≤ r^80 + 79*(f*X)^80 := tangent 79 (f*X) r
  have l := Nat.mul_le_mul_right ((f*X)^79) (Nat.mul_le_mul_left 80 h)
  have e : (f*X)^80 ≤ r^80 + 80*c*(f*X)^79 := by
    rw [Nat.pow_succ (f*X) 79] at t ⊢
    grind
  have m := Nat.mul_le_mul_left a e
  rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_succ X 79] at m
  rw [Nat.pow_succ X 79] at u
  have g : a*f^80*X ≤ b*X + a*80*c*f^79 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 79) (pos))
    grind
  apply Nat.le_of_not_gt
  intro gt
  have v := Nat.mul_le_mul_right X gt
  rw [Nat.succ_mul] at v
  rw [hX] at g v
  omega

variable {α : Type} [DecidableEq α] {V B : List α} {F : List (List α)}
  {s : List α → Nat} {W : Nat}

/-- For any independent B and any admissible score, the expected
normalized score is at least (|B|/|V|)^80. No logarithms or limits. -/
theorem restriction_lower (nd : V.Nodup) (nb : B.Nodup) (sub : B ⊆ V) (ok : free F B)
    (pay : ∀ S : List α, S.Nodup → S ⊆ V → W*(S.map (excess S F)).sum ≤ Z 1 1 S F * s S) :
    W*orders V.length*V.length*(V.length+1)*B.length^80 ≤
      2*chain s V * V.length^80 := by
  by_cases emp : V.length = 0
  · simp [emp]
  have n := Nat.pos_of_ne_zero emp
  refine remove_error (c := 80*V.length+1) (fun X => ?_)
  refine ⟨rate (V.length*X) F V,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ n
    rw [← Nat.add_assoc,Nat.mul_left_comm]
    exact rate_lower nb sub ok _ n
  · have r := chain_power nd (free_down F (List.nil_subset _) ok) pay (V.length*X)
    rw [Nat.mul_pow] at r
    exact Nat.le_trans r (Nat.le_of_eq (by ac_rfl))

theorem chain_upper {bound : Nat}
    (nd : V.Nodup) (le : ∀ S : List α, S.Nodup → S ⊆ V → s S ≤ bound) :
    chain s V ≤ orders V.length * V.length * bound := by
  induction V using (measure List.length).wf.induction with
  | h V ih =>
    cases V with
    | nil => simp [chain]
    | cons x T =>
      let U := x::T
      have l (y) (hy : y ∈ U) :
          chain s (U.erase y) ≤ orders T.length*T.length*bound := by
        have len : (U.erase y).length = T.length := by
          rw [List.length_erase_of_mem hy]; simp [U]
        have small : (U.erase y).length < U.length := by rw [len]; simp [U]
        have r := ih (U.erase y) small (nd.erase y)
          (fun S ns ss => le S ns (List.Subset.trans ss List.erase_subset))
        rw [len] at r
        exact r
      have b := MinimalCover.Mixture.sum_le_sum U _ _ l
      have const (c : Nat) (L : List α) : (L.map fun _ => c).sum = L.length*c := by
        induction L with
        | nil => simp
        | cons a L ih => simp only [ih,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [const] at b
      have h := Nat.mul_le_mul_left (orders U.length) (le U nd (List.Subset.refl _))
      rw [chain_cons]
      unfold U at *
      simp only [List.length_cons,orders] at b h ⊢
      grind

/-- Count vertices above the strict marginal threshold. -/
def passes (F : List (List α)) (V : List α) :=
  (V.filter fun x => decide (7*Z 1 1 V F < 15*hit 1 1 V F [x])).length

omit [DecidableEq α] in
theorem passes_pay (nd : V.Nodup) (F : List (List α)) :
    (V.map (excess V F)).sum ≤ Z 1 1 V F * passes F V := by
  let p := fun x => decide (7*Z 1 1 V F < 15*hit 1 1 V F [x])
  suffices ∀ L : List α, L ⊆ V →
      (L.map (excess V F)).sum ≤ Z 1 1 V F * (L.filter p).length from this _ (List.Subset.refl _)
  intro L sub
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,sub⟩ := List.cons_subset.mp sub
    specialize ih sub
    have half : 2*hit 1 1 V F [x] ≤ Z 1 1 V F := by
      simpa using upper 1 1 nd (e := [x]) (by simp) (by simp [hx]) F
    simp only [List.map_cons,List.sum_cons,List.filter_cons,excess]
    split
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · rename_i h
      simp [p] at h
      omega

end
end Erdos1206.Partition
