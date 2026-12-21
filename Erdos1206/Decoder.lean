import Erdos1206.Half

/-!
Count membership in a predicted superset C(A), first among sampled
vertices and then among omitted vertices after one deletion. C may be
any function of A alone. The discrepancy controls the strict 7/15 test.
-/
namespace Erdos1206.Half
noncomputable section
open Classical Partition
variable {α : Type} [DecidableEq α] {V S : List α} {x : α}
  {F : List (List α)} {C : List α → List α}

def mark (C : List α → List α) (F : List (List α)) (x : α) (A : List α) :=
  free F A ∧ x ∈ C A

def predicted (V : List α) (F : List (List α)) (C : List α → List α)
    (x : α) (S : List α) :=
  cost V F S * mass 1 1 S (mark C F x)

private theorem absent (nd : S.Nodup) (x : α) (g : Event α) :
    mass 1 1 (S.erase x) g = mass 1 1 S (fun A => x ∉ A ∧ g A) := by
  rw [← total_event,← total_event,restrict_total nd List.erase_sublist]
  have e (A : List α) (s : A.Sublist S) : A ⊆ S.erase x ↔ x ∉ A := by
    exact ⟨fun h a => nd.not_mem_erase (h a),fun h y hy =>
      nd.mem_erase_iff.mpr ⟨fun u => h (u ▸ hy),s.subset hy⟩⟩
  apply Nat.le_antisymm <;> apply total_le <;> intro A s <;>
    by_cases h : x ∈ A <;> simp [e A s,h]

theorem split_mark (nd : S.Nodup) (x : α)
    (cov : ∀ A : List α, free F A → A ⊆ C A) :
    mass 1 1 (S.erase x) (mark C F x) + hit 1 1 S F [x] =
      mass 1 1 S (mark C F x) := by
  have e : (fun A => x ∈ A ∧ mark C F x A) =
      fun A => [x] ⊆ A ∧ free F A := by
    funext A; apply propext
    simp only [List.cons_subset,List.nil_subset,and_true,mark]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,cov A h.2 h.1⟩⟩
  have h := split 1 1 S (mark C F x) (fun A => x ∈ A)
  rw [e] at h
  rw [absent nd]
  exact h

private theorem numeric {b t z h w u : Nat} (add : t+h = z) (le : b ≤ t)
    (p : 0 < t) (eq : u*t = w*z) :
    16*(u*b) + 30*(w*h) ≤ 30*(w*(b+h)) + w*(2*(15*h-7*z)) := by
  have bound : 16*z ≤ 30*t + 2*(15*h-7*z) := by omega
  have a := Nat.mul_le_mul_right b (Nat.mul_le_mul_left w bound)
  have c := Nat.mul_le_mul_left (w*(2*(15*h-7*z))) le
  apply Nat.le_of_mul_le_mul_right _ p
  have r := congrArg (fun n => 16*n*b) eq
  grind

theorem predicted_step (nd : S.Nodup) (le : S.length ≤ V.length) (hx : x ∈ S)
    (ok : free F []) (cov : ∀ A : List α, free F A → A ⊆ C A) :
    16 * predicted V F C x (S.erase x) + 30 * (cost V F S * hit 1 1 S F [x]) ≤
      30 * predicted V F C x S + cost V F S * excess S F x := by
  have dvd := divides_denominator le ok
  have d := divides_denominator (Nat.le_trans (List.erase_sublist (a := x)).length_le le) ok
  unfold predicted cost excess
  rw [← split_mark nd x cov]
  refine numeric (erase_count nd hx F) (mass_mono _ _ _ (fun _ h => h.1)) ?_ ?_
  · exact subsets_lower (B := []) (by simp) (by simp) ok
  · rw [Nat.div_mul_cancel d,Nat.div_mul_cancel dvd]

private theorem delete_sets (nd : V.Nodup) (hx : x ∈ V) (f : List α → Nat) :
    sum (sets V) (fun S => if x ∈ S then f (S.erase x) else 0) =
      sum (sets V) (fun S => if x ∈ S then 0 else f S) := by
  induction V generalizing f with
  | nil => simp at hx
  | cons y V ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp nd
    have split (g : List α → Nat) :
        sum (sets (y::V)) g = sum (sets V) g + sum (sets V) (fun A => g (y::A)) := by
      simp only [sum,sets,List.map_append,List.map_map,List.sum_append,Function.comp_def]
    rw [split,split]
    by_cases e : y = x
    · subst y
      have no (S) (hs : S ∈ sets V) : x ∉ S := fun h => out ((sets_valid n hs).2 h)
      rw [Nat.add_comm]
      congr 1 <;> apply congr_sum <;> intro S hs <;> simp [no S hs]
    have h := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
    rw [ih n h]
    simp only [List.mem_cons,Ne.symm e,false_or,List.erase_cons_tail (show ¬(y == x) = true by simpa using e)]
    rw [ih n h (fun A => f (y::A))]

theorem delete (nd : V.Nodup) (hx : x ∈ V) (j : Nat) (f : List α → Nat) :
    sum (slices V (j+1)) (fun S => if x ∈ S then f (S.erase x) else 0) =
      sum (slices V j) (fun S => if x ∈ S then 0 else f S) := by
  have e (a) : slices V a = (sets V).filter fun S => decide (S.length = a) := by
    simp [slices,Swap.slice,Away]
  rw [e,e,filter_sum,filter_sum]
  refine Eq.trans ?_ (Eq.trans (delete_sets nd hx
    (fun S => if S.length = j then f S else 0)) ?_)
  · apply congr_sum
    intro S _
    by_cases h : x ∈ S
    · have l := List.length_pos_of_mem h
      have m : (S.erase x).length = j ↔ S.length = j+1 := by
        rw [List.length_erase_of_mem h]; omega
      simp only [h,m,↓reduceIte]
    · simp [h]
  · apply congr_sum
    intro S _
    by_cases h : x ∈ S <;> simp [h]

def inside (V : List α) (F : List (List α)) (C : List α → List α) (j : Nat) :=
  sum V (fun x => sum (slices V j) (fun S => if x ∈ S then predicted V F C x S else 0))

def outsideCount (V : List α) (F : List (List α)) (C : List α → List α) (j : Nat) :=
  sum V (fun x => sum (slices V j) (fun S => if x ∈ S then 0 else predicted V F C x S))

def surplus (V : List α) (F : List (List α)) (j : Nat) :=
  sum V (fun x => sum (slices V j)
    (fun S => if x ∈ S then cost V F S * excess S F x else 0))

/-- After division by (j+1) times normal V (j+1), the four terms
use respectively a uniform omitted point at size j, occupation at
size j+1, a uniform sampled point at size j+1, and the margin score
at size j+1. The two samples use the same decoder. -/
theorem decoder (nd : V.Nodup) (ok : free F []) (cov : ∀ A : List α, free F A → A ⊆ C A)
    (j : Nat) :
    16 * outsideCount V F C j + 30 * mean V F (j+1) ≤
      30 * inside V F C (j+1) + surplus V F (j+1) := by
  rw [← sum_root nd]
  unfold outsideCount inside surplus root
  rw [← mul,← mul,← mul,← add,← add]
  apply mono
  intro x hx
  rw [← delete nd hx j (predicted V F C x),← mul,← mul,← mul,← add,← add]
  apply mono
  intro S hs
  by_cases h : x ∈ S
  · have s := sublist_sets (Swap.mem_slice.mp hs).1
    simp only [h,↓reduceIte]
    exact predicted_step (s.nodup nd) s.length_le h ok cov
  · simp [h]

theorem surplus_le (nd : V.Nodup) (ok : free F []) (j : Nat) :
    surplus V F j ≤ denominator V.length * sum (slices V j) (passes F) := by
  unfold surplus
  rw [transpose,← mul]
  apply mono
  intro S hs
  have s := sublist_sets (Swap.mem_slice.mp hs).1
  have p := (List.perm_ext_iff_of_nodup (nd.filter (fun x => decide (x ∈ S)))
    (s.nodup nd)).mpr (by intro x; simp; exact fun h => s.subset h)
  rw [← filter_sum V (fun x => x ∈ S) (fun x => cost V F S * excess S F x),mul]
  have e : sum (V.filter (fun x => decide (x ∈ S))) (excess S F) =
      (S.map (excess S F)).sum := (p.map _).sum_nat
  rw [e]
  have b := Nat.mul_le_mul_left (cost V F S) (passes_pay (s.nodup nd) F)
  rw [← Nat.mul_assoc,cost_Z nd ok hs] at b
  exact b

end
end Erdos1206.Half
