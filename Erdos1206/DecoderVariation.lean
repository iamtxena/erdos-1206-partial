import Erdos1206.Decoder

/-! A rational threshold 1 - c/k. The discrepancy is the absolute
difference between k times the predicted blank mass and c times its
counterpart on the smaller sample. This controls changing the weight
of an exchange from 1/Z(S) to (c/k)/Z(S-x). -/
namespace Erdos1206.Half
noncomputable section
open Classical Partition
variable {α : Type} [DecidableEq α] {V S : List α} {x : α}
  {F : List (List α)} {C : List α → List α}

def missed (V : List α) (F : List (List α)) (C : List α → List α) (x : α) (S : List α) :=
  cost V F S * mass 1 1 (S.erase x) (mark C F x)

def gap (k c : Nat) (V : List α) (F : List (List α)) (C : List α → List α)
    (x : α) (S : List α) :=
  let a := k * missed V F C x S
  let b := c * predicted V F C x (S.erase x)
  (a-b)+(b-a)

def variation (k c : Nat) (V : List α) (F : List (List α)) (C : List α → List α) (j : Nat) :=
  sum V (fun x => sum (slices V j) (fun S => if x ∈ S then gap k c V F C x S else 0))

def overage (k c : Nat) (V : List α) (F : List (List α)) (j : Nat) :=
  sum V (fun x => sum (slices V j) (fun S =>
    if x ∈ S then cost V F S * (c*Z 1 1 S F - k*Z 1 1 (S.erase x) F) else 0))

theorem gap_step (x : α) (le : S.length ≤ V.length)
    (ok : free F []) (C : List α → List α) (k c : Nat) :
    c * predicted V F C x (S.erase x) - k * missed V F C x S ≤
      cost V F S * (c*Z 1 1 S F - k*Z 1 1 (S.erase x) F) := by
  let t := Z 1 1 (S.erase x) F
  let b := mass 1 1 (S.erase x) (mark C F x)
  have p : 0 < t := subsets_lower (B := []) (by simp) (by simp) ok
  have bt : b ≤ t := mass_mono _ _ _ (fun _ h => h.1)
  have dvd := divides_denominator le ok
  have d := divides_denominator (Nat.le_trans (List.erase_sublist (a := x)).length_le le) ok
  have eq : cost V F (S.erase x)*t = cost V F S*Z 1 1 S F := by
    unfold cost t; rw [Nat.div_mul_cancel d,Nat.div_mul_cancel dvd]
  apply Nat.le_of_mul_le_mul_right _ p
  have r := Nat.mul_le_mul_left (cost V F S * (c*Z 1 1 S F - k*t)) bt
  refine Nat.le_trans ?_ r
  change (c*(cost V F (S.erase x)*b) - k*(cost V F S*b))*t ≤ _
  rw [Nat.sub_mul,Nat.mul_sub,Nat.sub_mul]
  have u := congrArg (fun z => c*z*b) eq
  grind

/-- Setting t = 0 recovers the decoder inequality for all thresholds.
Setting t = 1 pays also for absolute variation. -/
theorem stable_decoder (nd : V.Nodup) (ok : free F []) (cov : ∀ A : List α, free F A → A ⊆ C A)
    (k c j t : Nat) (small : t ≤ 1) :
    c * outsideCount V F C j + k * mean V F (j+1) + t * variation k c V F C (j+1) ≤
      k * inside V F C (j+1) + (1+t) * overage k c V F (j+1) := by
  rw [← sum_root nd]
  unfold outsideCount inside overage variation root
  rw [← mul,← mul,← mul,← mul,← mul,← add,← add,← add]
  apply mono
  intro x hx
  rw [← delete nd hx j (predicted V F C x),← mul,← mul,← mul,← mul,← mul,← add,← add,← add]
  apply mono
  intro S hs
  by_cases h : x ∈ S
  · have s := sublist_sets (Swap.mem_slice.mp hs).1
    have ns := s.nodup nd
    have u := gap_step x s.length_le ok C k c
    have a : predicted V F C x S = missed V F C x S + cost V F S * hit 1 1 S F [x] := by
      unfold predicted missed
      rw [← split_mark ns x cov,Nat.mul_add]
    simp only [h,↓reduceIte,gap,a,Nat.mul_add k]
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> omega
  · simp [h]

theorem overage_eq (nd : V.Nodup) (F : List (List α)) (j : Nat) :
    overage 30 16 V F j = surplus V F j := by
  apply congr_sum
  intro x _
  apply congr_sum
  intro S hs
  by_cases h : x ∈ S
  · have ns := (sublist_sets (Swap.mem_slice.mp hs).1).nodup nd
    have := erase_count ns h F
    simp only [h,↓reduceIte,excess]
    congr 1; omega
  · simp [h]

theorem variation_bound (nd : V.Nodup) (ok : free F []) (cov : ∀ A : List α, free F A → A ⊆ C A)
    (j : Nat) :
    16 * outsideCount V F C j + 30 * mean V F (j+1) + variation 30 16 V F C (j+1) ≤
      30 * inside V F C (j+1) + 2 * denominator V.length * sum (slices V (j+1)) (passes F) := by
  have h := stable_decoder nd ok cov 30 16 j 1 (Nat.le_refl _)
  rw [overage_eq nd,Nat.one_mul] at h
  rw [Nat.mul_assoc 2]
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ (surplus_le nd ok _)) _)

/-- A tag may depend on the independent set and on every sample bit
except the tagged bit. Arguments are x, S without x, and A. -/
abbrev Tag (α : Type) := α → List α → List α → Nat

def tagged (F : List (List α)) (H : Tag α) (x : α) (T : List α) :=
  total T (fun A => if free F A then H x T A else 0)

def taggedBlank (V : List α) (F : List (List α)) (H : Tag α) (j : Nat) :=
  sum V (fun x => sum (slices V j) (fun S => if x ∈ S then cost V F S *
    total S (fun A => if x ∉ A ∧ free F A then H x (S.erase x) A else 0) else 0))

def taggedOut (V : List α) (F : List (List α)) (H : Tag α) (j : Nat) :=
  sum V (fun x => sum (slices V j) (fun S =>
    if x ∈ S then 0 else cost V F S * tagged F H x S))

theorem tagged_erase (nd : S.Nodup) (F : List (List α)) (H : Tag α) (x : α) :
    total S (fun A => if x ∉ A ∧ free F A then H x (S.erase x) A else 0) =
      tagged F H x (S.erase x) := by
  rw [tagged,restrict_total nd List.erase_sublist]
  have e (A : List α) (s : A.Sublist S) : A ⊆ S.erase x ↔ x ∉ A := by
    exact ⟨fun h a => nd.not_mem_erase (h a),fun h y hy =>
      nd.mem_erase_iff.mpr ⟨fun u => h (u ▸ hy),s.subset hy⟩⟩
  apply Nat.le_antisymm <;> apply total_le <;> intro A s <;>
    by_cases h : x ∈ A <;> simp [e A s,h]

theorem tagged_delete (nd : V.Nodup) (F : List (List α)) (H : Tag α) (j : Nat) :
    taggedOut V F H j = sum V (fun x => sum (slices V (j+1)) (fun S =>
      if x ∈ S then cost V F (S.erase x) * tagged F H x (S.erase x) else 0)) := by
  apply congr_sum
  intro x hx
  exact (delete nd hx j (fun T => cost V F T * tagged F H x T)).symm

theorem blank_le_out (nd : V.Nodup) (ok : free F []) (H : Tag α) (j : Nat) :
    taggedBlank V F H (j+1) ≤ taggedOut V F H j := by
  rw [tagged_delete nd]
  apply mono
  intro x _
  apply mono
  intro S hs
  have s := sublist_sets (Swap.mem_slice.mp hs).1
  by_cases h : x ∈ S
  · simp only [h,↓reduceIte,tagged_erase (s.nodup nd)]
    have d := divides_denominator (Nat.le_trans (List.erase_sublist (a := x)).length_le s.length_le) ok
    have le := erase_count (s.nodup nd) h F
    exact Nat.mul_le_mul_right _ (Swap.inv_mono d (divides_denominator s.length_le ok)
      (subsets_lower (B := []) (by simp) (by simp) ok) (by omega))
  · simp [h]

theorem tagged_decoder (nd : V.Nodup) (ok : free F []) {H : Tag α} {L : Nat}
    (cap : ∀ x T A, H x T A ≤ L) (j k c : Nat) :
    c * taggedOut V F H j ≤ k * taggedBlank V F H (j+1) + L * overage k c V F (j+1) := by
  rw [tagged_delete nd]
  unfold taggedBlank overage
  rw [← mul,← mul,← mul,← add]
  apply mono
  intro x _
  rw [← mul,← mul,← mul,← add]
  apply mono
  intro S hs
  have s := sublist_sets (Swap.mem_slice.mp hs).1
  by_cases h : x ∈ S
  · simp only [h,↓reduceIte,tagged_erase (s.nodup nd)]
    let t := Z 1 1 (S.erase x) F
    let B := tagged F H x (S.erase x)
    have p : 0 < t := subsets_lower (B := []) (by simp) (by simp) ok
    have bt : B ≤ L*t := by
      unfold B tagged t Z
      rw [← total_event,← total_mul]
      apply total_le
      intro A _
      by_cases fr : free F A <;> simp [fr,cap]
    have dvd := divides_denominator s.length_le ok
    have d := divides_denominator (Nat.le_trans (List.erase_sublist (a := x)).length_le s.length_le) ok
    have eq : cost V F (S.erase x)*t = cost V F S*Z 1 1 S F := by
      unfold cost t; rw [Nat.div_mul_cancel d,Nat.div_mul_cancel dvd]
    apply Nat.le_of_mul_le_mul_right _ p
    have u := congrArg (fun z => c*z*B) eq
    have r := Nat.mul_le_mul_left (cost V F S * (c*Z 1 1 S F - k*t)) bt
    have l := Nat.mul_le_mul_right (cost V F S * B)
      (show c*Z 1 1 S F ≤ k*t + (c*Z 1 1 S F-k*t) by omega)
    change c*(cost V F (S.erase x)*B)*t ≤ (k*(cost V F S*B)+L*(cost V F S*(c*Z 1 1 S F-k*t)))*t
    grind
  · simp [h]

end
end Erdos1206.Half
