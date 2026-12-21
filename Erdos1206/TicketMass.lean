import Erdos1206.LogTickets

namespace Erdos1206.LogTickets
open DivisorSampling Density

variable {N M X Y H d : Nat} {D : List Nat}

theorem cons_mass (V W : List Nat) (d : Nat) :
    mass V (d::W) = (DivisorSampling.multiples V d).length + mass V W := by
  induction V with
  | nil => simp [mass,DivisorSampling.multiples]
  | cons n V ih =>
    unfold mass DivisorSampling.multiples hits at *
    by_cases h : d ∣ n <;> simp [h] at ih ⊢ <;> omega

theorem floor_eq (X : Nat) (hd : 0 < d) :
    (DivisorSampling.multiples (List.range' 1 X) d).length = X/d := by
  apply Nat.le_antisymm _ (multiples_lower X d hd)
  let L := (List.range' 1 (X/d)).map (d * ·)
  have sub : DivisorSampling.multiples (List.range' 1 X) d ⊆ L := by
    intro x h
    obtain ⟨hx,h⟩ := List.mem_filter.mp h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    have := List.mem_range'_1.mp hx
    have hi := Nat.pos_of_mul_pos_left this.1
    have hle : i ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
    exact List.mem_map.mpr ⟨_,List.mem_range'_1.mpr (by omega : 1 ≤ i ∧ i < 1+X/d),rfl⟩
  have nd : (DivisorSampling.multiples (List.range' 1 X) d).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range'
  simpa [L] using nd.length_le_of_subset sub

theorem total (X : Nat) (hd : ∀ d ∈ D, 0 < d) :
    mass (List.range' 1 X) D = weight X D := by
  induction D with
  | nil =>
    suffices ∀ V, mass V [] = 0 from this _
    intro V
    induction V <;> simp [mass,hits] at * <;> assumption
  | cons d D ih =>
    rw [cons_mass,floor_eq X (hd d (.head _)),ih (fun t ht => hd _ (List.mem_cons_of_mem _ ht))]
    rfl

theorem mass_upper {V : List Nat} (hh : ∀ x ∈ V, hits D x ≤ H) :
    mass V D ≤ V.length * H := by
  induction V with
  | nil => simp [mass]
  | cons x V ih =>
    rw [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun t ht => hh t (List.mem_cons_of_mem _ ht))) (hh _ (.head _))

theorem mass_lower {V : List Nat} (hh : ∀ x ∈ V, H ≤ hits D x) :
    V.length * H ≤ mass V D := by
  induction V with
  | nil => simp [mass]
  | cons x V ih =>
    rw [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (hh _ (.head _)) (ih (fun t ht => hh t (List.mem_cons_of_mem _ ht)))

/-- The factor 2 accounts for rounding a positive quotient down. -/
theorem rescale (h : ∀ d ∈ D, d ≤ Y) (X : Nat) :
    Y * weight X D ≤ 2*X * weight Y D := by
  induction D with
  | nil => simp [weight]
  | cons d D ih =>
    have f : Y*(X/d) ≤ 2*X*(Y/d) := by
      by_cases hz : d = 0
      · simp [hz]
      have hd : 0 < d := by omega
      have hy : 1 ≤ Y/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using h d (.head _))
      have hu := Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ Y hd))
        (Nat.mul_le_mul_left d (show Y/d+1 ≤ 2*(Y/d) by omega))
      have hv := Nat.mul_le_mul_right (X/d) hu
      have hw := Nat.mul_le_mul_right (2*(Y/d)) (Nat.mul_div_le X d)
      grind
    simp only [weight,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add f (ih fun t ht => h _ (List.mem_cons_of_mem _ ht))

theorem truncate_weight (X : Nat) (D : List Nat) :
    weight X (D.filter (fun d => decide (d ≤ X))) = weight X D := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    by_cases h : d ≤ X
    · simp [weight,h] at ih ⊢; exact ih
    · simp [weight,h,Nat.div_eq_of_lt (Nat.lt_of_not_ge h)] at ih ⊢; exact ih

theorem split_weight (X Y : Nat) (D : List Nat) :
    weight X (D.filter (fun d => decide (d ≤ Y))) +
    weight X (D.filter (fun d => decide (Y < d))) = weight X D := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    by_cases h : d ≤ Y
    · simp [weight,h,Nat.not_lt_of_ge h] at ih ⊢; omega
    · simp [weight,h,Nat.lt_of_not_ge h] at ih ⊢; omega

/-- All short quotients at once. The loss of mass on passing from N to
M copies of the prefix floor(N/M) includes every ticket with N/d < M. -/
theorem short_compare (N M : Nat) (D : List Nat) :
    short N M D + M * weight (N/M) D ≤ weight N D := by
  induction D with
  | nil => simp [short,weight]
  | cons d D ih =>
    have h : (if N/d < M then N/d else 0) + M * (N/M/d) ≤ N/d := by
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm M d,← Nat.div_div_eq_div_mul]
      split
      · rename_i h
        simp [Nat.div_eq_of_lt h]
      · rw [Nat.zero_add]; exact Nat.mul_div_le _ _
    simp only [short,weight,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

end Erdos1206.LogTickets
