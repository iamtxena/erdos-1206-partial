import Erdos1206.FiniteSlices

/-! Sum a local statistic over the classes indexed by the part of n on
primes > y.  At the next prime p, the old indices split into the new
indices and p times the old indices. All sums use exact integer floors. -/

namespace Erdos1206.RoughSums
open Density FiniteSlices Sieve LogTickets

noncomputable def total (y : Nat) (F : Nat → Nat) (N : Nat) :=
  ((points (RoughPart y) N).map (fun d => F (N/d))).sum

variable {F G : Nat → Nat} {y p N : Nat}

theorem mono (h : ∀ X, F X ≤ G X) (y N : Nat) : total y F N ≤ total y G N := by
  unfold total
  generalize points _ _ = L
  induction L with
  | nil => exact Nat.le_refl _
  | cons d L ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (h _) ih

theorem add (y N : Nat) (F G : Nat → Nat) :
    total y (fun X => F X + G X) N = total y F N + total y G N := by
  unfold total
  generalize points _ _ = L
  induction L with
  | nil => simp
  | cons d L ih => simp only [List.map_cons,List.sum_cons] at *; omega

theorem shift (y N r : Nat) (F : Nat → Nat) (h : F 0 = 0) :
    total y (fun X => F (X/r)) N = total y F (N/r) := by
  have move (d : Nat) : N/d/r = N/r/d := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm d]
  unfold total
  simp only [move]
  have sub : (points (RoughPart y) (N/r)).Perm
      ((points (RoughPart y) N).filter (fun d => decide (d ≤ N/r))) := by
    apply (List.perm_ext_iff_of_nodup (nodup _ _)
      ((nodup _ _).sublist List.filter_sublist)).mpr
    intro d
    simp only [Density.mem,List.mem_filter,decide_eq_true_eq]
    have := Nat.div_le_self N r
    grind
  rw [(sub.map (fun d => F (N/r/d))).sum_nat]
  generalize points _ _ = L
  induction L with
  | nil => rfl
  | cons d L ih =>
    by_cases hd : d ≤ N/r
    · simp [hd,ih]
    · simp [hd,Nat.div_eq_of_lt (Nat.lt_of_not_ge hd),h,ih]

theorem scale_nodup {L : List Nat} (h : L.Nodup) (hp : 0 < p) :
    (L.map (p * ·)).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp
    (fun h e => h (Nat.eq_of_mul_eq_mul_left hp e)) h)

private theorem indices (hp : Prime p) (N : Nat) :
    (points (RoughPart (p-1)) N).Perm
      (points (RoughPart p) N ++ (points (RoughPart (p-1)) (N/p)).map (p * ·)) := by
  have pp := Nat.lt_trans Nat.zero_lt_one hp.1
  apply (List.perm_ext_iff_of_nodup (nodup _ _) (List.nodup_append.mpr
    ⟨nodup _ _,scale_nodup (nodup _ _) pp,?_⟩)).mpr
  · intro d
    rw [List.mem_append,List.mem_map]
    constructor
    · intro hd
      obtain ⟨hl,hu,hr⟩ := Density.mem.mp hd
      by_cases dv : p ∣ d
      · obtain ⟨m,rfl⟩ := dv
        exact Or.inr ⟨m,Density.mem.mpr ⟨Nat.pos_of_mul_pos_left hl,
          (Nat.le_div_iff_mul_le pp).mpr (by rwa [Nat.mul_comm]),
          fun q hq h => hr q hq (Nat.dvd_trans h (Nat.dvd_mul_left _ _))⟩,rfl⟩
      · left
        refine Density.mem.mpr ⟨hl,hu,fun q hq h => ?_⟩
        have := hr q hq h
        have : q ≠ p := fun e => dv (e ▸ h)
        omega
    · rintro (hd|⟨m,hm,rfl⟩)
      · obtain ⟨hl,hu,hr⟩ := Density.mem.mp hd
        exact Density.mem.mpr ⟨hl,hu,fun q hq h => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hr q hq h)⟩
      · obtain ⟨hl,hu,hr⟩ := Density.mem.mp hm
        refine Density.mem.mpr ⟨Nat.mul_pos pp hl,?_,fun q hq h => ?_⟩
        · rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pp).mp hu
        · rcases hq.split h with hd|hd
          · rw [hq.eq hp hd]; omega
          · exact hr q hq hd
  · rintro d hd _ h rfl
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
    exact Nat.lt_irrefl p ((Density.mem.mp hd).2.2 p hp (Nat.dvd_mul_right _ _))

theorem step (hp : Prime p) (F : Nat → Nat) (N : Nat) :
    total (p-1) F N = total p F N + total (p-1) F (N/p) := by
  have h := ((indices hp N).map (fun d => F (N/d))).sum_nat
  simp only [List.map_append,List.map_map,Function.comp_def,List.sum_append,
    ← Nat.div_div_eq_div_mul] at h
  exact h

theorem unchanged (hp : ¬Prime (y+1)) :
    RoughPart (y+1) = RoughPart y ∧ SmallFactors (y+1) = SmallFactors y := by
  constructor
  · funext d
    apply propext
    exact ⟨fun h p hq dv => Nat.lt_trans (Nat.lt_succ_self y) (h p hq dv),
      fun h p hq dv => by
        have := h p hq dv
        have : p ≠ y+1 := fun e => hp (e ▸ hq)
        omega⟩
  · funext d
    apply propext
    exact ⟨fun h p hq dv => by
        have := h p hq dv
        have : p ≠ y+1 := fun e => hp (e ▸ hq)
        omega,
      fun h p hq dv => Nat.le_trans (h p hq dv) (Nat.le_succ y)⟩

theorem final_index (hy : N ≤ y) (h : F 0 = 0) : total y F N = F N := by
  by_cases hn : N = 0
  · simp [hn,total,points,h]
  have eq : points (RoughPart y) N = [1] := by
    have one : 1 ∈ points (RoughPart y) N := by
      refine Density.mem.mpr ⟨by decide,by omega,fun q hq dv => ?_⟩
      have := Nat.le_of_dvd Nat.zero_lt_one dv
      have := hq.1
      omega
    have sub : points (RoughPart y) N ⊆ [1] := by
      intro d hd
      obtain ⟨hl,hu,hr⟩ := Density.mem.mp hd
      rw [List.mem_singleton]
      by_cases e : 1 < d
      · obtain ⟨q,hq,dv⟩ := Representative.factor e
        have := hr q hq dv
        have := Nat.le_of_dvd hl dv
        omega
      omega
    have l := (nodup _ _).length_le_of_subset sub
    generalize points _ _ = L at one l ⊢
    cases L with
    | nil => contradiction
    | cons x L =>
      simp at l
      simp_all
  simp [total,eq]

end Erdos1206.RoughSums
