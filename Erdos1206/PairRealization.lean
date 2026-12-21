import Erdos1206.PairHull

/-!
For k disjoint pairs, realize prescribed integer marginals over exactly q
covers of all pair unions. Allocate consecutive blocks of missed rows.
In each column rotate that block to the beginning. On the remaining
rows take the first b right endpoints and the last a left endpoints.
-/
namespace Erdos1206.PairHull

private theorem schedule {k q : Nat} (g : Fin k → Nat) (h : (List.ofFn g).sum ≤ q) :
    ∃ s : Fin k → Nat, (∀ i, s i + g i ≤ q) ∧
      ∀ i j, i ≠ j → s i + g i ≤ s j ∨ s j + g j ≤ s i := by
  induction k generalizing q with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [List.ofFn_succ,List.sum_cons] at h
    obtain ⟨s,hs,dis⟩ := ih (q := q - g 0) (fun i => g i.succ) (by omega)
    refine ⟨Fin.cases 0 (fun i => g 0 + s i),?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp; omega
      | succ i => have := hs i; simp only [Fin.cases_succ]; omega
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · contradiction
      · simp
      · simp
      · rename_i i j
        have := dis i j (fun e => hij (congrArg Fin.succ e))
        simp only [Fin.cases_succ]
        omega

private def rot (q s t : Nat) := if t < s then q-s+t else t-s

private theorem rotate (q s : Nat) (hs : s ≤ q) :
    ((List.range q).map (rot q s)).Perm (List.range q) := by
  have ha : (List.range s).map (rot q s) =
      (List.range s).map (fun i => q-s+i) :=
    List.map_congr_left fun _ hi => ite_eq_left (List.mem_range.mp hi)
  have hb : ((List.range (q-s)).map (fun i => s+i)).map (rot q s) = List.range (q-s) := by
    rw [List.map_map]
    have he : rot q s ∘ (fun i => s+i) = id := by
      funext i
      simp [rot]; omega
    rw [he,List.map_id]
  have h1 : List.range q = List.range s ++ (List.range (q-s)).map (fun i => s+i) := by
    rw [← List.range_add,Nat.add_sub_of_le hs]
  have h2 : List.range q = List.range (q-s) ++ (List.range s).map (fun i => q-s+i) := by
    rw [← List.range_add,Nat.sub_add_cancel hs]
  conv => lhs; rw [h1,List.map_append,ha,hb]
  conv => rhs; rw [h2]
  exact List.perm_append_comm

private def between (a b t : Nat) := decide (a ≤ t ∧ t < b)

private theorem size (q a b : Nat) :
    ((List.range q).filter (between a b)).length = min b q - a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : a ≤ q ∧ q < b <;> simp [between,h] <;> omega

private theorem shifted (q s a b : Nat) (hs : s ≤ q) :
    ((List.range q).filter (between a b ∘ rot q s)).length = min b q - a := by
  have h := ((rotate q s hs).filter (between a b)).length_eq
  rw [List.filter_map,List.length_map,size] at h
  exact h

private theorem natural_deficit (q : Nat) {k : Nat} (a b : Fin k → Nat) :
    deficit q (List.ofFn fun i => ((a i + b i : Nat) : Int)) =
      (((List.ofFn fun i => q - (a i + b i)).sum : Nat) : Int) := by
  induction k with
  | zero => simp [deficit]
  | succ k ih =>
    have h := ih (fun i => a i.succ) (fun i => b i.succ)
    rw [List.ofFn_succ,List.ofFn_succ (f := fun i => q - (a i + b i)),List.sum_cons]
    simp only [deficit,List.map_cons,List.sum_cons] at h ⊢
    rw [h]
    omega

abbrev Cover (k : Nat) := Fin k → Bool × Bool

def Hits (c : Cover k) (i : Fin k) := (c i).1 = true ∨ (c i).2 = true

/-- An exact decomposition into q integral covers. The sublist
hypothesis refers to the pair masses in the order of the k columns. -/
theorem realize {k q : Nat} (a b : Fin k → Nat) (ha : ∀ i, a i ≤ q) (hb : ∀ i, b i ≤ q)
    (h : ∀ J : List Int, J.Sublist (List.ofFn fun i => ((a i + b i : Nat) : Int)) →
      ((J.length : Int) - 1) * q ≤ J.sum) :
    ∃ rows : List (Cover k), rows.length = q ∧
      (∀ c ∈ rows, ∀ i j, i ≠ j → Hits c i ∨ Hits c j) ∧
      ∀ i, (rows.filter (fun c => (c i).1)).length = a i ∧
           (rows.filter (fun c => (c i).2)).length = b i := by
  let g (i : Fin k) := q - (a i + b i)
  have hg : (List.ofFn g).sum ≤ q := by
    have hh := (hull_iff _ _).mp h
    rw [natural_deficit] at hh
    exact Int.ofNat_le.mp hh
  obtain ⟨s,hs,dis⟩ := schedule g hg
  let row (t : Nat) (i : Fin k) :=
    (between (q-a i) q (rot q (s i) t),between (g i) (g i+b i) (rot q (s i) t))
  refine ⟨(List.range q).map row,by simp,?_,?_⟩
  · intro c hc i j hij
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    have ht := List.mem_range.mp ht
    have miss (r : Fin k) (hm : ¬ Hits (row t) r) : s r ≤ t ∧ t < s r + g r := by
      have := hs r
      have h1 : ¬ (q-a r ≤ rot q (s r) t ∧ rot q (s r) t < q) :=
        fun h => hm (Or.inl (decide_eq_true h))
      have h2 : ¬ (g r ≤ rot q (s r) t ∧ rot q (s r) t < g r+b r) :=
        fun h => hm (Or.inr (decide_eq_true h))
      unfold g at h2 this ⊢
      unfold rot at h1 h2
      split at h1 <;> split at h2 <;> omega
    by_cases h1 : Hits (row t) i
    · exact Or.inl h1
    right
    apply Classical.byContradiction
    intro h2
    have := miss i h1
    have := miss j h2
    have := dis i j hij
    omega
  · intro i
    have h0 := hs i
    have shi : s i ≤ q := by omega
    rw [List.filter_map,List.length_map,List.filter_map,List.length_map]
    change ((List.range q).filter (between (q-a i) q ∘ rot q (s i))).length = a i ∧
      ((List.range q).filter (between (g i) (g i+b i) ∘ rot q (s i))).length = b i
    rw [shifted _ _ _ _ shi,shifted _ _ _ _ shi]
    have := ha i
    have := hb i
    unfold g
    omega

end Erdos1206.PairHull
