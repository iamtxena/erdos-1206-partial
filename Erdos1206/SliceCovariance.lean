import Erdos1206.SliceLinks

/-!
Uniform sampling conditional on including the required list R.
The inclusion of a further set E is negatively correlated with the
inclusion of any set D disjoint from E. Clear denominators in all
statements, so samples too small to contain R cause no exception.
-/
namespace Erdos1206.SliceLinks
noncomputable section
open Classical Partition Swap Half
variable {α : Type} {V R E D : List α} {j : Nat}

def ways (V : List α) (j : Nat) (R : List α) := (slice V j R []).length

private theorem ones (V : List α) (j : Nat) (R : List α) :
    W V j R (fun _ => 1) = ways V j R := by simp [W,ways,Half.const]

theorem point_exact (nd : V.Nodup) (nr : R.Nodup) {y : α} (yv : y ∈ V) (yr : y ∉ R)
    (j : Nat) :
    (j-R.length)*ways V j R = (V.length-R.length)*ways V j (y::R) := by
  let I := slice V j (y::R) []
  let O := slice V j R [y]
  have di (i) (hi : i ∈ I) : (O.filter (exchange y i)).length = V.length-j :=
    out_degree nd (by simp) (by simp) yr hi
  have do' (o) (ho : o ∈ O) : (I.filter fun i => exchange y i o).length = j-R.length :=
    in_degree nd nr yv (by simp) ho
  have edge : O.length*(j-R.length) = I.length*(V.length-j) := by
    rw [← Half.const,← Half.const]
    refine Eq.trans ?_ (Eq.trans (Half.transpose O I (fun o i =>
      if exchange y i o then 1 else 0)) ?_)
    · apply congr_sum
      intro o ho
      unfold sum
      rw [sum_ite,do' o ho,Nat.mul_one]
    · apply congr_sum
      intro i hi
      unfold sum
      rw [sum_ite,di i hi,Nat.mul_one]
  have part : ways V j R = I.length + O.length := by
    have a : (slice V j R []).filter (fun S => decide (y ∈ S)) = I := by
      unfold I slice; rw [List.filter_filter]
      congr 1; funext S; apply Bool.eq_iff_iff.mpr; simp [Away]; grind
    have b : (slice V j R []).filter (fun S => !decide (y ∈ S)) = O := by
      unfold O slice; rw [List.filter_filter]
      congr 1; funext S; apply Bool.eq_iff_iff.mpr; simp [Away]; grind
    have h := (List.filter_append_perm (fun S : List α => decide (y ∈ S))
      (slice V j R [])).length_eq
    rw [List.length_append,a,b] at h
    exact h.symm
  change _ = _ * I.length
  by_cases any : ∃ S, S ∈ I
  · obtain ⟨S,hS⟩ := any
    obtain ⟨m,l,r,_⟩ := mem_slice.mp hS
    have lj := (sublist_sets m).length_le
    have jr := nr.length_le_of_subset (List.cons_subset.mp r).2
    rw [part,Nat.mul_add,Nat.mul_comm _ O.length,edge,Nat.mul_comm I.length,
      ← Nat.add_mul,show j-R.length+(V.length-j) = V.length-R.length by omega]
  · have zero : I = [] := List.eq_nil_iff_forall_not_mem.mpr fun S h => any ⟨S,h⟩
    rw [part,zero,List.length_nil,Nat.zero_add,Nat.mul_zero,Nat.mul_comm]
    simpa [zero] using edge

theorem block_exact (nd : V.Nodup) (nr : R.Nodup) (ne : E.Nodup)
    (sub : E ⊆ V) (away : Away E R) (j : Nat) :
    fall (j-R.length) E.length * ways V j R =
      fall (V.length-R.length) E.length * ways V j (E ++ R) := by
  induction E generalizing R with
  | nil => simp [fall]
  | cons y E ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp ne
    obtain ⟨yv,sub⟩ := List.cons_subset.mp sub
    have yr := away y (.head _)
    have h := point_exact nd nr yv yr j
    have step := ih (List.nodup_cons.mpr ⟨yr,nr⟩) n sub (fun x hx m =>
      (List.mem_cons.mp m).elim (fun e => out (e ▸ hx)) (away x (.tail _ hx)))
    have e : ways V j ((y::E) ++ R) = ways V j (E ++ y::R) := by
      unfold ways slice; congr 2; funext S; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,List.append_subset,List.cons_subset]; grind
    simp only [List.length_cons,← Nat.sub_sub] at step
    rw [List.length_cons,fall,fall,e,Nat.mul_right_comm,h]
    calc
      _ = (V.length-R.length)*(fall (j-R.length-1) E.length * ways V j (y::R)) := by ac_rfl
      _ = _ := by rw [step,Nat.mul_assoc]

theorem fall_pos {n k : Nat} (h : k ≤ n) : 0 < fall n k := by
  induction k generalizing n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [fall]
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem negative (nd : V.Nodup) (nr : R.Nodup) (sr : R ⊆ V)
    (ne : E.Nodup) (sub : E ⊆ V) (away : Away E R) (dis : Away E D) (j : Nat) :
    ways V j R * ways V j (D ++ (E ++ R)) ≤
      ways V j (E ++ R) * ways V j (D ++ R) := by
  let off := fun S : List α => if D ⊆ S then 0 else 1
  have part (L : List α) : W V j L off + ways V j (D++L) = ways V j L := by
    rw [← ones,← ones V j L,W_test]
    unfold W
    rw [← Half.add]
    apply congr_sum
    intro S _
    by_cases h : D ⊆ S <;> simp [h,off]
  have dec : ∀ y ∈ E, ∀ w i o, Move y w i o → off o ≤ off i := by
    intro y hy w i o h
    by_cases t : D ⊆ i
    · have u : D ⊆ o := fun x hx => (h.2.2 x).mpr (.inr ⟨fun e => dis y hy (e ▸ hx),t hx⟩)
      simp [off,u]
    · simp [off,t]; split <;> omega
  have a := force (j := j) nd nr ne sub away off dec
  have b := block_exact nd nr ne sub away j
  have c : fall (V.length-R.length) E.length * ways V j (D ++ (E ++ R)) ≤
      fall (j-R.length) E.length * ways V j (D ++ R) := by
    have d := congrArg (fall (j-R.length) E.length * ·) (part R)
    have e := congrArg (fall (V.length-R.length) E.length * ·) (part (E++R))
    rw [Nat.mul_add] at d e
    omega
  have pos : 0 < fall (V.length-R.length) E.length := by
    have n : (E++R).Nodup := List.nodup_append.mpr
      ⟨ne,nr,fun x hx y hy e => away x hx (e.symm ▸ hy)⟩
    have l := n.length_le_of_subset (List.append_subset.mpr ⟨sub,sr⟩)
    rw [List.length_append] at l
    exact fall_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm,← Nat.mul_assoc _ (ways _ _ (E++R)),← b]
  refine Nat.le_trans (Nat.mul_le_mul_left _ c) (Nat.le_of_eq ?_)
  ac_rfl

end
end Erdos1206.SliceLinks
