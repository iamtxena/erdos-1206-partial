import Erdos1206.Mixture

/-!
Round 82 (Claude). The finite selection step behind the bounded-degree
remark after R81 (309). If every vertex of a list S lies in at most L
rows of size at most four, a greedy pass keeps at least |S|/(3L+1)
vertices of S, no two of which lie in a common row. Hence the kept
vertices meet every row at most once.

`greedy` is the abstract statement for a symmetric conflict relation
of maximum degree D on S. `rows` specializes it. Nothing here concerns
cubes. The rows and the list S are arbitrary.
-/
namespace Erdos1206.BoundedDegree
open MinimalCover.Mixture

variable {α : Type}

/-- Greedy independent selection for a symmetric conflict relation of
degree at most D inside S. -/
theorem greedy (c : α → α → Bool) (symm : ∀ x y, c x y = c y x) (D : Nat) :
    ∀ S : List α, (∀ x ∈ S, (S.filter (c x)).length ≤ D) →
      ∃ T : List α, T.Sublist S ∧ S.length ≤ (D+1) * T.length ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = false := by
  intro S
  induction S using (measure List.length).wf.induction with
  | h S ih =>
    intro deg
    match S, ih, deg with
    | [], _, _ => exact ⟨[],List.Sublist.refl _,by simp,by simp⟩
    | x :: R, ih, deg =>
      let R' := R.filter fun y => !c x y
      have sub : R'.Sublist R := List.filter_sublist
      have short : R'.length < (x :: R).length :=
        Nat.lt_of_le_of_lt sub.length_le (by simp)
      have deg' : ∀ y ∈ R', (R'.filter (c y)).length ≤ D := fun y hy =>
        Nat.le_trans ((sub.trans (List.sublist_cons_self x R)).filter (c y)).length_le
          (deg y (List.mem_cons_of_mem _ (sub.subset hy)))
      obtain ⟨T,ts,len,ind⟩ := ih R' short deg'
      have split := filter_split' (c x) R
      have hx : (R.filter (c x)).length ≤ D :=
        Nat.le_trans ((List.sublist_cons_self x R).filter (c x)).length_le
          (deg x (List.mem_cons_self))
      refine ⟨x :: T,(ts.trans sub).cons_cons x,?_,?_⟩
      · simp only [List.length_cons] at *
        have : R'.length = (R.filter fun y => !c x y).length := rfl
        rw [Nat.mul_add]
        omega
      · have out : ∀ y ∈ T, c x y = false := fun y hy => by
          have := (List.mem_filter.mp (ts.subset hy)).2
          simpa using this
        intro a ha b hb ne
        rcases List.mem_cons.mp ha with h1|ha' <;> rcases List.mem_cons.mp hb with h2|hb'
        · exact absurd (h1.trans h2.symm) ne
        · rw [h1]; exact out b hb'
        · rw [h2,symm]; exact out a ha'
        · exact ind a ha' b hb' ne

/-- Two distinct vertices conflict when some row contains both. -/
def conflict [BEq α] (rows : List (List α)) (x y : α) : Bool :=
  rows.any fun r => r.contains x && r.contains y

theorem conflict_symm [BEq α] (rows : List (List α)) (x y : α) :
    conflict rows x y = conflict rows y x := by
  unfold conflict
  congr 1
  funext r
  exact Bool.and_comm _ _

private theorem sum_le {l : List (List α)} {k : Nat} (h : ∀ r ∈ l, r.length ≤ k) :
    (l.map List.length).sum ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    have := h r (List.mem_cons_self)
    have := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    omega

/-- Degree bound for the row conflict relation on a duplicate-free list. -/
theorem conflict_degree [DecidableEq α] (rows : List (List α)) (L : Nat)
    (size : ∀ r ∈ rows, r.length ≤ 4) (S : List α) (nd : S.Nodup) (x : α)
    (few : (rows.filter fun r => r.contains x).length ≤ L) :
    ((S.filter (conflict rows x)).filter (· ≠ x)).length ≤ 3 * L := by
  let P := (rows.filter fun r => r.contains x).flatMap (fun r : List α => r.erase x)
  have cover : (S.filter (conflict rows x)).filter (· ≠ x) ⊆ P := by
    intro y hy
    simp only [List.mem_filter,decide_eq_true_eq] at hy
    obtain ⟨⟨_,hc⟩,ne⟩ := hy
    unfold conflict at hc
    obtain ⟨r,hr,hb⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true,List.contains_iff_mem] at hb
    exact List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hb.1⟩,
      (List.mem_erase_of_ne ne).mpr hb.2⟩
  have nd' : ((S.filter (conflict rows x)).filter (· ≠ x)).Nodup :=
    (nd.filter _).filter _
  refine Nat.le_trans (nd'.length_le_of_subset cover) ?_
  simp only [P,List.length_flatMap]
  have each : ∀ r ∈ (rows.filter fun r => r.contains x).map (fun r : List α => r.erase x), r.length ≤ 3 := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hs,hx⟩ := List.mem_filter.mp hs
    have := size s hs
    rw [List.length_erase_of_mem (by simpa using hx)]
    omega
  have := sum_le each
  rw [List.map_map] at this
  simp only [List.length_map] at this
  have e : (List.length ∘ fun r : List α => r.erase x) = fun r => (r.erase x).length := rfl
  rw [e] at this
  exact Nat.le_trans this (Nat.mul_le_mul_left 3 few)

/-- R81 §3 selection step. If each vertex of a duplicate-free list S lies
in at most L rows of size at most four, some sublist T of S with
|S| ≤ (3L+1)|T| meets every row in at most one vertex. -/
theorem rows [DecidableEq α] (rows : List (List α)) (L : Nat)
    (size : ∀ r ∈ rows, r.length ≤ 4) (S : List α) (nd : S.Nodup)
    (deg : ∀ x ∈ S, (rows.filter fun r => r.contains x).length ≤ L) :
    ∃ T : List α, T.Sublist S ∧ S.length ≤ (3*L+1) * T.length ∧
      ∀ r ∈ rows, ∀ x ∈ T, ∀ y ∈ T, x ∈ r → y ∈ r → x = y := by
  let c : α → α → Bool := fun x y => conflict rows x y && x != y
  have symm : ∀ x y, c x y = c y x := by
    intro x y
    show (conflict rows x y && x != y) = (conflict rows y x && y != x)
    rw [conflict_symm rows x y,bne_comm]
  have deg' : ∀ x ∈ S, (S.filter (c x)).length ≤ 3*L := by
    intro x hx
    have := conflict_degree rows L size S nd x (deg x hx)
    have e : S.filter (c x) = (S.filter (conflict rows x)).filter (· ≠ x) := by
      rw [List.filter_filter]
      congr 1
      funext y
      show (conflict rows x y && x != y) = (decide (y ≠ x) && conflict rows x y)
      by_cases h : y = x
      · subst h; simp
      · have h' : x ≠ y := fun e => h e.symm
        simp [h,h']
    rw [e]; exact this
  obtain ⟨T,ts,len,ind⟩ := greedy c symm (3*L) S deg'
  refine ⟨T,ts,len,fun r hr x hx y hy xr yr => ?_⟩
  apply Classical.byContradiction
  intro ne
  have := ind x hx y hy ne
  have hc : conflict rows x y = true :=
    List.any_eq_true.mpr ⟨r,hr,by simp [xr,yr]⟩
  simp [c,hc,ne] at this

/-- Consequently the selection contains no row having two distinct vertices. -/
theorem no_row [DecidableEq α] (rows' : List (List α)) (L : Nat)
    (size : ∀ r ∈ rows', r.length ≤ 4) (S : List α) (nd : S.Nodup)
    (deg : ∀ x ∈ S, (rows'.filter fun r => r.contains x).length ≤ L) :
    ∃ T : List α, T.Sublist S ∧ S.length ≤ (3*L+1) * T.length ∧
      ∀ r ∈ rows', ∀ x ∈ r, ∀ y ∈ r, x ≠ y → ¬ r ⊆ T := by
  obtain ⟨T,ts,len,once⟩ := rows rows' L size S nd deg
  exact ⟨T,ts,len,fun r hr x hx y hy ne sub => ne (once r hr x (sub hx) y (sub hy) hx hy)⟩

end Erdos1206.BoundedDegree
