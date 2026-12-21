import Erdos1206.Isolates
import Erdos1206.Swap

/-! Exact fixed-size exposure. Both the forced-in and forced-out lists
are retained when moving between slices. The sets are listed in the
order of V, so equality of supports suffices for equality of states. -/
namespace Erdos1206.Swap
noncomputable section
open Classical Partition

variable {α β : Type}

private theorem unique_length {L : List α} (nd : L.Nodup)
    (p : α → Prop) (ex : ∃ x ∈ L, p x)
    (one : ∀ x ∈ L, ∀ y ∈ L, p x → p y → x = y) :
    (L.filter fun x => decide (p x)).length = 1 := by
  obtain ⟨x,hx,h⟩ := ex
  have hm : x ∈ L.filter (fun y => decide (p y)) := List.mem_filter.mpr ⟨hx,decide_eq_true h⟩
  have le : (L.filter fun y => decide (p y)).length ≤ [x].length := by
    apply (show (L.filter fun y => decide (p y)).Nodup from nd.filter _).length_le_of_subset
    intro y hy
    exact List.mem_singleton.mpr (one y (List.mem_filter.mp hy).1 x hx
      (of_decide_eq_true (List.mem_filter.mp hy).2) h)
  simpa using Nat.le_antisymm le (List.length_pos_of_mem hm)

private theorem transpose (I : List α) (O : List β) (g : α → β → Nat) :
    (O.map fun o => (I.map fun i => g i o).sum).sum
      = (I.map fun i => (O.map fun o => g i o).sum).sum := by
  induction O with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sum_zero I).symm
  | cons o O ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_add I (fun i => g i o) (fun i => (O.map fun o => g i o).sum)).symm

private theorem bijection {I : List α} {O : List β} (ni : I.Nodup) (no : O.Nodup)
    (r : α → β → Prop) (a : ∀ i ∈ I, ∃ o ∈ O, r i o)
    (b : ∀ o ∈ O, ∃ i ∈ I, r i o)
    (l : ∀ o ∈ O, ∀ i ∈ I, ∀ j ∈ I, r i o → r j o → i = j)
    (h : ∀ i ∈ I, ∀ o ∈ O, ∀ p ∈ O, r i o → r i p → o = p) :
    O.length = I.length := by
  have ones {γ : Type} (L : List γ) : (L.map fun _ => (1 : Nat)).sum = L.length := by
    induction L <;> simp_all only [List.map_nil,List.sum_nil,List.length_nil,
      List.map_cons,List.sum_cons,List.length_cons,Nat.add_comm]
  have c := transpose I O (fun i o => if decide (r i o) then 1 else 0)
  rw [← ones O, ← ones I]
  refine Eq.trans ?_ (Eq.trans c ?_) <;> apply congrArg List.sum <;> apply List.map_congr_left
  · intro o ho
    rw [sum_ite,unique_length ni _ (b o ho) (l o ho)]
  · intro i hi
    rw [sum_ite,unique_length no _ (a i hi) (h i hi)]

variable {V R B i o : List α} {y w : α} {j : Nat}

/-- All j-sets containing R and disjoint from B. -/
def slice (V : List α) (j : Nat) (R B : List α) :=
  (sets V).filter fun S => decide (S.length = j ∧ R ⊆ S ∧ Away B S)

theorem mem_slice {S : List α} :
    S ∈ slice V j R B ↔ S ∈ sets V ∧ S.length = j ∧ R ⊆ S ∧ Away B S := by
  simp [slice]

theorem slice_nd (nd : V.Nodup) (j : Nat) (R B : List α) : (slice V j R B).Nodup :=
  ((sets_diff nd).filter _).imp fun {S T} h eq =>
    h (by subst T; exact ⟨List.Subset.refl _,List.Subset.refl _⟩)

theorem support_eq (nd : V.Nodup) (hi : i ∈ sets V) (ho : o ∈ sets V)
    (e : ∀ z, z ∈ i ↔ z ∈ o) : i = o := by
  suffices ∀ L : List (List α), L.Pairwise (fun S T => ¬(S ⊆ T ∧ T ⊆ S)) →
      i ∈ L → o ∈ L → i = o from this _ (sets_diff nd) hi ho
  intro L h
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,h⟩ := List.pairwise_cons.mp h
    intro u v
    rcases List.mem_cons.mp u with rfl|hu
    · rcases List.mem_cons.mp v with rfl|hv
      · rfl
      · exact False.elim (ha o hv ⟨fun z => (e z).mp,fun z => (e z).mpr⟩)
    rcases List.mem_cons.mp v with rfl|hv
    · exact False.elim (ha i hu ⟨fun z => (e z).mpr,fun z => (e z).mp⟩)
    · exact ih h hu hv

/-- Move y out and w in. -/
def Move (y w : α) (i o : List α) : Prop :=
  y ∈ i ∧ w ∉ i ∧ ∀ z, z ∈ o ↔ z = w ∨ (z ≠ y ∧ z ∈ i)

theorem Move.reverse (h : Move y w i o) : Move w y o i := by
  obtain ⟨u,v,e⟩ := h
  have : y ≠ w := fun eq => v (eq ▸ u)
  refine ⟨(e w).mpr (.inl rfl),by simp [e,this],fun z => ?_⟩
  rw [e]; grind

theorem Move.shape (nd : i.Nodup) (no : o.Nodup) (h : Move y w i o) :
    ∃ C, i.Perm (y::C) ∧ o.Perm (w::C) := by
  refine ⟨i.erase y,List.perm_cons_erase h.1,?_⟩
  apply (List.perm_ext_iff_of_nodup no (List.nodup_cons.mpr
    ⟨fun hw => h.2.1 (List.mem_of_mem_erase hw),nd.erase _⟩)).mpr
  intro z
  rw [List.mem_cons,nd.mem_erase_iff]
  exact h.2.2 z

private theorem step_exists (nd : V.Nodup) (hi : i ∈ slice V j R B)
    (hy : y ∈ i) (yr : y ∉ R) (hw : w ∈ V) (wb : w ∉ B) (wi : w ∉ i) :
    ∃ o ∈ slice V j R B, Move y w i o := by
  obtain ⟨hi,len,r,b⟩ := mem_slice.mp hi
  obtain ⟨ni,iv⟩ := sets_valid nd hi
  have sub : w :: i.erase y ⊆ V :=
    List.cons_subset.mpr ⟨hw,List.Subset.trans List.erase_subset iv⟩
  obtain ⟨o,ho,s,t⟩ := sets_cover _ _ sub
  have m : Move y w i o := ⟨hy,wi,fun z => by
    have e : z ∈ o ↔ z ∈ w :: i.erase y := ⟨fun h => s h,fun h => t h⟩
    rw [e,List.mem_cons,ni.mem_erase_iff]⟩
  obtain ⟨C,p,q⟩ := m.shape ni (sets_valid nd ho).1
  refine ⟨o,mem_slice.mpr ⟨ho,q.length_eq.trans (p.length_eq.symm.trans len),?_,?_⟩,m⟩
  · intro z hz
    exact (m.2.2 z).mpr (.inr ⟨fun eq => yr (eq ▸ hz),r hz⟩)
  · intro z hz h
    exact b z hz (((m.2.2 z).mp h).resolve_left (fun eq => wb (eq ▸ hz))).2

def exchange (y : α) (i o : List α) := decide (∃ w, Move y w i o)

private theorem count_moves {L : List (List α)} {W : List α} (nd : V.Nodup)
    (nw : W.Nodup) (nl : L.Nodup) (sub : L ⊆ sets V) (r : α → List α → Prop)
    (a : ∀ w ∈ W, ∃ T ∈ L, r w T) (b : ∀ T ∈ L, ∃ w ∈ W, r w T)
    (direct : ∀ w T, r w T → Move y w i T) : L.length = W.length := by
  refine bijection nw nl r a b ?_ ?_
  · intro T _ u _ v _ h k
    have p := direct u T h
    have q := direct v T k
    exact ((q.2.2 u).mp ((p.2.2 u).mpr (.inl rfl))).resolve_right (fun x => p.2.1 x.2)
  · intro w _ S hs T ht h k
    exact support_eq nd (sub hs) (sub ht) fun z =>
      ((direct w S h).2.2 z).trans ((direct w T k).2.2 z).symm

private theorem diff_length {A D : List α} (nd : D.Nodup) (na : A.Nodup) (s : D ⊆ A) :
    (A.filter fun x => decide (x ∉ D)).length = A.length - D.length := by
  let p := fun x => decide (x ∉ D)
  have e : (A.filter fun x => !p x).Perm D := by
    apply (List.perm_ext_iff_of_nodup (na.filter _) nd).mpr
    intro x; simp [p]; exact fun h => s h
  have h := (List.filter_append_perm p A).length_eq
  rw [List.length_append,e.length_eq] at h
  change (A.filter p).length = _
  omega

theorem out_degree (nd : V.Nodup) (nb : B.Nodup) (bv : B ⊆ V) (yr : y ∉ R)
    (hi : i ∈ slice V j (y::R) B) :
    ((slice V j R (y::B)).filter (exchange y i)).length = V.length - j - B.length := by
  obtain ⟨mi,li,ri,bi⟩ := mem_slice.mp hi
  obtain ⟨yi,ri⟩ := List.cons_subset.mp ri
  obtain ⟨ni,iv⟩ := sets_valid nd mi
  have n : (B ++ i).Nodup := List.nodup_append.mpr
    ⟨nb,ni,fun z hz t ht e => bi z hz (e ▸ ht)⟩
  let W := V.filter fun w => decide (w ∉ B ++ i)
  have size : W.length = V.length - j - B.length := by
    rw [show W.length = _ from diff_length n nd (List.append_subset.mpr ⟨bv,iv⟩),
      List.length_append,li]
    omega
  rw [← size]
  apply count_moves (i := i) (y := y) nd (nd.filter _) ((slice_nd nd _ _ _).filter _)
    (fun _ h => (mem_slice.mp (List.mem_filter.mp h).1).1) (fun w T => Move y w i T)
  · intro w hw
    obtain ⟨wv,out⟩ := List.mem_filter.mp hw
    have no := of_decide_eq_true out
    obtain ⟨o,ho,m⟩ := step_exists nd (mem_slice.mpr ⟨mi,li,ri,bi⟩) yi yr wv
      (fun h => no (List.mem_append_left _ h)) (fun h => no (List.mem_append_right _ h))
    obtain ⟨mo,lo,ro,bo⟩ := mem_slice.mp ho
    have away : Away (y::B) o := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact m.reverse.2.1
      · exact bo z h
    exact ⟨o,List.mem_filter.mpr ⟨mem_slice.mpr ⟨mo,lo,ro,away⟩,decide_eq_true ⟨w,m⟩⟩,m⟩
  · intro o ho
    obtain ⟨ho,e⟩ := List.mem_filter.mp ho
    obtain ⟨mo,_,_,bo⟩ := mem_slice.mp ho
    obtain ⟨w,m⟩ := of_decide_eq_true (p := ∃ w, Move y w i o) e
    have wo := m.reverse.1
    exact ⟨w,List.mem_filter.mpr ⟨(sets_valid nd mo).2 wo,decide_eq_true
      (fun h => m.2.1 ((List.mem_append.mp h).resolve_left
        (fun wb => bo _ (.tail _ wb) wo)))⟩,m⟩
  · exact fun _ _ h => h

theorem in_degree (nd : V.Nodup) (nr : R.Nodup) (yv : y ∈ V) (yb : y ∉ B)
    (ho : o ∈ slice V j R (y::B)) :
    ((slice V j (y::R) B).filter fun i => exchange y i o).length = j - R.length := by
  obtain ⟨mo,lo,ro,bo⟩ := mem_slice.mp ho
  obtain ⟨no,ov⟩ := sets_valid nd mo
  have yo := bo y (.head _)
  have away : Away B o := fun z hz => bo z (.tail _ hz)
  let W := o.filter fun w => decide (w ∉ R)
  have size : W.length = j - R.length := by rw [← lo]; exact diff_length nr no ro
  rw [← size]
  apply bijection (show W.Nodup from no.filter _) ((slice_nd nd _ _ _).filter _)
    (fun w i => Move y w i o)
  · intro w hw
    obtain ⟨wo,out⟩ := List.mem_filter.mp hw
    obtain ⟨i,hi,m⟩ := step_exists nd (mem_slice.mpr ⟨mo,lo,ro,away⟩) wo
      (of_decide_eq_true out) yv yb yo
    obtain ⟨mi,li,ri,bi⟩ := mem_slice.mp hi
    exact ⟨i,List.mem_filter.mpr ⟨mem_slice.mpr ⟨mi,li,List.cons_subset.mpr
      ⟨m.reverse.1,ri⟩,bi⟩,decide_eq_true ⟨w,m.reverse⟩⟩,m.reverse⟩
  · intro i hi
    obtain ⟨hi,e⟩ := List.mem_filter.mp hi
    obtain ⟨w,m⟩ := of_decide_eq_true (p := ∃ w, Move y w i o) e
    exact ⟨w,List.mem_filter.mpr ⟨m.reverse.1,decide_eq_true
      (fun h => m.2.1 ((mem_slice.mp hi).2.2.1 (.tail _ h)))⟩,m⟩
  · intro i _ u _ v _ h k
    exact ((k.2.2 u).mp h.reverse.1).resolve_right (fun x => h.2.1 x.2)
  · intro w _ i hi t ht h k
    exact support_eq nd (mem_slice.mp (List.mem_filter.mp hi).1).1
      (mem_slice.mp (List.mem_filter.mp ht).1).1 fun z =>
        (h.reverse.2.2 z).trans (k.reverse.2.2 z).symm

variable {F : List (List α)}

def weight (V : List α) (F : List (List α)) (j : Nat) (R B : List α) :=
  ((slice V j R B).map fun S => denominator V.length / Z 1 1 S F).sum

theorem weight_split (V : List α) (F : List (List α)) (j : Nat) (R B : List α) (y : α) :
    weight V F j R B = weight V F j (y::R) B + weight V F j R (y::B) := by
  let p := fun S : List α => decide (y ∈ S)
  have yes : (slice V j R B).filter p = slice V j (y::R) B := by
    unfold slice
    rw [List.filter_filter]
    congr 1; funext S; apply Bool.eq_iff_iff.mpr
    simp [p]; grind
  have no : (slice V j R B).filter (fun S => !p S) = slice V j R (y::B) := by
    unfold slice
    rw [List.filter_filter]
    congr 1; funext S; apply Bool.eq_iff_iff.mpr
    simp [p,Away]; grind
  have perm := List.filter_append_perm p (slice V j R B)
  rw [yes,no] at perm
  unfold weight
  simpa only [List.map_append,List.sum_append] using
    (perm.map (fun S => denominator V.length / Z 1 1 S F)).sum_nat.symm

/-- Reciprocal partition masses on actual j-subsets, with arbitrary
previous decisions. Both inequalities include empty slices. -/
theorem conditional (nd : V.Nodup) (ok : free F []) (nr : R.Nodup) (nb : B.Nodup)
    (bv : B ⊆ V) (yv : y ∈ V) (yr : y ∉ R) (yb : y ∉ B) (j : Nat) :
    let P := j - R.length
    let H := V.length - j - B.length
    P * weight V F j R B ≤ (P + 2*H) * weight V F j (y::R) B ∧
    H * weight V F j R B ≤ (H + 2*P) * weight V F j R (y::B) := by
  let I := slice V j (y::R) B
  let O := slice V j R (y::B)
  have valid (S) (hs : S ∈ I ∨ S ∈ O) : S.Nodup ∧ S ⊆ V :=
    sets_valid nd (hs.elim (fun h => (mem_slice.mp h).1) (fun h => (mem_slice.mp h).1))
  have dvd (S) (hs : S ∈ I ∨ S ∈ O) : Z 1 1 S F ∣ denominator V.length :=
    divides_denominator ((valid S hs).1.length_le_of_subset (valid S hs).2) ok
  have pos (S : List α) (_ : S ∈ I ∨ S ∈ O) : 0 < Z 1 1 S F :=
    subsets_lower (B := []) (by simp) (by simp) ok
  have shape (i) (hi : i ∈ I) (o) (ho : o ∈ O) (a : exchange y i o = true) :
      ∃ u v C, i.Perm (u::C) ∧ o.Perm (v::C) := by
    obtain ⟨w,m⟩ := of_decide_eq_true (p := ∃ w, Move y w i o) a
    exact ⟨y,w,m.shape (valid _ (.inl hi)).1 (valid _ (.inr ho)).1⟩
  have dI := fun i (h : i ∈ I) => out_degree nd nb bv yr h
  have dO := fun o (h : o ∈ O) => in_degree nd nr yv yb h
  rw [weight_split _ _ _ _ _ y]
  exact ⟨swap_inclusion_perm dvd pos dI dO shape,swap_exclusion_perm dvd pos dI dO shape⟩

private theorem scale {P H N k a b : Nat} (p : P + H ≤ N)
    (h : 2*N ≤ k*P) (pN : 0 < N)
    (le : P*a ≤ (P+2*H)*b) : a ≤ k*b := by
  have u : 0 < P := by
    by_cases hz : P = 0
    · rw [hz,Nat.mul_zero] at h; omega
    · omega
  apply Nat.le_of_mul_le_mul_left _ u
  rw [← Nat.mul_assoc,Nat.mul_comm P k]
  exact Nat.le_trans le (Nat.mul_le_mul_right _ (by omega))

variable {T : List α} {k : Nat}

theorem force_in (nd : V.Nodup) (ok : free F []) (nr : R.Nodup) (nt : T.Nodup)
    (sub : T ⊆ V) (away : Away T R) (jj : j ≤ V.length)
    (room : 2*V.length ≤ k * (j+1 - (R.length+T.length))) :
    weight V F j R [] ≤ k^T.length * weight V F j (T ++ R) [] := by
  induction T generalizing R with
  | nil => simp
  | cons y T ih =>
    obtain ⟨yv,sub⟩ := List.cons_subset.mp sub
    obtain ⟨yt,nt⟩ := List.nodup_cons.mp nt
    simp only [Away,List.forall_mem_cons] at away
    have no : y ∉ T ++ R := fun h => away.1 ((List.mem_append.mp h).resolve_left yt)
    have n : (T ++ R).Nodup := List.nodup_append.mpr
      ⟨nt,nr,fun z hz t ht e => away.2 z hz (e ▸ ht)⟩
    rw [List.length_cons] at room
    have l := ih nr nt sub away.2 (Nat.le_trans room (Nat.mul_le_mul_left _ (by omega)))
    have b := (conditional nd ok n (by simp : ([] : List α).Nodup)
      (by simp) yv no (by simp) j).1
    have m := scale (P := j - (T ++ R).length) (H := V.length - j) (by omega)
      (k := k) (N := V.length)
      (Nat.le_trans room (Nat.mul_le_mul_left _ (by rw [List.length_append]; omega)))
      (List.length_pos_of_mem yv) b
    rw [List.length_cons,List.cons_append,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans l (Nat.mul_le_mul_left _ m)

theorem force_out (nd : V.Nodup) (ok : free F []) (nr : R.Nodup) (nt : T.Nodup)
    (sub : T ⊆ V) (away : Away T R)
    (room : 2*V.length ≤ k * (V.length - j + 1 - T.length)) :
    weight V F j R [] ≤ k^T.length * weight V F j R T := by
  induction T with
  | nil => simp
  | cons y T ih =>
    obtain ⟨yv,sub⟩ := List.cons_subset.mp sub
    obtain ⟨yt,nt⟩ := List.nodup_cons.mp nt
    simp only [Away,List.forall_mem_cons] at away
    rw [List.length_cons] at room
    have l := ih nt sub away.2 (Nat.le_trans room (Nat.mul_le_mul_left _ (by omega)))
    have b := (conditional nd ok nr nt sub yv away.1 yt j).2
    have jv : j ≤ V.length := by
      by_cases h : j ≤ V.length
      · exact h
      · rw [Nat.sub_eq_zero_of_le (by omega : V.length ≤ j)] at room
        simp at room
        have := List.length_pos_of_mem yv; omega
    have m := scale (P := V.length - j - T.length) (H := j - R.length) (by omega)
      (k := k) (N := V.length) (Nat.le_trans room (Nat.mul_le_mul_left _ (by omega)))
      (List.length_pos_of_mem yv) b
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans l (Nat.mul_le_mul_left _ m)

end
end Erdos1206.Swap
