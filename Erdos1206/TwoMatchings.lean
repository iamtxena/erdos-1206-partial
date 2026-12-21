import Erdos1206.StarRule

/-!
For disjoint internal rows I, the maximum cover number forced by a
single matching of optional rows is exactly the packing number of the
whole family. The key min-max equality for the union of two matchings
is proved by introducing the possible shared points one at a time.
-/
namespace Erdos1206.MinimalCover.Two
open Star
abbrev Pred := List Nat → Bool

def Free (S : List Nat) (X Y : Rows) :=
  ∀ e ∈ X, ∀ f ∈ Y, ∀ x ∈ S, x ∈ e → x ∉ f

private theorem lengths (I : Rows) (p q : Pred) :
    (I.filter (fun e => p e || q e)).length + (I.filter (fun e => p e && q e)).length =
    (I.filter p).length + (I.filter q).length := by
  induction I with
  | nil => simp
  | cons e I ih =>
    cases a : p e <;> cases b : q e <;> simp [a,b] <;> omega

private theorem mix {I J : Rows} {S : List Nat} {x : Nat} {p q r s : Pred}
    (h : Free S (I.filter p) (J.filter q))
    (k : Free S (I.filter r) (J.filter s))
    (absent : ∀ f ∈ J.filter s, x ∉ f) :
    Free (x::S) (I.filter fun e => p e || r e) (J.filter fun e => q e && s e) := by
  intro e he f hf v hv ev fv
  simp only [List.mem_filter,Bool.or_eq_true,Bool.and_eq_true] at he hf
  have fs : f ∈ J.filter s := List.mem_filter.mpr ⟨hf.1,hf.2.2⟩
  rcases List.mem_cons.mp hv with rfl|u
  · exact absent f fs fv
  rcases he.2 with a|a
  · exact h e (List.mem_filter.mpr ⟨he.1,a⟩) f (List.mem_filter.mpr ⟨hf.1,hf.2.1⟩) v u ev fv
  · exact k e (List.mem_filter.mpr ⟨he.1,a⟩) f fs v u ev fv

private theorem flipFree {S : List Nat} {I J : Rows} (h : Free S I J) : Free S J I :=
  fun f hf e he v hv a b => h e he f hf v hv b a

private theorem step (S : List Nat) (I J : Rows) (hi : ∀ e ∈ I, e ≠ []) (hj : ∀ e ∈ J, e ≠ []) :
    ∃ p q : Pred, Free S (I.filter p) (J.filter q) ∧
      tau (I ++ J) ≤ (I.filter p).length + (J.filter q).length := by
  induction S generalizing I J with
  | nil =>
    have ne := nonempty_append hi hj
    have := (tau_spec ne).2 _ (heads_cover ne)
    refine ⟨fun _ => true,fun _ => true,by simp [Free],?_⟩
    rw [List.filter_eq_self.mpr (by simp),List.filter_eq_self.mpr (by simp)]
    simpa using this
  | cons x S ih =>
    obtain ⟨p,q,h,h1⟩ := ih I J hi hj
    let a : Pred := fun e => decide (x ∉ e)
    obtain ⟨r,s,k,h2⟩ := ih (I.filter a) (J.filter a)
      (fun e he => hi _ (List.mem_filter.mp he).1) (fun f hf => hj _ (List.mem_filter.mp hf).1)
    let u : Pred := fun e => a e && r e
    let v : Pred := fun e => a e && s e
    have eu : (I.filter a).filter r = I.filter u := by simp [List.filter_filter,u,Bool.and_comm]
    have ev : (J.filter a).filter s = J.filter v := by simp [List.filter_filter,v,Bool.and_comm]
    rw [eu,ev] at k h2
    have bound : tau (I ++ J) ≤ 1 + tau (I.filter a ++ J.filter a) := by
      simpa only [List.filter_append] using tau_le_star (nonempty_append hi hj) x
    have ax (e) (he : e ∈ I.filter u) : x ∉ e :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2).1
    have bx (e) (he : e ∈ J.filter v) : x ∉ e :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2).1
    have le := lengths I p u
    have ri := lengths J q v
    by_cases c : tau (I ++ J) ≤ (I.filter fun e => p e || u e).length +
        (J.filter fun e => q e && v e).length
    · exact ⟨_,_,mix h k bx,c⟩
    · exact ⟨_,_,flipFree (mix (flipFree h) (flipFree k) ax),by omega⟩

/-- König's equality in the form needed for two matchings. The proof
also permits an edge to belong to both lists. -/
theorem pack {I J : Rows} (hi : ∀ e ∈ I, e ≠ []) (hj : ∀ e ∈ J, e ≠ [])
    (mi : Matching I) (mj : Matching J) :
    ∃ F : Rows, F ⊆ I ++ J ∧ Matching F ∧ F.length = tau (I ++ J) := by
  obtain ⟨p,q,free,le⟩ := step I.flatten I J hi hj
  let F := I.filter p ++ J.filter q
  have sub : F ⊆ I ++ J := by
    refine List.append_subset.mpr ⟨?_,?_⟩
    · exact fun _ h => List.mem_append_left _ (List.mem_filter.mp h).1
    · exact fun _ h => List.mem_append_right _ (List.mem_filter.mp h).1
  have m : Matching F := by
    refine List.pairwise_append.mpr ⟨mi.filter _,mj.filter _,?_⟩
    exact fun e he f hf x hx => free e he f hf x
      (List.mem_flatten.mpr ⟨e,(List.mem_filter.mp he).1,hx⟩) hx
  obtain ⟨C,_,hit,len⟩ := (tau_spec (nonempty_append hi hj)).1
  have := matching_le (E := C) m (fun e he => hit e (sub he))
  refine ⟨F,sub,m,Nat.le_antisymm (by omega) ?_⟩
  simpa only [F,List.length_append] using le

theorem single_iff {I P : Rows} {k : Nat}
    (hi : ∀ e ∈ I, e ≠ []) (hp : ∀ e ∈ P, e ≠ []) (mi : Matching I) :
    (∀ M : Rows, M ⊆ P → Matching M → tau (I ++ M) ≤ k) ↔
      ∀ F : Rows, F ⊆ I ++ P → Matching F → F.length ≤ k := by
  constructor
  · intro test F sub m
    let M := F.filter fun e => decide (e ∈ P)
    have sm : M ⊆ P := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    obtain ⟨C,_,hit,len⟩ := (tau_spec (nonempty_append hi (fun e he => hp e (sm he)))).1
    have h : Covers C F := by
      intro e he
      apply hit e
      rcases List.mem_append.mp (sub he) with h|h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨he,decide_eq_true h⟩)
    exact Nat.le_trans (matching_le m h) (len ▸ test M sm (m.filter _))
  · intro test M sub m
    obtain ⟨F,s,mf,len⟩ := pack hi (fun e he => hp e (sub he)) mi m
    rw [← len]
    refine test F ?_ mf
    intro e he
    exact List.mem_append.mpr ((List.mem_append.mp (s he)).imp_right fun t => sub t)

end Erdos1206.MinimalCover.Two
