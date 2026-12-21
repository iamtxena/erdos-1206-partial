import Erdos1206.Mixture

/-!
The intersection graph has one vertex per row. When each ground point
occurs in at most two rows, a largest matching in this graph saves
exactly its size over paying one point per row.
-/
namespace Erdos1206.MinimalCover

abbrev RowPairs := List (List Nat × List Nat)

def ends (P : RowPairs) := P.flatMap fun p => [p.1,p.2]

/-- Matching of intersecting row pairs. Disjointness concerns the row
indices, not their underlying points. Use a duplicate-free row list. -/
def Pairing (R : List (List Nat)) (P : RowPairs) :=
  (ends P).Nodup ∧ ends P ⊆ R ∧ ∀ p ∈ P, ∃ v ∈ p.1, v ∈ p.2

variable {R : List (List Nat)} {P : RowPairs}

theorem length_ends (P : RowPairs) : (ends P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change (p.1 :: p.2 :: ends P).length = _
    simp only [List.length_cons,ih]
    omega

private theorem cover_pairs (h : ∀ p ∈ P, ∃ v ∈ p.1, v ∈ p.2) :
    ∃ C, Covers C (ends P) ∧ C.length = P.length := by
  induction P with
  | nil => exact ⟨[],by simp [Covers,ends],rfl⟩
  | cons p P ih =>
    obtain ⟨v,hv,kv⟩ := h p (.head _)
    obtain ⟨C,c,l⟩ := ih (fun q hq => h q (.tail _ hq))
    refine ⟨v::C,?_,by simp [l]⟩
    intro e he
    change e ∈ p.1 :: p.2 :: ends P at he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|he
    · exact ⟨v,hv,.head _⟩
    · exact ⟨v,kv,.head _⟩
    obtain ⟨x,hx,cx⟩ := c e he
    exact ⟨x,hx,.tail _ cx⟩

/-- Each paired edge saves a point even without a degree bound. -/
theorem Pairing.saving (h : Pairing R P) (ne : ∀ e ∈ R, e ≠ []) :
    tau R + P.length ≤ R.length := by
  obtain ⟨C,c,l⟩ := cover_pairs h.2.2
  let p := fun e => decide (e ∈ ends P)
  let L := R.filter fun e => !p e
  have sub : ends P ⊆ R.filter p := fun _ he =>
    List.mem_filter.mpr ⟨h.2.1 he,decide_eq_true he⟩
  have u := h.1.length_le_of_subset sub
  rw [length_ends] at u
  have v : (R.filter p).length + L.length = R.length := Mixture.filter_split' p R
  let K := L.map (fun e => e.headD 0)
  have both : Covers (C ++ K) R := by
    intro e he
    by_cases m : e ∈ ends P
    · obtain ⟨x,hx,dx⟩ := c e m
      exact ⟨x,hx,List.mem_append_left _ dx⟩
    have el : e ∈ L := List.mem_filter.mpr ⟨he,by simp [p,m]⟩
    refine ⟨e.headD 0,?_,List.mem_append_right _ (List.mem_map.mpr ⟨e,el,rfl⟩)⟩
    cases e with
    | nil => exact (ne _ he rfl).elim
    | cons x e => exact .head _
  have := (tau_spec ne).2 _ both
  rw [List.length_append,show K.length = L.length from List.length_map _] at this
  omega

/-- Assign rows to the first point hitting them. A point assigned two rows
creates an edge of the pairing. -/
theorem pairing_of_cover (nd : R.Nodup)
    (cap : ∀ v, (R.filter fun e => decide (v ∈ e)).length ≤ 2)
    {C : List Nat} (cov : Covers C R) :
    ∃ P, Pairing R P ∧ R.length ≤ C.length + P.length := by
  induction C generalizing R with
  | nil =>
    cases R with
    | nil => exact ⟨[],by simp [Pairing,ends]⟩
    | cons e R => obtain ⟨_,_,u⟩ := cov e (.head _); contradiction
  | cons x C ih =>
    let p := fun e : List Nat => decide (x ∈ e)
    let L := R.filter fun e => !p e
    have s : L ⊆ R := List.filter_sublist.subset
    have c : Covers C L := by
      intro e he
      obtain ⟨u,v⟩ := List.mem_filter.mp he
      obtain ⟨y,hy,d⟩ := cov e u
      rcases List.mem_cons.mp d with rfl|d
      · simp [p,hy] at v
      · exact ⟨y,hy,d⟩
    have k : ∀ v, (L.filter fun e => decide (v ∈ e)).length ≤ 2 :=
      fun v => Nat.le_trans ((List.filter_sublist).filter _ |>.length_le) (cap v)
    obtain ⟨P,⟨np,sub,hit⟩,le⟩ := ih (nd.filter _) k c
    change L.length ≤ C.length + P.length at le
    have add : (R.filter p).length + L.length = R.length := Mixture.filter_split' p R
    rw [List.length_cons]
    by_cases one : (R.filter p).length ≤ 1
    · exact ⟨P,⟨np,fun _ h => s (sub h),hit⟩,by omega⟩
    have two : (R.filter p).length ≤ 2 := cap x
    obtain ⟨a,b,eq⟩ : ∃ a b, R.filter p = [a,b] := by
      generalize R.filter p = B at *
      match B with
      | [] | [_] => simp at one
      | [a,b] => exact ⟨a,b,rfl⟩
      | _::_::_::_ => simp at two
    have r : [a,b].Nodup := eq ▸ nd.filter p
    have info (e) (he : e ∈ [a,b]) : e ∈ R ∧ x ∈ e ∧ e ∉ ends P := by
      rw [← eq] at he
      obtain ⟨m,h⟩ := List.mem_filter.mp he
      refine ⟨m,of_decide_eq_true h,fun u => ?_⟩
      have := (List.mem_filter.mp (sub u)).2
      simp [h] at this
    obtain ⟨ar,ax,an⟩ := info a (.head _)
    obtain ⟨br,bx,bn⟩ := info b (by simp)
    refine ⟨(a,b)::P,⟨?_,?_,?_⟩,by simp only [List.length_cons]; omega⟩
    · change (a::b::ends P).Nodup
      exact List.nodup_cons.mpr ⟨by simp [an,show a ≠ b by simpa using r],
        List.nodup_cons.mpr ⟨bn,np⟩⟩
    · intro e he
      change e ∈ a::b::ends P at he
      simp only [List.mem_cons] at he
      rcases he with rfl|rfl|he
      · exact ar
      · exact br
      · exact s (sub he)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨x,ax,bx⟩
      · exact hit q hq

/-- Simultaneous attainment and maximality, with no numerical subtraction. -/
theorem pairing_exact (nd : R.Nodup) (ne : ∀ e ∈ R, e ≠ [])
    (cap : ∀ v, (R.filter fun e => decide (v ∈ e)).length ≤ 2) :
    ∃ P, Pairing R P ∧ tau R + P.length = R.length ∧
      ∀ Q, Pairing R Q → Q.length ≤ P.length := by
  obtain ⟨C,_,cov,l⟩ := (tau_spec ne).1
  obtain ⟨P,h,b⟩ := pairing_of_cover nd cap cov
  have := h.saving ne
  exact ⟨P,h,by omega,fun Q hQ => by have := hQ.saving ne; omega⟩

end Erdos1206.MinimalCover
