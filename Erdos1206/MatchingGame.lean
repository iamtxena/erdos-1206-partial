import Erdos1206.Mixture

/-!
For each internal cover D the return of a matching P is the number
of its rows missed by D, plus the size of D. The fixed offset τ(I)
is included on both sides. Integer weights need not be normalized.
A matching can be chosen conditionally on answers to vertex queries.
-/
namespace Erdos1206.MinimalCover.Game
open Mixture

abbrev Rows := List (List Nat)
abbrev Plans := List (Rows × Nat)
abbrev CoversLaw := List (List Nat × Nat)

def Legal (T : Rows) (Ps : Plans) :=
  ∀ p ∈ Ps, Matching p.1 ∧ p.1 ⊆ T

def reward (Ps : Plans) (Q : Nat) (D : List Nat) :=
  Q * D.length + (Ps.map fun p => p.2 * (missed p.1 D).length).sum

/-- Integral ceiling, including when the required threshold is zero. -/
theorem ceiling {Q B k : Nat} (h : Q * B < Q * k + Q) : B ≤ k := by
  by_cases g : k+1 ≤ B
  · have := Nat.mul_le_mul_left Q g
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  · omega

/-- The expected payoff controls a matching chosen after D. -/
theorem realize {T : Rows} {Ps : Plans} {Q B : Nat}
    (legal : Legal T Ps) (mass : (Ps.map (·.2)).sum ≤ Q)
    (D : List Nat) (h : Q * B < reward Ps Q D + Q) :
    ∃ P, Matching P ∧ P ⊆ missed T D ∧ B ≤ D.length + P.length := by
  let f := fun (p : Rows × Nat) => (missed p.1 D).length
  obtain ⟨k,hk,le⟩ := average Ps (·.2) f
  have v := Nat.le_trans le (Nat.mul_le_mul_right k mass)
  have size : B ≤ D.length + k := by
    apply ceiling (Q := Q)
    rw [Nat.mul_add]
    exact Nat.lt_of_lt_of_le h (Nat.add_le_add_right (Nat.add_le_add_left v _) _)
  rcases hk with rfl | ⟨p,hp,rfl⟩
  · exact ⟨[],List.Pairwise.nil,by simp,size⟩
  · refine ⟨missed p.1 D,(legal p hp).1.filter _,?_,size⟩
    intro e he
    obtain ⟨u,v⟩ := mem_missed.mp he
    exact mem_missed.mpr ⟨(legal p hp).2 u,v⟩

/-- A decision tree queries at most one copy of each entry of L along
a path. It may stop early with a law that works uniformly in the cell C. -/
inductive Tree (T : Rows) (B : Nat) : List Nat → (List Nat → Prop) → Prop
  | leaf {L C Ps Q} (legal : Legal T Ps) (mass : (Ps.map (·.2)).sum ≤ Q)
      (win : ∀ D, C D → Q * B < reward Ps Q D + Q) : Tree T B L C
  | query {x L C} (yes : Tree T B L (fun D => C D ∧ x ∈ D))
      (no : Tree T B L (fun D => C D ∧ x ∉ D)) : Tree T B (x::L) C

theorem Tree.sound {T : Rows} {B : Nat} {L C} (h : Tree T B L C) :
    ∀ D, C D → ∃ P, Matching P ∧ P ⊆ missed T D ∧ B ≤ D.length + P.length := by
  induction h with
  | leaf legal mass win => exact fun D hc => realize legal mass D (win D hc)
  | @query x _ _ _ _ yes no =>
    intro D hc
    by_cases h : x ∈ D
    · exact yes D ⟨hc,h⟩
    · exact no D ⟨hc,h⟩

/-- A cell where every cover has the same residual rows needs just
one pure matching. It suffices to represent the shortest cover. -/
theorem complete {T : Rows} {B : Nat} {L : List Nat} {C : List Nat → Prop}
    (same : ∀ D E, C D → C E → (∀ x ∈ L, x ∈ D ↔ x ∈ E) → missed T D ⊆ missed T E)
    (win : ∀ D, C D → ∃ P, Matching P ∧ P ⊆ missed T D ∧ B ≤ D.length + P.length) :
    Tree T B L C := by
  induction L generalizing C with
  | cons x L ih =>
    apply Tree.query
    · refine ih (fun D E hd he eq => same D E hd.1 he.1 ?_) (fun D h => win D h.1)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact iff_of_true hd.2 he.2
      · exact eq y h
    · refine ih (fun D E hd he eq => same D E hd.1 he.1 ?_) (fun D h => win D h.1)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact iff_of_false hd.2 he.2
      · exact eq y h
  | nil =>
    by_cases h : ∃ n, ∃ D, C D ∧ D.length = n
    · obtain ⟨_,⟨D,hd,rfl⟩,small⟩ := Erdos1206.Divisors.least h
      obtain ⟨P,m,s,sz⟩ := win D hd
      have sub (E) (he : C E) : P ⊆ missed T E :=
        fun _ h => same D E hd he (by simp) (s h)
      have good : Matching P ∧ P ⊆ T :=
        ⟨m,fun _ hp => (mem_missed.mp (s hp)).1⟩
      refine Tree.leaf (Ps := [(P,1)]) (Q := 1) (by simpa [Legal]) (by simp) ?_
      intro E he
      have eq : missed P E = P := by
        apply List.filter_eq_self.mpr
        exact fun _ hp => decide_eq_true (mem_missed.mp (sub E he hp)).2
      have := small E.length ⟨E,he,rfl⟩
      simp only [reward,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eq,
        Nat.one_mul,Nat.add_zero]
      omega
    · exact Tree.leaf (Ps := []) (Q := 1) (by simp [Legal]) (by simp)
        (fun D hd => (h ⟨D.length,D,hd,rfl⟩).elim)

theorem minimal_support {I : Rows} {D : List Nat} (h : Minimal D I) : D ⊆ I.flatten := by
  intro x hx
  apply Classical.byContradiction
  intro absent
  apply h.2.2 x hx
  intro e he
  obtain ⟨y,hy,dy⟩ := h.1 e he
  have ne : y ≠ x := fun eq => absent (eq ▸ List.mem_flatten.mpr ⟨e,he,hy⟩)
  exact ⟨y,hy,(List.mem_erase_of_ne ne).mpr dy⟩

/-- Query only vertices incident to an internal and a mixed row. -/
def shared (I T : Rows) :=
  dd (T.flatten.filter fun x => decide (x ∈ I.flatten))

theorem shared_suffices {I T : Rows} {D E : List Nat} (e : Minimal E I)
    (same : ∀ x ∈ shared I T, x ∈ D ↔ x ∈ E) : missed T D ⊆ missed T E := by
  intro f hf
  obtain ⟨ft,ok⟩ := mem_missed.mp hf
  refine mem_missed.mpr ⟨ft,fun x hx xe => ok x hx ((same x ?_).mpr xe)⟩
  exact mem_dd.mpr (List.mem_filter.mpr
    ⟨List.mem_flatten.mpr ⟨f,ft,hx⟩,decide_eq_true (minimal_support e xe)⟩)

theorem of_mixture {I T : Rows} {Us : List (List Nat × Nat × Nat)} {Ps : Plans}
    {L : List Nat} {B Q : Nat}
    (hv : Valid I Us) (hp : Legal T Ps) (hl : Loads Us Ps Q)
    (h : Q * B < num Us Ps + Q) :
    Tree T B L (fun D => Minimal D I) := by
  refine Tree.leaf hp hl.1 (fun D md => Nat.lt_of_lt_of_le h ?_)
  exact Nat.add_le_add_right (payoff_bound hv (fun p u => ⟨(hp p u).1,
    fun _ e => (hp p u).2 e⟩) hl D md.1 md.2.1) _

/-- A weighted sum without any division. -/
def total {α : Type} (L : List (α × Nat)) (f : α → Nat) :=
  (L.map fun p => p.2 * f p.1).sum

theorem total_le {α : Type} (L : List (α × Nat)) (f g : α → Nat)
    (h : ∀ a ∈ L, f a.1 ≤ g a.1) : total L f ≤ total L g :=
  sum_le_sum _ _ _ (fun a ha => Nat.mul_le_mul_left _ (h a ha))

theorem total_const {α : Type} (L : List (α × Nat)) (c : Nat) :
    total L (fun _ => c) = (L.map (·.2)).sum * c := by
  induction L with
  | nil => simp [total]
  | cons a L ih => simp only [total,List.map_cons,List.sum_cons,Nat.add_mul] at *; rw [ih]

theorem total_add {α : Type} (L : List (α × Nat)) (f g : α → Nat) :
    total L (fun a => f a + g a) = total L f + total L g := by
  unfold total
  simp only [Nat.mul_add]
  exact sum_add L _ _

theorem total_mul {α : Type} (L : List (α × Nat)) (c : Nat) (f : α → Nat) :
    total L (fun a => c*f a) = c*total L f := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih,Nat.mul_left_comm a.2 c]

theorem transpose {α β : Type} (A : List (α × Nat)) (B : List (β × Nat)) (f : α → β → Nat) :
    total A (fun a => total B (f a)) = total B (fun b => total A (fun a => f a b)) := by
  induction A with
  | nil => change 0 = total B (fun _ => 0); rw [total_const,Nat.mul_zero]
  | cons a A ih =>
    change a.2 * total B (f a.1) + total A (fun a => total B (f a)) =
      total B (fun b => a.2 * f a.1 b + total A (fun a => f a b))
    rw [total_add,total_mul,ih]

/-- A cover law with total weight R bounds every fixed matching law
of mass Q. The two sides of the comparison are multiplied by R and Q,
respectively. Both bounds include the internal offset. -/
theorem weak_dual {T : Rows} {Ps : Plans} {Ds : CoversLaw} {Q lo hi : Nat}
    (hp : Legal T Ps) (mass : (Ps.map (·.2)).sum = Q)
    (lower : ∀ d ∈ Ds, lo ≤ reward Ps Q d.1)
    (upper : ∀ P, Matching P → P ⊆ T →
      total Ds (fun D => D.length + (missed P D).length) ≤ hi) :
    (Ds.map (·.2)).sum * lo ≤ Q * hi := by
  let f (D : List Nat) (P : Rows) := D.length + (missed P D).length
  have eq (D : List Nat) : reward Ps Q D = total Ps (f D) := by
    unfold f
    rw [total_add,total_const,mass]
    rfl
  rw [← total_const,← mass,← total_const Ps]
  refine Nat.le_trans (total_le Ds _ (fun D => total Ps (f D)) ?_) ?_
  · intro d hd
    rw [← eq]
    exact lower d hd
  · rw [transpose Ds Ps f]
    exact total_le Ps _ _ (fun p h => upper _ (hp p h).1 (hp p h).2)

end Erdos1206.MinimalCover.Game
