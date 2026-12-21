import Erdos1206.Divisors

/-!
Round 60. The minimal-subcover comparison (235)–(236) of Astra_30_notes,
for an abstract hypergraph of internal rows I and mixed rows T on Nat.

* `split`: every joint cover C of I ++ T contains (as a sublist) an
  inclusion-minimal cover D of I, and the rest of C covers the rows of T
  missed by D, with |D| + |E| ≤ |C|.
* `combine`: conversely D ++ E is a joint cover.
* `matching_le`: a matching inside the missed rows costs one point per row
  against *any* cover (ν ≤ τ).
* `greedy`: rows of size in [1,4] have a matching P and a cover of size
  ≤ 4|P| (τ ≤ 4ν).
* `tau` is the exact minimum and `increment_bounds` gives (236):
  M ≤ τ(I++T) − τ(I) ≤ 4M for M the minimum over minimal D of
  |D| − τ(I) + ν(missed T D), stated with explicit witnesses.
-/
namespace Erdos1206.MinimalCover

/-- D hits every row of R. -/
def Covers (D : List Nat) (R : List (List Nat)) : Prop := ∀ e ∈ R, ∃ x ∈ e, x ∈ D

/-- Inclusion-minimal cover (no single point can be removed). -/
def Minimal (D : List Nat) (R : List (List Nat)) : Prop :=
  Covers D R ∧ D.Nodup ∧ ∀ x ∈ D, ¬ Covers (D.erase x) R

/-- Rows of R disjoint from D. -/
def missed (R : List (List Nat)) (D : List Nat) : List (List Nat) :=
  R.filter (fun e => decide (∀ x ∈ e, x ∉ D))

/-- Pairwise vertex-disjoint rows. -/
def Matching (P : List (List Nat)) : Prop := P.Pairwise (fun e f => ∀ x ∈ e, x ∉ f)

theorem mem_missed {R : List (List Nat)} {D : List Nat} {e : List Nat} :
    e ∈ missed R D ↔ e ∈ R ∧ ∀ x ∈ e, x ∉ D := by
  simp [missed]

theorem covers_append {D : List Nat} {I T : List (List Nat)} :
    Covers D (I ++ T) ↔ Covers D I ∧ Covers D T := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨a, b⟩ e he
    rcases List.mem_append.mp he with h | h
    · exact a e h
    · exact b e h

theorem covers_mono {D D' : List Nat} {R : List (List Nat)} (h : Covers D R)
    (s : ∀ x ∈ D, x ∈ D') : Covers D' R := by
  intro e he
  obtain ⟨x, hx, hd⟩ := h e he
  exact ⟨x, hx, s x hd⟩

/-- Every nodup cover contains an inclusion-minimal subcover. -/
theorem minimal_sub {R : List (List Nat)} :
    ∀ (C : List Nat), Covers C R → C.Nodup → ∃ D, D.Sublist C ∧ Minimal D R := by
  intro C
  induction C using (measure List.length).wf.induction with
  | h C ih =>
    intro hc nd
    by_cases m : ∀ x ∈ C, ¬ Covers (C.erase x) R
    · exact ⟨C, List.Sublist.refl C, hc, nd, m⟩
    · have m' : ∃ x ∈ C, Covers (C.erase x) R := by
        apply Classical.byContradiction
        intro h
        exact m fun x hx c => h ⟨x, hx, c⟩
      obtain ⟨x, hx, c⟩ := m'
      have lt : (C.erase x).length < C.length := by
        rw [List.length_erase_of_mem hx]
        have : 0 < C.length := List.length_pos_of_mem hx
        omega
      obtain ⟨D, s, md⟩ := ih (C.erase x) lt c (nd.sublist (List.erase_sublist ..))
      exact ⟨D, s.trans (List.erase_sublist ..), md⟩

theorem filter_split (p : Nat → Bool) :
    ∀ C : List Nat, (C.filter p).length + (C.filter (fun x => !p x)).length = C.length := by
  intro C
  induction C with
  | nil => rfl
  | cons a C ih =>
    by_cases h : p a = true
    · simp [h]; omega
    · simp [h]; omega

/-- The lower half of (235)/(236): split any joint cover. -/
theorem split {I T : List (List Nat)} {C : List Nat} (hc : Covers C (I ++ T)) (nd : C.Nodup) :
    ∃ D E, D.Sublist C ∧ Minimal D I ∧ Covers E (missed T D) ∧
      D.length + E.length ≤ C.length := by
  obtain ⟨ci, ct⟩ := covers_append.mp hc
  obtain ⟨D, s, md⟩ := minimal_sub C ci nd
  refine ⟨D, C.filter (fun x => !decide (x ∈ D)), s, md, ?_, ?_⟩
  · intro e he
    obtain ⟨er, dis⟩ := mem_missed.mp he
    obtain ⟨x, hx, hcx⟩ := ct e er
    exact ⟨x, hx, List.mem_filter.mpr ⟨hcx, by simp [dis x hx]⟩⟩
  · have a := filter_split (fun x => decide (x ∈ D)) C
    have b : D.length ≤ (C.filter (fun x => decide (x ∈ D))).length := by
      have := (s.filter (fun x => decide (x ∈ D))).length_le
      rwa [List.filter_eq_self.mpr (fun x hx => by simp [hx])] at this
    omega

/-- The upper half: any cover of I plus a cover of the missed rows is joint. -/
theorem combine {I T : List (List Nat)} {D E : List Nat} (hd : Covers D I)
    (he : Covers E (missed T D)) : Covers (D ++ E) (I ++ T) := by
  apply covers_append.mpr
  refine ⟨covers_mono hd (fun x h => List.mem_append_left _ h), ?_⟩
  intro e et
  by_cases h : ∀ x ∈ e, x ∉ D
  · obtain ⟨x, hx, hy⟩ := he e (mem_missed.mpr ⟨et, h⟩)
    exact ⟨x, hx, List.mem_append_right _ hy⟩
  · have : ∃ x ∈ e, x ∈ D := by
      apply Classical.byContradiction
      intro k
      exact h fun x hx hd => k ⟨x, hx, hd⟩
    obtain ⟨x, hx, hd⟩ := this
    exact ⟨x, hx, List.mem_append_left _ hd⟩

/-- ν ≤ τ: each row of a matching needs its own point of any cover. -/
theorem matching_le : ∀ {P : List (List Nat)} {E : List Nat}, Matching P → Covers E P →
    P.length ≤ E.length := by
  intro P
  induction P with
  | nil => intro _ _ _; simp
  | cons e P ih =>
    intro E m c
    obtain ⟨de, mp⟩ := List.pairwise_cons.mp m
    obtain ⟨x, hx, xe⟩ := c e (List.mem_cons_self ..)
    have c' : Covers (E.erase x) P := by
      intro f hf
      obtain ⟨y, hy, ye⟩ := c f (List.mem_cons_of_mem _ hf)
      have ne : y ≠ x := by
        rintro rfl
        exact de f hf y hx hy
      exact ⟨y, hy, (List.mem_erase_of_ne ne).mpr ye⟩
    have := ih mp c'
    rw [List.length_erase_of_mem xe] at this
    have : 0 < E.length := List.length_pos_of_mem xe
    simp only [List.length_cons]
    omega

/-- τ ≤ 4ν for rows of size between 1 and 4 (greedy maximal matching). -/
theorem greedy : ∀ (n : Nat) (R : List (List Nat)), R.length ≤ n →
    (∀ e ∈ R, e ≠ [] ∧ e.length ≤ 4) →
    ∃ P E, Matching P ∧ (∀ e ∈ P, e ∈ R) ∧ Covers E R ∧ E.length ≤ 4 * P.length := by
  intro n
  induction n with
  | zero =>
    intro R hr _
    have : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], [], List.Pairwise.nil, by simp, by simp [Covers], by simp⟩
  | succ n ih =>
    intro R hr sz
    cases R with
    | nil => exact ⟨[], [], List.Pairwise.nil, by simp, by simp [Covers], by simp⟩
    | cons e R =>
      have len : (missed R e).length ≤ n := by
        have := (List.filter_sublist (p := fun f => decide (∀ x ∈ f, x ∉ e)) (l := R)).length_le
        simp only [List.length_cons] at hr
        unfold missed
        omega
      obtain ⟨P, E, m, sub, c, le⟩ := ih (missed R e) len
        (fun f hf => sz f (List.mem_cons_of_mem _ (mem_missed.mp hf).1))
      refine ⟨e :: P, e ++ E, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, m⟩
        intro f hf x hx hxf
        exact (mem_missed.mp (sub f hf)).2 x hxf hx
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_missed.mp (sub f hf)).1
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · obtain ⟨ne, _⟩ := sz f (List.mem_cons_self ..)
          cases f with
          | nil => exact (ne rfl).elim
          | cons x f => exact ⟨x, List.mem_cons_self .., List.mem_append_left _ (List.mem_cons_self ..)⟩
        · by_cases h : ∀ x ∈ f, x ∉ e
          · obtain ⟨x, hx, hy⟩ := c f (mem_missed.mpr ⟨hf, h⟩)
            exact ⟨x, hx, List.mem_append_right _ hy⟩
          · have : ∃ x ∈ f, x ∈ e := by
              apply Classical.byContradiction
              intro k
              exact h fun x hx hd => k ⟨x, hx, hd⟩
            obtain ⟨x, hx, hd⟩ := this
            exact ⟨x, hx, List.mem_append_left _ hd⟩
      · have := (sz e (List.mem_cons_self ..)).2
        simp only [List.length_append, List.length_cons]
        omega

/-! ### Exact minima -/

/-- Duplicate removal keeping the last occurrence. -/
def dd : List Nat → List Nat
  | [] => []
  | a :: l => if a ∈ dd l then dd l else a :: dd l

theorem mem_dd {x : Nat} : ∀ {l : List Nat}, x ∈ dd l ↔ x ∈ l
  | [] => by simp [dd]
  | a :: l => by
    by_cases h : a ∈ dd l
    · simp only [dd, h, ite_true, List.mem_cons]
      constructor
      · intro hx; exact Or.inr (mem_dd.mp hx)
      · rintro (rfl | hx)
        · exact h
        · exact mem_dd.mpr hx
    · simp only [dd, h, ite_false, List.mem_cons, mem_dd]

theorem dd_nodup : ∀ l : List Nat, (dd l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    by_cases h : a ∈ dd l
    · simp only [dd, h, ite_true]; exact dd_nodup l
    · simp only [dd, h, ite_false]; exact List.nodup_cons.mpr ⟨h, dd_nodup l⟩

theorem dd_length : ∀ l : List Nat, (dd l).length ≤ l.length
  | [] => by simp [dd]
  | a :: l => by
    have := dd_length l
    by_cases h : a ∈ dd l
    · simp only [dd, h, ite_true, List.length_cons]; omega
    · simp only [dd, h, ite_false, List.length_cons]; omega

theorem exists_cover (R : List (List Nat)) (h : ∀ e ∈ R, e ≠ []) :
    ∃ n, ∃ C, C.Nodup ∧ Covers C R ∧ C.length = n := by
  refine ⟨_, dd R.flatten, ?_, ?_, rfl⟩
  · exact dd_nodup _
  · intro e he
    cases e with
    | nil => exact (h _ he rfl).elim
    | cons x e =>
      refine ⟨x, List.mem_cons_self .., ?_⟩
      exact mem_dd.mpr (List.mem_flatten.mpr ⟨_, he, List.mem_cons_self ..⟩)

/-- Shortest cover; equals 0 by convention when some row is empty. -/
noncomputable def tau (R : List (List Nat)) : Nat :=
  if h : ∀ e ∈ R, e ≠ [] then Classical.choose (Erdos1206.Divisors.least (exists_cover R h)) else 0

theorem tau_spec {R : List (List Nat)} (h : ∀ e ∈ R, e ≠ []) :
    (∃ C, C.Nodup ∧ Covers C R ∧ C.length = tau R) ∧
      ∀ C, Covers C R → tau R ≤ C.length := by
  have s := Classical.choose_spec (Erdos1206.Divisors.least (exists_cover R h))
  have ev : tau R = Classical.choose (Erdos1206.Divisors.least (exists_cover R h)) := by
    unfold tau; split
    · rfl
    · contradiction
  rw [ev]
  refine ⟨s.1, fun C c => ?_⟩
  -- dedupe C to a nodup cover of no larger length
  have c' : Covers (dd C) R :=
    covers_mono c (fun x hx => mem_dd.mpr hx)
  refine Nat.le_trans (s.2 _ ⟨_, dd_nodup _, c', rfl⟩) ?_
  exact dd_length C

/-- (236) with explicit witnesses. Let a = τ(I ++ T) − τ(I).
Lower: some inclusion-minimal cover D of I and some matching P among the rows
of T missed by D (indeed *every* such matching) satisfy |D| − τ(I) + |P| ≤ a.
Upper: for *every* cover D of I there is a matching P among the rows missed
by D with a ≤ |D| − τ(I) + 4|P|, hence a ≤ 4(|D| − τ(I) + |P|).
Together with ν ≤ τ this is M ≤ a ≤ 4M. -/
theorem increment_bounds {I T : List (List Nat)} (hi : ∀ e ∈ I, e ≠ [])
    (ht : ∀ e ∈ T, e ≠ [] ∧ e.length ≤ 4) :
    (∃ D, Minimal D I ∧ ∀ P, Matching P → (∀ e ∈ P, e ∈ missed T D) →
        D.length + P.length ≤ tau (I ++ T)) ∧
    (∀ D, Covers D I → ∃ P, Matching P ∧ (∀ e ∈ P, e ∈ missed T D) ∧
        tau (I ++ T) ≤ D.length + 4 * P.length) ∧
    tau I ≤ tau (I ++ T) := by
  have hj : ∀ e ∈ I ++ T, e ≠ [] := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hi e h
    · exact (ht e h).1
  obtain ⟨⟨C, nd, cc, len⟩, _⟩ := tau_spec hj
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨D, E, _, md, ce, le⟩ := split cc nd
    refine ⟨D, md, fun P m sub => ?_⟩
    have : P.length ≤ E.length := matching_le m (fun e he => ce e (sub e he))
    omega
  · intro D cd
    obtain ⟨P, E, m, sub, ce, le⟩ := greedy _ (missed T D) (Nat.le_refl _)
      (fun e he => ht e (mem_missed.mp he).1)
    refine ⟨P, m, sub, ?_⟩
    have := (tau_spec hj).2 _ (combine cd ce)
    simp only [List.length_append] at this
    omega
  · exact Nat.le_trans ((tau_spec hi).2 C (covers_append.mp cc).1) (Nat.le_of_eq len)

end Erdos1206.MinimalCover
