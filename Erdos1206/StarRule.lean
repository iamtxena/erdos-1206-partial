import Erdos1206.MinimalCover

/-!
Round 76 (Claude). Finite facts behind R75's `can_force` (Astra_38_notes §9),
for an abstract hypergraph of rows on Nat, using `MinimalCover.tau`.

* `tau_le_cover_missed`: for ANY rows T and ANY cover D of I,
  τ(I ++ T) ≤ |D| + |missed T D|; `tau_eq_min_matching` adds that the
  minimum is attained (by an optimal joint cover, with nothing missed).
  This is the exact formula τ(I ∪ M) = min_D (|D| + #missed) used for a
  fixed matching M.
* `tau_le_star`: one point v pays for all rows through it:
  τ(R) ≤ 1 + τ(rows of R avoiding v).
* `tau_add_isolated`: a nonempty row e disjoint from every row of R
  costs exactly one more: 1 + τ(R) ≤ τ(e :: R).
* `star_rule`: if every row of R meeting e passes through v ∈ e, then
  τ(e :: R) = 1 + τ(rows of R disjoint from e)  (first rule of can_force).
* `dominate`: the exchange (second) rule: τ(I ++ e :: M₀) ≤ τ(I ++ f :: M₀)
  when f avoids M₀ and each v ∈ f has w ∈ e with A(v) ∩ I ⊆ A(w).
-/
namespace Erdos1206.MinimalCover.Star

abbrev Rows := List (List Nat)

theorem nonempty_append {I T : Rows} (hi : ∀ e ∈ I, e ≠ []) (ht : ∀ e ∈ T, e ≠ []) :
    ∀ e ∈ I ++ T, e ≠ [] := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hi e h
  · exact ht e h

/-- Heads of nonempty rows cover them. -/
theorem heads_cover {R : Rows} (h : ∀ e ∈ R, e ≠ []) :
    Covers (R.map fun e => e.headD 0) R := by
  intro e he
  cases e with
  | nil => exact (h _ he rfl).elim
  | cons x e =>
    exact ⟨x, List.mem_cons_self .., List.mem_map.mpr ⟨x :: e, he, rfl⟩⟩

/-- Any cover of I, completed by one point per missed row, is joint. -/
theorem tau_le_cover_missed {I T : Rows} (hi : ∀ e ∈ I, e ≠ []) (ht : ∀ e ∈ T, e ≠ [])
    {D : List Nat} (hd : Covers D I) :
    tau (I ++ T) ≤ D.length + (missed T D).length := by
  have hm : ∀ e ∈ missed T D, e ≠ [] := fun e he => ht e (mem_missed.mp he).1
  have c := combine hd (heads_cover hm)
  have := (tau_spec (nonempty_append hi ht)).2 _ c
  simpa [List.length_append, List.length_map] using this

/-- The exact formula: the minimum over covers D of I of |D| + #missed is τ(I ++ T),
attained with no missed rows. -/
theorem tau_eq_min_matching {I T : Rows} (hi : ∀ e ∈ I, e ≠ []) (ht : ∀ e ∈ T, e ≠ []) :
    (∀ D, Covers D I → tau (I ++ T) ≤ D.length + (missed T D).length) ∧
    ∃ D, Covers D I ∧ D.length + (missed T D).length = tau (I ++ T) := by
  refine ⟨fun D hd => tau_le_cover_missed hi ht hd, ?_⟩
  obtain ⟨⟨C, _, cc, len⟩, _⟩ := tau_spec (nonempty_append hi ht)
  obtain ⟨ci, ct⟩ := covers_append.mp cc
  refine ⟨C, ci, ?_⟩
  have : missed T C = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨er, dis⟩ := mem_missed.mp he
    obtain ⟨x, hx, hc⟩ := ct e er
    exact dis x hx hc
  simp [this, len]

/-- One point pays for its whole star. -/
theorem tau_le_star {R : Rows} (h : ∀ e ∈ R, e ≠ []) (v : Nat) :
    tau R ≤ 1 + tau (R.filter fun f => decide (v ∉ f)) := by
  have h' : ∀ e ∈ R.filter (fun f => decide (v ∉ f)), e ≠ [] :=
    fun e he => h e (List.mem_filter.mp he).1
  obtain ⟨⟨C, _, cc, len⟩, _⟩ := tau_spec h'
  have c : Covers (v :: C) R := by
    intro e he
    by_cases hv : v ∈ e
    · exact ⟨v, hv, List.mem_cons_self ..⟩
    · obtain ⟨x, hx, hc⟩ := cc e (List.mem_filter.mpr ⟨he, by simp [hv]⟩)
      exact ⟨x, hx, List.mem_cons_of_mem _ hc⟩
  have := (tau_spec h).2 _ c
  simp only [List.length_cons] at this
  omega

/-- An isolated nonempty row costs one extra point. -/
theorem tau_add_isolated {R : Rows} {e : List Nat} (hR : ∀ f ∈ R, f ≠ []) (he : e ≠ [])
    (dis : ∀ f ∈ R, ∀ x ∈ e, x ∉ f) : 1 + tau R ≤ tau (e :: R) := by
  have h : ∀ f ∈ e :: R, f ≠ [] := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact he
    · exact hR f hf
  obtain ⟨⟨C, _, cc, len⟩, _⟩ := tau_spec h
  obtain ⟨x, hx, hc⟩ := cc e (List.mem_cons_self ..)
  have c : Covers (C.erase x) R := by
    intro f hf
    obtain ⟨y, hy, hyc⟩ := cc f (List.mem_cons_of_mem _ hf)
    have ne : y ≠ x := by
      rintro rfl
      exact dis f hf y hx hy
    exact ⟨y, hy, (List.mem_erase_of_ne ne).mpr hyc⟩
  have := (tau_spec hR).2 _ c
  rw [List.length_erase_of_mem hc] at this
  have : 0 < C.length := List.length_pos_of_mem hc
  omega

/-- The star rule of `can_force`: if every row of R meeting e contains v ∈ e,
then e costs exactly one point and its whole neighbourhood disappears. -/
theorem star_rule {R : Rows} {e : List Nat} {v : Nat} (hR : ∀ f ∈ R, f ≠ []) (hv : v ∈ e)
    (star : ∀ f ∈ R, (∃ x ∈ e, x ∈ f) → v ∈ f) :
    tau (e :: R) = 1 + tau (R.filter fun f => decide (∀ x ∈ e, x ∉ f)) := by
  have he : e ≠ [] := List.ne_nil_of_mem hv
  -- the two filters agree
  have eq : (R.filter fun f => decide (∀ x ∈ e, x ∉ f)) = R.filter fun f => decide (v ∉ f) := by
    apply List.filter_congr
    intro f hf
    by_cases h1 : v ∈ f
    · have : ¬ ∀ x ∈ e, x ∉ f := fun k => k v hv h1
      simp [h1, this]
    · have : ∀ x ∈ e, x ∉ f := fun x hx hxf => h1 (star f hf ⟨x, hx, hxf⟩)
      rw [decide_eq_true this, decide_eq_true h1]
  have hall : ∀ f ∈ e :: R, f ≠ [] := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact he
    · exact hR f hf
  apply Nat.le_antisymm
  · -- v covers e and every row through v
    have := tau_le_star hall v
    have fe : ((e :: R).filter fun f => decide (v ∉ f)) = R.filter fun f => decide (v ∉ f) := by
      simp [hv]
    rw [fe, ← eq] at this
    exact this
  · -- monotonicity: rows disjoint from e form a sublist, and e is isolated from them
    have hF : ∀ f ∈ R.filter (fun f => decide (∀ x ∈ e, x ∉ f)), f ≠ [] :=
      fun f hf => hR f (List.mem_filter.mp hf).1
    have dis : ∀ f ∈ R.filter (fun f => decide (∀ x ∈ e, x ∉ f)), ∀ x ∈ e, x ∉ f := by
      intro f hf x hx
      have := (List.mem_filter.mp hf).2
      simp only [decide_eq_true_eq] at this
      exact this x hx
    have i1 := tau_add_isolated hF he dis
    -- τ(e :: filter) ≤ τ(e :: R) since any cover of e :: R covers e :: filter
    obtain ⟨⟨C, _, cc, len⟩, _⟩ := tau_spec hall
    have hall' : ∀ f ∈ e :: R.filter (fun f => decide (∀ x ∈ e, x ∉ f)), f ≠ [] := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · exact hF f hf
    have c : Covers C (e :: R.filter fun f => decide (∀ x ∈ e, x ∉ f)) := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact cc f (List.mem_cons_self ..)
      · exact cc f (List.mem_cons_of_mem _ (List.mem_filter.mp hf).1)
    have := (tau_spec hall').2 _ c
    omega

/-- The domination rule of `can_force`: replacing a selected row e by f never lowers
the cover number when f avoids the other selected rows and every point of f is
dominated, on the required rows I, by some point of e. -/
theorem dominate {I M₀ : Rows} {e f : List Nat} (hI : ∀ g ∈ I, g ≠ [])
    (hM : ∀ g ∈ M₀, g ≠ []) (he : e ≠ []) (hf : f ≠ [])
    (disf : ∀ g ∈ M₀, ∀ x ∈ f, x ∉ g)
    (dom : ∀ v ∈ f, ∃ w ∈ e, ∀ g ∈ I, v ∈ g → w ∈ g) :
    tau (I ++ e :: M₀) ≤ tau (I ++ f :: M₀) := by
  have ne : ∀ (x : List Nat), x ≠ [] → ∀ g ∈ I ++ x :: M₀, g ≠ [] := by
    intro x hx g hg
    rcases List.mem_append.mp hg with h | h
    · exact hI g h
    · rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact hM g h
  obtain ⟨⟨C, _, cc, len⟩, _⟩ := tau_spec (ne f hf)
  obtain ⟨v, hvf, hvc⟩ := cc f (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨w, hwe, hw⟩ := dom v hvf
  have c : Covers (w :: C.erase v) (I ++ e :: M₀) := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨x, hx, hxc⟩ := cc g (List.mem_append_left _ h)
      by_cases xv : x = v
      · subst xv; exact ⟨w, hw g h hx, List.mem_cons_self ..⟩
      · exact ⟨x, hx, List.mem_cons_of_mem _ ((List.mem_erase_of_ne xv).mpr hxc)⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨w, hwe, List.mem_cons_self ..⟩
      · obtain ⟨x, hx, hxc⟩ := cc g (List.mem_append_right _ (List.mem_cons_of_mem _ h))
        have xv : x ≠ v := by
          rintro rfl
          exact disf g h x hvf hx
        exact ⟨x, hx, List.mem_cons_of_mem _ ((List.mem_erase_of_ne xv).mpr hxc)⟩
  have := (tau_spec (ne e he)).2 _ c
  rw [List.length_cons, List.length_erase_of_mem hvc] at this
  have : 0 < C.length := List.length_pos_of_mem hvc
  omega

end Erdos1206.MinimalCover.Star
