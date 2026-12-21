import Erdos1206.MinimalCover

/-!
Round 62. The common-distribution certificate (239) of Astra_31_notes §2,
for an abstract hypergraph of internal rows I and mixed rows T on Nat.

Data: internal subsets U with weights w_U and bounds b_U valid for every
nodup cover of I (`Valid`), and mixed matchings P ⊆ T with weights m_P.
If Σ m_P ≤ Q and every vertex has total load ≤ Q, then *every* nodup
cover D of I misses a matching P' ⊆ T with
  Σ w_U b_U + Σ m_P |P| ≤ Q (|D| + |P'|)               (`certificate`).
Hence Q(τ(I)+t) ≤ numerator gives the threshold-t test for every cover
(`certificate_test`). `row_bound` and `triangle_bound` justify the two
kinds of internal inequalities (rhs 1 and rhs 2) used by r61_mixture.
No minimax swap is used.
-/
namespace Erdos1206.MinimalCover.Mixture
open Erdos1206.MinimalCover

/-- Number of entries of D lying in U. -/
def cnt (D U : List Nat) : Nat := (D.filter (fun x => decide (x ∈ U))).length

/-- Weighted incidence count of D against weighted sets. -/
def wcnt (L : List (List Nat × Nat)) (D : List Nat) : Nat :=
  (L.map fun s => s.2 * cnt D s.1).sum

/-- Load of a vertex: total weight of the sets containing it. -/
def load (L : List (List Nat × Nat)) (v : Nat) : Nat :=
  (L.map fun s => if v ∈ s.1 then s.2 else 0).sum

theorem cnt_cons (v : Nat) (D U : List Nat) :
    cnt (v::D) U = (if v ∈ U then 1 else 0) + cnt D U := by
  unfold cnt
  by_cases h : v ∈ U <;> simp [h] <;> omega

theorem wcnt_nil (L : List (List Nat × Nat)) : wcnt L [] = 0 := by
  induction L with
  | nil => rfl
  | cons s L ih => simp_all [wcnt, cnt]

theorem wcnt_cons (L : List (List Nat × Nat)) (v : Nat) (D : List Nat) :
    wcnt L (v::D) = load L v + wcnt L D := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [wcnt, load, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, cnt_cons, Nat.mul_add]
    by_cases h : v ∈ s.1 <;> simp [h] <;> omega

/-- Double counting: Σ_U w_U |D ∩ U| = Σ_{v ∈ D} load(v). -/
theorem swap (L : List (List Nat × Nat)) : ∀ D : List Nat,
    wcnt L D = (D.map (load L)).sum := by
  intro D
  induction D with
  | nil => exact wcnt_nil L
  | cons v D ih => rw [wcnt_cons, ih]; simp

theorem sum_le_sum {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_const_le (l : List Nat) (f : Nat → Nat) (Q : Nat) (h : ∀ v, f v ≤ Q) :
    (l.map f).sum ≤ Q * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    have := h a
    omega

/-- Averaging: a weighted mean is at most the largest value (or 0). -/
theorem average {α : Type} (l : List α) (m f : α → Nat) :
    ∃ k, (k = 0 ∨ ∃ a ∈ l, k = f a) ∧
      (l.map fun a => m a * f a).sum ≤ (l.map m).sum * k := by
  induction l with
  | nil => exact ⟨0, Or.inl rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨k, hk, hs⟩ := ih
    refine ⟨max k (f a), ?_, ?_⟩
    · by_cases h : k ≤ f a
      · exact Or.inr ⟨a, List.mem_cons_self .., by omega⟩
      · rw [Nat.max_eq_left (by omega)]
        rcases hk with r | ⟨b, hb, r⟩
        · exact Or.inl r
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, r⟩
    · simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      have u : m a * f a ≤ m a * max k (f a) := Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
      have v : (l.map m).sum * k ≤ (l.map m).sum * max k (f a) :=
        Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
      omega

theorem filter_split' {β : Type} (p : β → Bool) :
    ∀ C : List β, (C.filter p).length + (C.filter (fun x => !p x)).length = C.length := by
  intro C
  induction C with
  | nil => rfl
  | cons a C ih =>
    by_cases h : p a = true
    · simp [h]; omega
    · simp [h]; omega

/-- A matching loses at most one row per point of D in its support. -/
theorem matching_split {P : List (List Nat)} (m : Matching P) (D : List Nat) :
    P.length ≤ cnt D P.flatten + (missed P D).length := by
  let hit (e : List Nat) := decide (∀ x ∈ e, x ∉ D)
  let B := P.filter (fun e => !hit e)
  have size : (missed P D).length + B.length = P.length := filter_split' hit P
  have c : Covers (D.filter (fun x => decide (x ∈ P.flatten))) B := by
    intro e he
    obtain ⟨a, u⟩ := List.mem_filter.mp he
    apply Classical.byContradiction
    intro n
    have r : hit e = true := by
      apply decide_eq_true
      intro x hx dx
      exact n ⟨x, hx, List.mem_filter.mpr
        ⟨dx, decide_eq_true (List.mem_flatten.mpr ⟨e, a, hx⟩)⟩⟩
    simp [r] at u
  have mb : Matching B := m.filter _
  have hb : B.length ≤ (D.filter (fun x => decide (x ∈ P.flatten))).length := matching_le mb c
  unfold cnt
  omega

/-- Internal bounds |D ∩ U| ≥ b valid for all nodup covers of I. -/
def Valid (I : List (List Nat)) (Us : List (List Nat × Nat × Nat)) : Prop :=
  ∀ D, Covers D I → D.Nodup → ∀ u ∈ Us, u.2.2 ≤ cnt D u.1

/-- Numerator of (239). -/
def num (Us : List (List Nat × Nat × Nat)) (Ps : List (List (List Nat) × Nat)) : Nat :=
  (Us.map fun u => u.2.1 * u.2.2).sum + (Ps.map fun p => p.2 * p.1.length).sum

def uSets (Us : List (List Nat × Nat × Nat)) : List (List Nat × Nat) :=
  Us.map fun u => (u.1, u.2.1)

def pSets (Ps : List (List (List Nat) × Nat)) : List (List Nat × Nat) :=
  Ps.map fun p => (p.1.flatten, p.2)

/-- Load condition of (239) at every vertex. -/
def Loads (Us : List (List Nat × Nat × Nat)) (Ps : List (List (List Nat) × Nat)) (Q : Nat) :=
  (Ps.map (·.2)).sum ≤ Q ∧ ∀ v, load (uSets Us) v + load (pSets Ps) v ≤ Q

/-- Before taking a maximum, the same numerator bounds the
payoff of the specified matching weights against every cover. -/
theorem payoff_bound {I T : List (List Nat)} {Us : List (List Nat × Nat × Nat)}
    {Ps : List (List (List Nat) × Nat)} {Q : Nat}
    (hv : Valid I Us) (hp : ∀ p ∈ Ps, Matching p.1 ∧ ∀ e ∈ p.1, e ∈ T)
    (hl : Loads Us Ps Q) (D : List Nat) (cd : Covers D I) (nd : D.Nodup) :
    num Us Ps ≤ Q * D.length + (Ps.map fun p => p.2 * (missed p.1 D).length).sum := by
  -- internal part
  have hU : (Us.map fun u => u.2.1 * u.2.2).sum ≤ wcnt (uSets Us) D := by
    have : wcnt (uSets Us) D = (Us.map fun u => u.2.1 * cnt D u.1).sum := by
      simp [wcnt, uSets, Function.comp_def]
    rw [this]
    exact sum_le_sum _ _ _ (fun u hu => Nat.mul_le_mul_left _ (hv D cd nd u hu))
  -- mixed part
  let f := fun (p : List (List Nat) × Nat) => (missed p.1 D).length
  have hP : (Ps.map fun p => p.2 * p.1.length).sum ≤
      wcnt (pSets Ps) D + (Ps.map fun p => p.2 * f p).sum := by
    have : wcnt (pSets Ps) D = (Ps.map fun p => p.2 * cnt D p.1.flatten).sum := by
      simp [wcnt, pSets, Function.comp_def]
    rw [this, ← sum_add]
    refine sum_le_sum _ _ _ (fun p hp' => ?_)
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (matching_split (hp p hp').1 D)
  have hload : wcnt (uSets Us) D + wcnt (pSets Ps) D ≤ Q * D.length := by
    rw [swap, swap, ← sum_add]
    exact sum_const_le _ _ _ hl.2
  unfold num
  exact Nat.le_trans (Nat.add_le_add hU hP)
    (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hload _)

/-- (239): every nodup cover D of I misses some matching P' ⊆ T with
numerator ≤ Q(|D| + |P'|). -/
theorem certificate {I T : List (List Nat)} {Us : List (List Nat × Nat × Nat)}
    {Ps : List (List (List Nat) × Nat)} {Q : Nat}
    (hv : Valid I Us) (hp : ∀ p ∈ Ps, Matching p.1 ∧ ∀ e ∈ p.1, e ∈ T)
    (hl : Loads Us Ps Q) (D : List Nat) (cd : Covers D I) (nd : D.Nodup) :
    ∃ P', Matching P' ∧ (∀ e ∈ P', e ∈ missed T D) ∧
      num Us Ps ≤ Q * (D.length + P'.length) := by
  have cost := payoff_bound hv hp hl D cd nd
  let f := fun (p : List (List Nat) × Nat) => (missed p.1 D).length
  obtain ⟨k, hk, hs⟩ := average Ps (·.2) f
  have hk' : (Ps.map (·.2)).sum * k ≤ Q * k := Nat.mul_le_mul_right _ hl.1
  have total : num Us Ps ≤ Q * (D.length + k) := by
    rw [Nat.mul_add]
    exact Nat.le_trans cost (Nat.add_le_add_left (Nat.le_trans hs hk') _)
  rcases hk with r | ⟨p, mp, r⟩
  · refine ⟨[], List.Pairwise.nil, by simp, ?_⟩
    rw [r] at total; simpa using total
  · refine ⟨missed p.1 D, (hp p mp).1.filter _, ?_, ?_⟩
    · intro e he
      obtain ⟨a, b⟩ := mem_missed.mp he
      exact mem_missed.mpr ⟨(hp p mp).2 e a, b⟩
    · rw [r] at total; exact total

/-- Threshold form: if Q(τ(I)+t) ≤ numerator with Q > 0, every nodup cover
D of I misses a matching P' ⊆ T with τ(I)+t ≤ |D|+|P'|. -/
theorem certificate_test {I T : List (List Nat)} {Us : List (List Nat × Nat × Nat)}
    {Ps : List (List (List Nat) × Nat)} {Q t : Nat}
    (hv : Valid I Us) (hp : ∀ p ∈ Ps, Matching p.1 ∧ ∀ e ∈ p.1, e ∈ T)
    (hl : Loads Us Ps Q) (q : 0 < Q) (big : Q * (tau I + t) ≤ num Us Ps)
    (D : List Nat) (cd : Covers D I) (nd : D.Nodup) :
    ∃ P', Matching P' ∧ (∀ e ∈ P', e ∈ missed T D) ∧ tau I + t ≤ D.length + P'.length := by
  obtain ⟨P', m, s, b⟩ := certificate hv hp hl D cd nd
  exact ⟨P', m, s, Nat.le_of_mul_le_mul_left (Nat.le_trans big b) q⟩

theorem two_le {l : List Nat} {x y : Nat} (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    2 ≤ l.length := by
  have : y ∈ l.erase x := (List.mem_erase_of_ne (Ne.symm ne)).mpr hy
  have := List.length_pos_of_mem this
  rw [List.length_erase_of_mem hx] at this
  omega

/-- Internal rows give valid bounds with rhs 1. -/
theorem row_bound {I : List (List Nat)} {D e : List Nat} (he : e ∈ I) (cd : Covers D I) :
    1 ≤ cnt D e := by
  obtain ⟨x, hx, dx⟩ := cd e he
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨dx, decide_eq_true hx⟩)

/-- Three internal rows with empty common intersection, inside U, give rhs 2. -/
theorem triangle_bound {I : List (List Nat)} {D e f g U : List Nat}
    (he : e ∈ I) (hf : f ∈ I) (hg : g ∈ I) (empty : ∀ x, ¬ (x ∈ e ∧ x ∈ f ∧ x ∈ g))
    (sub : ∀ x, x ∈ e ∨ x ∈ f ∨ x ∈ g → x ∈ U) (cd : Covers D I) :
    2 ≤ cnt D U := by
  obtain ⟨x, hx, dx⟩ := cd e he
  obtain ⟨y, hy, dy⟩ := cd f hf
  obtain ⟨z, hz, dz⟩ := cd g hg
  have mem (w : Nat) (dw : w ∈ D) (h : w ∈ e ∨ w ∈ f ∨ w ∈ g) :
      w ∈ D.filter (fun x => decide (x ∈ U)) :=
    List.mem_filter.mpr ⟨dw, decide_eq_true (sub w h)⟩
  unfold cnt
  by_cases a : x = y
  · by_cases b : x = z
    · subst a; subst b; exact (empty x ⟨hx, hy, hz⟩).elim
    · exact two_le (mem x dx (Or.inl hx)) (mem z dz (Or.inr (Or.inr hz))) b
  · exact two_le (mem x dx (Or.inl hx)) (mem y dy (Or.inr (Or.inl hy))) a

end Erdos1206.MinimalCover.Mixture
