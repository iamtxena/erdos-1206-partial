/-!
Independent sets by conditional expectations, without a probability library.

In a hypergraph with distinct vertices on each edge of size 1 to 4, mark
each vertex with probability w(x)/m, then remove one vertex per marked edge.
Multiplying expected counts by m^4 lets us round the probabilities one
at a time using only natural numbers.
-/
namespace Erdos1206.Selection

abbrev Edges := List (List Nat)

def Valid (E : Edges) : Prop :=
  ∀ e ∈ E, e.Nodup ∧ e ≠ [] ∧ e.length ≤ 4

def Avoids (A : List Nat) (E : Edges) : Prop := ∀ e ∈ E, ¬ e ⊆ A

def weight (w : Nat → Nat) (e : List Nat) := (e.map w).prod

def cost (m : Nat) (w : Nat → Nat) (E : Edges) :=
  (E.map fun e => m^(4-e.length) * weight w e).sum

def budget (m : Nat) (E : Edges) := cost m (fun _ => 1) E

private def gain (m : Nat) (w : Nat → Nat) (V : List Nat) :=
  m^3 * (V.map w).sum

private def set (w : Nat → Nat) (x v y : Nat) := if y = x then v else w y

private theorem unaffected (w : Nat → Nat) (x v : Nat) (e : List Nat) (h : x ∉ e) :
    weight (set w x v) e = weight w e := by
  unfold weight
  rw [List.map_congr_left (f := set w x v) (g := w)
    (fun y hy => ite_eq_right (show y ≠ x by intro he; exact h (he ▸ hy)))]

private theorem split_weight (m r : Nat) (w : Nat → Nat) (x : Nat) (hx : w x = r)
    (e : List Nat) (he : e.Nodup) :
    r * weight (set w x (m+r)) e + m * weight (set w x 0) e = (m+r) * weight w e := by
  induction e with
  | nil => simp [weight]; omega
  | cons a e ih =>
    obtain ⟨ha, he⟩ := List.nodup_cons.mp he
    have hc (v : Nat → Nat) : weight v (a::e) = v a * weight v e := by simp [weight]
    rw [hc, hc, hc]
    by_cases h : a = x
    · subst a
      rw [unaffected _ _ _ _ ha, unaffected _ _ _ _ ha]
      simp [set, hx]; grind
    · have h1 (v : Nat) : set w x v a = w a := ite_eq_right h
      rw [h1,h1]
      have := congrArg (w a * ·) (ih he)
      grind

private theorem split_cost (m r : Nat) (w : Nat → Nat) (x : Nat) (hx : w x = r)
    (E : Edges) (h : Valid E) :
    r * cost (m+r) (set w x (m+r)) E + m * cost (m+r) (set w x 0) E =
    (m+r) * cost (m+r) w E := by
  induction E with
  | nil => simp [cost]
  | cons e E ih =>
    have h1 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have h2 := split_weight m r w x hx e (h e List.mem_cons_self).1
    have hc (v : Nat → Nat) : cost (m+r) v (e::E) =
        (m+r)^(4-e.length)*weight v e + cost (m+r) v E := by simp [cost]
    rw [hc, hc, hc]
    have := congrArg ((m+r)^(4-e.length) * ·) h2
    grind

private theorem split_gain (m r : Nat) (w : Nat → Nat) (x : Nat) (hx : w x = r)
    (V : List Nat) :
    r * gain (m+r) (set w x (m+r)) V + m * gain (m+r) (set w x 0) V =
    (m+r) * gain (m+r) w V := by
  have hs : r * (V.map (set w x (m+r))).sum + m * (V.map (set w x 0)).sum =
      (m+r) * (V.map w).sum := by
    induction V with
    | nil => simp
    | cons a V ih =>
      have h : r * set w x (m+r) a + m * set w x 0 a = (m+r) * w a := by
        by_cases he : a = x <;> simp [set, he, hx] <;> grind
      simp only [List.map_cons, List.sum_cons]
      grind
  unfold gain
  have := congrArg ((m+r)^3 * ·) hs
  grind

private theorem round (M : Nat) (V : List Nat) (E : Edges) (h : Valid E)
    (l : List Nat) (hl : l.Nodup) (w : Nat → Nat) (hw : ∀ x ∈ l, w x ≤ M) :
    ∃ v : Nat → Nat, (∀ x ∈ l, v x = 0 ∨ v x = M) ∧ (∀ x, x ∉ l → v x = w x) ∧
      gain M w V + cost M v E ≤ gain M v V + cost M w E := by
  induction l generalizing w with
  | nil => exact ⟨w, by simp⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le (hw x List.mem_cons_self)
    rw [Nat.add_comm] at he
    have step : ∃ t, (t = 0 ∨ t = M) ∧
        gain M w V + cost M (set w x t) E ≤
        gain M (set w x t) V + cost M w E := by
      by_cases h0 : gain M w V + cost M (set w x 0) E ≤
          gain M (set w x 0) V + cost M w E
      · exact ⟨0, Or.inl rfl, h0⟩
      refine ⟨M, Or.inr rfl, ?_⟩
      have hr : 0 < w x := by
        apply Nat.lt_of_not_ge
        intro hle
        have ez : set w x 0 = w := by
          funext y
          by_cases eq : y = x
          · subst y; simp [set]; omega
          simp [set,eq]
        rw [ez] at h0
        omega
      have h1 := split_cost m (w x) w x rfl E h
      have h2 := split_gain m (w x) w x rfl V
      rw [← he] at h1 h2
      have h3 := Nat.mul_le_mul_left m (Nat.le_of_not_ge h0)
      rw [Nat.mul_add, Nat.mul_add] at h3
      apply Nat.le_of_mul_le_mul_left _ hr
      rw [show ∀ n : Nat, M*n = m*n + w x*n from fun n => by rw [← Nat.add_mul,← he]] at h1 h2
      rw [Nat.mul_add,Nat.mul_add]
      omega
    obtain ⟨t, ht, hstep⟩ := step
    have htail (y : Nat) (hy : y ∈ l) : set w x t y ≤ M := by
      have hne : y ≠ x := fun he => hx (he ▸ hy)
      simpa [set,hne] using hw y (List.mem_cons_of_mem _ hy)
    obtain ⟨v,hv,he,hb⟩ := ih hl (set w x t) htail
    refine ⟨v, ?_, ?_, by omega⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rwa [he _ hx, show set w _ t _ = t from ite_eq_left rfl]
      · exact hv y hy
    · intro y hy
      simp only [List.mem_cons, not_or] at hy
      rw [he _ hy.2]
      exact ite_eq_right hy.1

private theorem marked (m : Nat) (w : Nat → Nat) (V : List Nat)
    (hw : ∀ x ∈ V, w x = 0 ∨ w x = m) (hm : 0 < m) :
    gain m w V = m^4 * (V.filter fun x => w x = m).length := by
  have hs : (V.map w).sum = m * (V.filter fun x => w x = m).length := by
    induction V with
    | nil => simp
    | cons a V ih =>
      have := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      rcases hw a List.mem_cons_self with h | h
      · simp [h, Nat.ne_of_lt hm, this]
      · simp [h, this, Nat.mul_add, Nat.add_comm]
  unfold gain
  rw [hs, ← Nat.mul_assoc, ← Nat.pow_succ]

private theorem full_weight (m : Nat) (w : Nat → Nat) (e : List Nat)
    (h : ∀ x ∈ e, w x = m) : weight w e = m^e.length := by
  induction e with
  | nil => simp [weight]
  | cons a e ih =>
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [weight, List.map_cons, List.prod_cons, List.length_cons] at this ⊢
    rw [h a List.mem_cons_self, this, Nat.pow_succ, Nat.mul_comm]

private theorem delete (m : Nat) (w : Nat → Nat) (E : Edges) (h : Valid E)
    (A : List Nat) (ha : A.Nodup) (hw : ∀ x ∈ A, w x = m) :
    ∃ B : List Nat, B.Nodup ∧ B ⊆ A ∧ Avoids B E ∧
      m^4 * A.length ≤ m^4 * B.length + cost m w E := by
  induction E with
  | nil => exact ⟨A, ha, fun _ h => h, by simp [Avoids], by simp [cost]⟩
  | cons e E ih =>
    obtain ⟨B,hb,hsub,hav,hbnd⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have hc : cost m w (e::E) = m^(4-e.length) * weight w e + cost m w E := by simp [cost]
    rw [hc]
    by_cases he : e ⊆ B
    · obtain ⟨_,hne,hlen⟩ := h e List.mem_cons_self
      rw [full_weight m w e (fun x hx => hw x (hsub (he hx))),
        ← Nat.pow_add, Nat.sub_add_cancel hlen]
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
      refine ⟨B.erase x, hb.erase x, fun _ hy => hsub (List.mem_of_mem_erase hy), ?_, ?_⟩
      · intro f hf hs
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hb.not_mem_erase (hs hx)
        · exact hav f hf (fun _ hy => List.mem_of_mem_erase (hs hy))
      · have hl : B.length = (B.erase x).length + 1 := by
          rw [List.length_erase_of_mem (he hx)]
          have := List.length_pos_of_mem (he hx)
          omega
        rw [hl, Nat.mul_add, Nat.mul_one] at hbnd
        omega
    · refine ⟨B,hb,hsub,?_,by omega⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · exact hav f hf

/-- Conditional expectation with arbitrary rational marking probabilities
w(x)/m. The integer objective is multiplied by m⁴. -/
theorem select_weighted (m : Nat) (hm : 0 < m) (V : List Nat) (hd : V.Nodup)
    (E : Edges) (h : Valid E) (w : Nat → Nat) (hw : ∀ x ∈ V, w x ≤ m) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ Avoids A E ∧
      m^3 * (V.map w).sum ≤ m^4 * A.length + cost m w E := by
  obtain ⟨v,hv,_,hcost⟩ := round m V E h V hd w hw
  rw [marked _ v V hv hm] at hcost
  obtain ⟨A,ha,hs,hav,hb⟩ := delete m v E h (V.filter fun x => v x = m)
    (hd.sublist List.filter_sublist) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  unfold gain at hcost
  exact ⟨A,ha,fun _ hx => (List.mem_filter.mp (hs hx)).1,hav,by omega⟩

private theorem select_ratio (m r : Nat) (hr : 0 < r) (hm : r ≤ m) (V : List Nat) (hd : V.Nodup)
    (E : Edges) (h : Valid E) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ Avoids A E ∧
      m^3 * r * V.length ≤ m^4 * A.length + cost m (fun _ => r) E := by
  have hsum (V : List Nat) : (V.map (fun _ => r)).sum = r*V.length := by
    induction V with
    | nil => simp
    | cons a V ih => simp [ih, Nat.add_comm,Nat.mul_succ]
  rw [Nat.mul_assoc,← hsum]
  exact select_weighted m (by omega) V hd E h _ (fun _ _ => hm)

theorem select (m : Nat) (hm : 0 < m) (V : List Nat) (hd : V.Nodup)
    (E : Edges) (h : Valid E) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ Avoids A E ∧
      m^3 * V.length ≤ m^4 * A.length + budget m E := by
  simpa only [Nat.mul_one,budget] using select_ratio m 1 (by decide) hm V hd E h

/-- Distinct quadruples have no correction to the fourth-power cost. -/
theorem four_uniform (m r : Nat) (hr : 0 < r) (hm : r ≤ m) (V : List Nat) (hd : V.Nodup)
    (E : Edges) (h : ∀ e ∈ E, e.Nodup ∧ e.length = 4) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ Avoids A E ∧
      m^3 * r * V.length ≤ m^4 * A.length + r^4*E.length := by
  have valid : Valid E := by
    intro e he
    obtain ⟨hd,hl⟩ := h e he
    exact ⟨hd,by intro hz; rw [hz] at hl; contradiction,by omega⟩
  have eq : cost m (fun _ => r) E = r^4*E.length := by
    clear valid
    induction E with
    | nil => simp [cost]
    | cons e E ih =>
      have t := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
      have he := (h e (.head _)).2
      have hw := full_weight r (fun _ => r) e (fun _ _ => rfl)
      simp only [cost,List.map_cons,List.sum_cons,hw,he,List.length_cons,Nat.mul_succ] at t ⊢
      simp [t,Nat.add_comm]
  rw [← eq]
  exact select_ratio m r hr hm V hd E valid

/-- A property obtainable by forbidding edges with total budget at most b. -/
def Enforce (m b : Nat) (P : List Nat → Prop) : Prop :=
  ∃ E, Valid E ∧ budget m E ≤ b ∧ ∀ A, Avoids A E → P A

variable {m b c : Nat} {P Q : List Nat → Prop}

theorem Enforce.empty (h : ∀ A, P A) : Enforce m b P :=
  ⟨[], by simp [Valid], by simp [budget, cost], fun A _ => h A⟩

theorem Enforce.mono (h : Enforce m b P) (hbc : b ≤ c) (hp : ∀ A, P A → Q A) :
    Enforce m c Q := by
  obtain ⟨E,he,hb,hp'⟩ := h
  exact ⟨E,he,Nat.le_trans hb hbc,fun A ha => hp A (hp' A ha)⟩

theorem Enforce.both (h : Enforce m b P) (h' : Enforce m c Q) :
    Enforce m (b+c) (fun A => P A ∧ Q A) := by
  obtain ⟨E,he,hb,hp⟩ := h
  obtain ⟨F,hf,hc,hq⟩ := h'
  refine ⟨E++F,?_,?_,?_⟩
  · intro e hae
    rcases List.mem_append.mp hae with ha | ha
    · exact he e ha
    · exact hf e ha
  · simpa only [budget, cost, List.map_append, List.sum_append] using Nat.add_le_add hb hc
  · intro A ha
    exact ⟨hp A (fun e h => ha e (List.mem_append.mpr (Or.inl h))),
      hq A (fun f h => ha f (List.mem_append.mpr (Or.inr h)))⟩

theorem Enforce.forall_mem {α : Type} (l : List α) (R : α → List Nat → Prop)
    (h : ∀ x ∈ l, Enforce m b (R x)) :
    Enforce m (l.length*b) (fun A => ∀ x ∈ l, R x A) := by
  induction l with
  | nil => exact Enforce.empty (by simp)
  | cons a l ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    apply (ht.both (h a List.mem_cons_self)).mono (by rw [List.length_cons, Nat.succ_mul]; omega)
    intro A ha x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha.2
    · exact ha.1 x hx

theorem Enforce.edge (e : List Nat) (hd : e.Nodup) (hne : e ≠ []) (hl : e.length ≤ 4) :
    Enforce m (m^(4-e.length)) (fun A => ¬ e ⊆ A) := by
  have hw (l : List Nat) : weight (fun _ => 1) l = 1 := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [weight] at ih ⊢; exact ih
  exact ⟨[e],by simp [Valid, hd, hne, hl], by simp [budget, cost, hw],
    fun A ha => ha e List.mem_cons_self⟩

theorem Enforce.select (h : Enforce m b P) (hm : 0 < m) (V : List Nat) (hd : V.Nodup) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ P A ∧ m^3 * V.length ≤ m^4 * A.length + b := by
  obtain ⟨E,he,hb,hp⟩ := h
  obtain ⟨A,ha,hs,hav,hsize⟩ := Selection.select m hm V hd E he
  exact ⟨A,ha,hs,hp A hav,by omega⟩

end Erdos1206.Selection
