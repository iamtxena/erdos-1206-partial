import Erdos1206.Conic

/-!
Large sets of triples (t,x,y) with t squarefree and t max(x,y)² ≤ H.
Each geometric block of t contributes a constant times H triples.
-/
namespace Erdos1206.Blocks

variable {α β : Type} {P P' : α → Prop} {Q : β → Prop} {a b : Nat}

def Many (P : α → Prop) (n : Nat) :=
  ∃ l : List α, l.Nodup ∧ n ≤ l.length ∧ ∀ x ∈ l, P x

theorem Many.le_count (h : Many P a) (hc : Count P b) : a ≤ b := by
  obtain ⟨l,hd,hl,h⟩ := h
  obtain ⟨s,hs,hc⟩ := hc
  exact Nat.le_trans hl (Nat.le_trans (hd.length_le_of_subset (fun {_} hx => hc _ (h _ hx))) hs)

theorem Many.map (h : Many P a) (f : α → β) (hf : ∀ x, P x → Q (f x))
    (hi : ∀ x, P x → ∀ y, P y → f x = f y → x = y) : Many Q a := by
  obtain ⟨l,hd,hl,h⟩ := h
  refine ⟨l.map f,?_,by simpa,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi' hj' hij
    simp only [List.length_map] at hi' hj'
    simp only [List.getElem_map]
    exact fun he => List.pairwise_iff_getElem.mp hd i j hi' hj' hij
      (hi _ (h _ (List.getElem_mem hi')) _ (h _ (List.getElem_mem hj')) he)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hf _ (h _ hx)

theorem Many.mono (h : Many P a) (hle : b ≤ a) (hp : ∀ x, P x → P' x) : Many P' b := by
  obtain ⟨l,hd,hl,h⟩ := h
  exact ⟨l,hd,Nat.le_trans hle hl,fun x hx => hp _ (h x hx)⟩

theorem combine (h : Many P a) (h' : Many P' b)
    (dis : ∀ x, P x → P' x → False) : Many (fun x => P x ∨ P' x) (a+b) := by
  obtain ⟨l,hd,hl,h⟩ := h
  obtain ⟨s,hd',hs,h'⟩ := h'
  refine ⟨l++s,List.nodup_append.mpr ⟨hd,hd',?_⟩,by rw [List.length_append]; omega,?_⟩
  · rintro x hx _ hy rfl
    exact dis x (h _ hx) (h' _ hy)
  · exact fun x hx => (List.mem_append.mp hx).imp (h x) (h' x)

private theorem prod_aux (l : List α) (hd : l.Nodup) (h : Many Q b) :
    Many (fun z : α × β => z.1 ∈ l ∧ Q z.2) (l.length*b) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    have hu : Many (fun z : α × β => z.1 = x ∧ Q z.2) b :=
      h.map (fun y => (x,y)) (fun y hy => ⟨rfl,hy⟩) (by simp)
    rw [List.length_cons,Nat.succ_mul]
    apply (combine (ih hd) hu (fun _ hz he => hx (he.1 ▸ hz.1))).mono (Nat.le_refl _)
    rintro z (h | h)
    · exact ⟨List.mem_cons_of_mem _ h.1,h.2⟩
    · exact ⟨List.mem_cons.mpr (Or.inl h.1),h.2⟩

theorem prod (h : Many P a) (h' : Many Q b) :
    Many (fun z : α × β => P z.1 ∧ Q z.2) (a*b) := by
  obtain ⟨l,hd,hl,h⟩ := h
  exact (prod_aux l hd h').mono (Nat.mul_le_mul_right _ hl) fun _ hx => ⟨h _ hx.1,hx.2⟩

-- For k ≥ 2, the sum of floor(T/d²) over 2 ≤ d ≤ k is ≤ 3T/4 − T/k.
-- Use 1/d² ≤ 1/(d-1) − 1/d for d ≥ 3.
private theorem square_cover (T k : Nat) (hk : 2 ≤ k) :
    ∃ l : List Nat, 4*k*l.length + 4*T ≤ 3*k*T ∧
      ∀ n, 0 < n → n ≤ T → ∀ d, 2 ≤ d → d ≤ k → d*d ∣ n → n ∈ l := by
  have aux (d : Nat) (hd : 0 < d) :
      ∃ s : List Nat, d*d*s.length ≤ T ∧ ∀ n, 0 < n → n ≤ T → d*d ∣ n → n ∈ s := by
    refine ⟨(List.range' 1 (T/(d*d))).map (fun i => d*d*i),?_,?_⟩
    · rw [List.length_map,List.length_range']
      exact Nat.mul_div_le _ _
    rintro _ hn ht ⟨i,rfl⟩
    have := (Nat.le_div_iff_mul_le (Nat.mul_pos hd hd)).mpr
      (show i*(d*d) ≤ T by rwa [Nat.mul_comm])
    have := Nat.pos_of_mul_pos_left hn
    exact List.mem_map.mpr ⟨i,List.mem_range'_1.mpr (by omega),rfl⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨s,hs,hdiv⟩ := aux k (by omega)
    by_cases h : k = 2
    · subst k
      refine ⟨s,by omega,?_⟩
      intro n hn ht d hd hle
      rw [show d = 2 by omega]
      exact hdiv _ hn ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨l,hl,hcov⟩ := ih j (by omega) (by omega)
    refine ⟨l++s,?_,?_⟩
    · rw [List.length_append]
      have h1 := Nat.mul_le_mul_left (j+1) hl
      have h2 := Nat.le_trans (Nat.mul_le_mul_right s.length
        (Nat.mul_le_mul_right (j+1) (Nat.le_succ j))) hs
      apply Nat.le_of_mul_le_mul_left _ (show 0 < j by omega)
      grind
    · intro n hn ht d hd hle hx
      rcases Nat.eq_or_lt_of_le hle with he | he
      · subst d
        exact List.mem_append.mpr (Or.inr (hdiv n hn ht hx))
      · exact List.mem_append.mpr (Or.inl (hcov n hn ht d hd (by omega) hx))

private theorem block (T : Nat) (ht : 0 < T) :
    Many (fun t => T < t ∧ t ≤ 16*T ∧ Conic.Squarefree t) T := by
  open Classical in
    let P (t : Nat) := T < t ∧ t ≤ 16*T ∧ Conic.Squarefree t
    let l := (List.range' 1 (16*T)).filter fun t => decide (P t)
    have hp (x : Nat) (hx : x ∈ l) : P x := of_decide_eq_true (List.mem_filter.mp hx).2
    refine ⟨l,List.Nodup.sublist List.filter_sublist List.nodup_range',?_,hp⟩
    obtain ⟨s,hs,hcov⟩ := square_cover (16*T) (16*T) (by omega)
    have hlen : 4*s.length ≤ 3*(16*T) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*T by omega)
      grind
    have hsub : List.range' 1 (16*T) ⊆ List.range' 1 T ++ s ++ l := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := List.mem_range'_1.mp hx
      apply List.mem_append.mpr
      by_cases h : T < x
      · by_cases hf : Conic.Squarefree x
        · exact Or.inr (List.mem_filter.mpr ⟨hx,decide_eq_true (show P x from ⟨h,by omega,hf⟩)⟩)
        obtain ⟨d,hd⟩ := Classical.not_forall.mp hf
        obtain ⟨hd,hn⟩ := Classical.not_imp.mp hd
        have hdx := Nat.dvd_trans (Nat.dvd_mul_right d d) hd
        have := Nat.pos_of_dvd_of_pos hdx hx1
        have := Nat.le_of_dvd hx1 hdx
        exact Or.inl (List.mem_append.mpr (Or.inr (hcov x hx1 (by omega) d (by omega) (by omega) hd)))
      · exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_range'_1.mpr (by omega))))
    have := List.Nodup.length_le_of_subset List.nodup_range' hsub
    simp only [List.length_range',List.length_append] at this
    omega

abbrev Triple := Nat × Nat × Nat

def Inside (H : Nat) (u : Triple) : Prop :=
  0 < u.1 ∧ Conic.Squarefree u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 ∧ u.1 * (max u.2.1 u.2.2)^2 ≤ H

private theorem boxes (k R : Nat) :
    Many (fun z : Triple => z.1 ≤ 16^(k+1) ∧ Inside (16^(k+1)*R^2) z) (k*16^k*R^2) := by
  induction k generalizing R with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    have h1 := ih (4*R)
    have h2 := block (16^(k+1)) (Nat.pow_pos (by decide))
    have h3 : Many (fun x => 0 < x ∧ x ≤ R) R :=
      ⟨List.range' 1 R,List.nodup_range',by simp,fun x hx => by
        have := List.mem_range'_1.mp hx; omega⟩
    have hu := combine h1 (prod h2 (prod h3 h3)) (fun _ hx hy => Nat.not_lt_of_ge hx.1 hy.1.1)
    apply hu.mono
    · rw [Nat.pow_succ]
      grind
    rintro z (h | h)
    · rw [Nat.pow_succ _ (k+1)]
      exact ⟨by have := h.1; omega,by rw [show 16^(k+1)*16*R^2 = 16^(k+1)*(4*R)^2 by grind]; exact h.2⟩
    · obtain ⟨⟨ht,hle,hf⟩,⟨hx,hx'⟩,hy,hy'⟩ := h
      rw [Nat.pow_succ _ (k+1),Nat.mul_comm _ 16]
      exact ⟨hle,by omega,hf,hx,hy,Nat.mul_le_mul hle (Nat.pow_le_pow_left (by omega) _)⟩

theorem triples (k : Nat) : Many (Inside (16^(k+1))) (k*16^k) := by
  simpa using (boxes k 1).mono (Nat.le_refl _) (P' := Inside (16^(k+1)*1^2)) (fun _ h => h.2)

end Erdos1206.Blocks
