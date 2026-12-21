import Erdos1206.Divisors

/-! Counting by covers. Repetitions in a covering list are harmless. -/
namespace Erdos1206

def Count {α : Type} (P : α → Prop) (b : Nat) : Prop :=
  ∃ l : List α, l.length ≤ b ∧ ∀ x, P x → x ∈ l

namespace Count
variable {α β : Type} {P : α → Prop} {Q : β → Prop} {a b : Nat}

theorem empty (h : ∀ x, ¬ P x) : Count P a :=
  ⟨[], Nat.zero_le _, fun x hx => False.elim (h x hx)⟩

theorem single (h : ∀ x, P x → ∀ y, P y → x = y) : Count P 1 := by
  by_cases he : ∃ x, P x
  · obtain ⟨x,hx⟩ := he
    exact ⟨[x], Nat.le_refl _, fun y hy => by rw [h x hx y hy]; simp⟩
  · exact empty fun x hx => he ⟨x,hx⟩

theorem le (h : Count P a) (hab : a ≤ b) : Count P b := by
  obtain ⟨l,hl,h⟩ := h
  exact ⟨l,Nat.le_trans hl hab,h⟩

theorem union {P' : α → Prop} (h : Count P a) (h' : Count P' b) :
    Count (fun x => P x ∨ P' x) (a+b) := by
  obtain ⟨l,hl,h⟩ := h
  obtain ⟨r,hr,h'⟩ := h'
  exact ⟨l++r, by rw [List.length_append]; omega,
    fun x hx => List.mem_append.mpr (hx.imp (h x) (h' x))⟩

theorem pull (h : Count Q a) (f : α → β) (hf : ∀ x, P x → Q (f x))
    (hi : ∀ x, P x → ∀ y, P y → f x = f y → x = y) : Count P a := by
  by_cases he : ∃ x, P x
  · obtain ⟨x,_⟩ := he
    have hg (y : β) : ∃ z, ∀ u, P u → f u = y → u = z := by
      by_cases hh : ∃ z, P z ∧ f z = y
      · obtain ⟨z,hz,rfl⟩ := hh
        exact ⟨z,fun u hu => hi u hu z hz⟩
      · exact ⟨x, fun z hz he => False.elim (hh ⟨z,hz,he⟩)⟩
    obtain ⟨l,hl,h⟩ := h
    exact ⟨l.map (fun y => Classical.choose (hg y)), by simpa,
      fun u hu => List.mem_map.mpr ⟨f u,h _ (hf u hu),(Classical.choose_spec (hg _) u hu rfl).symm⟩⟩
  · exact empty fun x hx => he ⟨x,hx⟩

theorem mono {P' : α → Prop} (h : Count P a) (hp : ∀ x, P' x → P x) : Count P' a :=
  h.pull id hp (fun _ _ _ _ he => he)

theorem index (h : Count Q a) (R : β → α → Prop)
    (hi : ∀ x, P x → ∃ i, Q i ∧ R i x)
    (hs : ∀ i, Q i → Count (fun x => P x ∧ R i x) b) : Count P (a*b) := by
  obtain ⟨l,hl,h⟩ := h
  have hc : ∀ l' : List β, Count (fun x => P x ∧ ∃ i ∈ l', Q i ∧ R i x) (l'.length*b) := by
    intro l'
    induction l' with
    | nil => exact empty (by simp)
    | cons i l' ih =>
      have hh : Count (fun x => P x ∧ Q i ∧ R i x) b := by
        by_cases hq : Q i
        · exact (hs i hq).mono (fun _ hx => ⟨hx.1,hx.2.2⟩)
        · exact empty (by simp [hq])
      rw [List.length_cons,Nat.succ_mul]
      apply (ih.union hh).mono
      rintro x ⟨hx,j,hj,hq,hr⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr ⟨hx,hq,hr⟩
      · exact Or.inl ⟨hx,j,hj,hq,hr⟩
  apply ((hc l).le (Nat.mul_le_mul_right _ hl)).mono
  intro x hx
  obtain ⟨i,hq,hr⟩ := hi x hx
  exact ⟨hx,i,h i hq,hq,hr⟩

theorem interval (n : Nat) : Count (fun x => 0 < x ∧ x ≤ n) n :=
  ⟨List.range' 1 n, by simp, fun x hx => List.mem_range'_1.mpr (by omega)⟩

end Count

/-- All positive integers up to B have at most D divisors. -/
def FewDivisors (B D : Nat) : Prop :=
  ∀ n, 0 < n → n ≤ B → Count (fun d => d ∣ n) D

end Erdos1206
