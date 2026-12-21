import Erdos1206.Pressure

/-!
Round 86. The weighted swap count behind the fixed-size half sample
in R85 §5. States are lists of points, weighted by K / Z(S) for a
common multiple K of the partition counts. Adjacent states differ by
moving one point; their partition counts differ by at most a factor
two, by comparison with the common intersection. A double count over
swaps then gives the inclusion bound P/(P+2H) and the exclusion bound
H/(H+2P) for an unforced point.
-/
namespace Erdos1206.Swap
noncomputable section
open Classical
open Erdos1206.Partition

variable {α β : Type}

/-! ### Partition counts of adjacent states -/

theorem mass_congr (a b : Nat) (V : List α) {g h : Event α} (e : ∀ A, g A ↔ h A) :
    mass a b V g = mass a b V h :=
  Nat.le_antisymm (mass_mono a b V fun A x => (e A).mp x)
    (mass_mono a b V fun A x => (e A).mpr x)

/-- An event that depends only on the members of the list. -/
def Sym (g : Event α) : Prop := ∀ A B : List α, (∀ z, z ∈ A ↔ z ∈ B) → (g A ↔ g B)

theorem free_sym (F : List (List α)) : Sym (free F) := by
  intro A B e
  unfold free
  constructor
  · intro h f hf s; exact h f hf (fun z hz => (e z).mpr (s hz))
  · intro h f hf s; exact h f hf (fun z hz => (e z).mp (s hz))

theorem sym_cons {g : Event α} (s : Sym g) (x : α) : Sym (fun A => g (x :: A)) := by
  intro A B e
  apply s
  intro z
  simp only [List.mem_cons]
  exact or_congr Iff.rfl (e z)

theorem mass_perm (a b : Nat) {V W : List α} (p : V.Perm W) :
    ∀ {g : Event α}, Sym g → mass a b V g = mass a b W g := by
  induction p with
  | nil => intro g _; rfl
  | cons x _ ih =>
    intro g s
    simp only [mass]
    rw [ih s, ih (sym_cons s x)]
  | swap x y V =>
    intro g s
    simp only [mass]
    have e : mass a b V (fun A => g (y :: x :: A)) = mass a b V (fun A => g (x :: y :: A)) :=
      mass_congr a b V fun A => s _ _ fun z => by simp only [List.mem_cons]; grind
    rw [e]
    grind
  | trans _ _ ih₁ ih₂ =>
    intro g s
    rw [ih₁ s, ih₂ s]

theorem Z_perm {V W : List α} (p : V.Perm W) (F : List (List α)) :
    Z 1 1 V F = Z 1 1 W F := mass_perm 1 1 p (free_sym F)

/-- Adding one point never decreases the count. -/
theorem cons_lower (x : α) (C : List α) (F : List (List α)) :
    Z 1 1 C F ≤ Z 1 1 (x :: C) F := by
  unfold Z
  simp only [mass, Nat.one_mul]
  exact Nat.le_add_right _ _

/-- Adding one point at most doubles the count. -/
theorem cons_upper (x : α) (C : List α) (F : List (List α)) :
    Z 1 1 (x :: C) F ≤ 2 * Z 1 1 C F := by
  unfold Z
  simp only [mass, Nat.one_mul]
  have : mass 1 1 C (fun A => free F (x :: A)) ≤ mass 1 1 C (free F) :=
    mass_mono 1 1 C fun A h => free_down F (fun z hz => List.mem_cons_of_mem x hz) h
  omega

/-- Two states with a common intersection of codimension one. -/
theorem adjacent (y w : α) (C : List α) (F : List (List α)) :
    Z 1 1 (y :: C) F ≤ 2 * Z 1 1 (w :: C) F :=
  Nat.le_trans (cons_upper y C F) (Nat.mul_le_mul_left 2 (cons_lower w C F))

/-- The same for arbitrary listings of the two states. -/
theorem adjacent_perm {S T : List α} (y w : α) (C : List α) (ps : S.Perm (y :: C))
    (pt : T.Perm (w :: C)) (F : List (List α)) : Z 1 1 S F ≤ 2 * Z 1 1 T F := by
  rw [Z_perm ps, Z_perm pt]; exact adjacent y w C F

/-! ### Reciprocal weights -/

theorem inv_weight {K zi zo : Nat} (di : zi ∣ K) (dov : zo ∣ K) (pi : 0 < zi)
    (r : zi ≤ 2 * zo) : K / zo ≤ 2 * (K / zi) := by
  obtain ⟨u, hu⟩ := dov
  obtain ⟨v, hv⟩ := di
  have po : 0 < zo := by
    rcases Nat.eq_zero_or_pos zo with h | h
    · subst h; omega
    · exact h
  rw [hu, Nat.mul_div_cancel_left _ po]
  rw [hu] at hv
  rw [hv, Nat.mul_div_cancel_left _ pi]
  -- zi * u ≤ 2 * zo * u = 2 * zi * v
  apply Nat.le_of_mul_le_mul_left _ pi
  calc zi * u ≤ (2 * zo) * u := Nat.mul_le_mul_right _ r
    _ = 2 * (zo * u) := by rw [Nat.mul_assoc]
    _ = 2 * (zi * v) := by rw [hv]
    _ = zi * (2 * v) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 zi, Nat.mul_assoc]

/-- Excluding a point (Bernoulli or fixed-size, any fixed further bits)
never favours the larger state: K/Z(x::C) ≤ K/Z(C). -/
theorem inv_mono {K zs zl : Nat} (ds : zs ∣ K) (dl : zl ∣ K) (ps : 0 < zs) (le : zs ≤ zl) :
    K / zl ≤ K / zs := by
  obtain ⟨u, hu⟩ := dl
  obtain ⟨v, hv⟩ := ds
  have pl : 0 < zl := Nat.lt_of_lt_of_le ps le
  rw [hu, Nat.mul_div_cancel_left _ pl]
  rw [hu] at hv
  rw [hv, Nat.mul_div_cancel_left _ ps]
  apply Nat.le_of_mul_le_mul_left _ ps
  calc zs * u ≤ zl * u := Nat.mul_le_mul_right _ le
    _ = zs * v := hv

/-! ### Double counting over swaps -/

theorem sum_zero (I : List β) : (I.map fun _ => (0 : Nat)).sum = 0 := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [List.map_cons, List.sum_cons, ih]

theorem sum_add (I : List β) (f g : β → Nat) :
    (I.map fun i => f i + g i).sum = (I.map f).sum + (I.map g).sum := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_comm (I O : List β) (g : β → β → Nat) :
    (O.map fun o => (I.map fun i => g i o).sum).sum
      = (I.map fun i => (O.map fun o => g i o).sum).sum := by
  induction O with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sum_zero I).symm
  | cons o O ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_add I (fun i => g i o) (fun i => (O.map fun o => g i o).sum)).symm

theorem sum_ite (I : List β) (p : β → Bool) (c : Nat) :
    (I.map fun i => if p i then c else 0).sum = (I.filter p).length * c := by
  induction I with
  | nil => simp
  | cons i I ih =>
    by_cases h : p i
    · simp [h, ih, Nat.succ_mul]; omega
    · simp [h, ih]

theorem sum_le_map {I : List β} {f g : β → Nat} (h : ∀ i ∈ I, f i ≤ g i) :
    (I.map f).sum ≤ (I.map g).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Each in-state has H swap partners, each out-state P, and adjacent
weights have ratio at most two. Then P·W_out ≤ 2H·W_in. -/
theorem double_count {I O : List β} {adj : β → β → Bool} {w : β → Nat} {P H : Nat}
    (hI : ∀ i ∈ I, (O.filter (adj i)).length = H)
    (hO : ∀ o ∈ O, (I.filter fun i => adj i o).length = P)
    (hw : ∀ i ∈ I, ∀ o ∈ O, adj i o = true → w o ≤ 2 * w i) :
    P * (O.map w).sum ≤ 2 * H * (I.map w).sum := by
  have left : P * (O.map w).sum
      = (O.map fun o => (I.map fun i => if adj i o then w o else 0).sum).sum := by
    rw [← sum_ite_mul_left]
    congr 1
    apply List.map_congr_left
    intro o ho
    rw [sum_ite, hO o ho]
  have right : 2 * H * (I.map w).sum
      = (I.map fun i => (O.map fun o => if adj i o then 2 * w i else 0).sum).sum := by
    rw [← sum_ite_mul_left]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [sum_ite (p := adj i), hI i hi]
    rw [Nat.mul_assoc, Nat.mul_comm H (w i), ← Nat.mul_assoc, Nat.mul_comm]
  rw [left, right, sum_comm]
  apply sum_le_map
  intro i hi
  apply sum_le_map
  intro o ho
  by_cases h : adj i o = true
  · simp only [h, ite_true]; exact hw i hi o ho h
  · simp [h]
where
  sum_ite_mul_left {L : List β} {c : Nat} {f : β → Nat} :
      (L.map fun x => c * f x).sum = c * (L.map f).sum := by
    induction L with
    | nil => simp
    | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Normalized form: the in-weight is a fraction at least P/(P+2H). -/
theorem inclusion {Win Wout P H : Nat} (h : P * Wout ≤ 2 * H * Win) :
    P * (Win + Wout) ≤ (P + 2 * H) * Win := by
  rw [Nat.mul_add, Nat.add_mul]
  omega

/-- The swap inclusion bound for reciprocal partition weights. -/
theorem swap_inclusion {I O : List (List α)} {adj : List α → List α → Bool}
    {F : List (List α)} {K P H : Nat}
    (dvd : ∀ S, S ∈ I ∨ S ∈ O → Z 1 1 S F ∣ K)
    (pos : ∀ S, S ∈ I ∨ S ∈ O → 0 < Z 1 1 S F)
    (hI : ∀ i ∈ I, (O.filter (adj i)).length = H)
    (hO : ∀ o ∈ O, (I.filter fun i => adj i o).length = P)
    (ratio : ∀ i ∈ I, ∀ o ∈ O, adj i o = true → Z 1 1 i F ≤ 2 * Z 1 1 o F) :
    P * ((I.map fun S => K / Z 1 1 S F).sum + (O.map fun S => K / Z 1 1 S F).sum)
      ≤ (P + 2 * H) * (I.map fun S => K / Z 1 1 S F).sum := by
  apply inclusion
  apply double_count hI hO
  intro i hi o ho a
  exact inv_weight (dvd i (Or.inl hi)) (dvd o (Or.inr ho)) (pos i (Or.inl hi))
    (ratio i hi o ho a)

/-- Adjacency in the concrete sense: i = y::C and o = w::C up to order. -/
theorem swap_inclusion_perm {I O : List (List α)} {adj : List α → List α → Bool}
    {F : List (List α)} {K P H : Nat}
    (dvd : ∀ S, S ∈ I ∨ S ∈ O → Z 1 1 S F ∣ K)
    (pos : ∀ S, S ∈ I ∨ S ∈ O → 0 < Z 1 1 S F)
    (hI : ∀ i ∈ I, (O.filter (adj i)).length = H)
    (hO : ∀ o ∈ O, (I.filter fun i => adj i o).length = P)
    (shape : ∀ i ∈ I, ∀ o ∈ O, adj i o = true →
      ∃ y w C, i.Perm (y :: C) ∧ o.Perm (w :: C)) :
    P * ((I.map fun S => K / Z 1 1 S F).sum + (O.map fun S => K / Z 1 1 S F).sum)
      ≤ (P + 2 * H) * (I.map fun S => K / Z 1 1 S F).sum :=
  swap_inclusion dvd pos hI hO fun i hi o ho a => by
    obtain ⟨y, w, C, pi, po⟩ := shape i hi o ho a
    exact adjacent_perm y w C pi po F

/-- The exclusion bound H/(H+2P), by the same count with roles exchanged. -/
theorem swap_exclusion_perm {I O : List (List α)} {adj : List α → List α → Bool}
    {F : List (List α)} {K P H : Nat}
    (dvd : ∀ S, S ∈ I ∨ S ∈ O → Z 1 1 S F ∣ K)
    (pos : ∀ S, S ∈ I ∨ S ∈ O → 0 < Z 1 1 S F)
    (hI : ∀ i ∈ I, (O.filter (adj i)).length = H)
    (hO : ∀ o ∈ O, (I.filter fun i => adj i o).length = P)
    (shape : ∀ i ∈ I, ∀ o ∈ O, adj i o = true →
      ∃ y w C, i.Perm (y :: C) ∧ o.Perm (w :: C)) :
    H * ((I.map fun S => K / Z 1 1 S F).sum + (O.map fun S => K / Z 1 1 S F).sum)
      ≤ (H + 2 * P) * (O.map fun S => K / Z 1 1 S F).sum := by
  have h := double_count (I := O) (O := I) (adj := fun o i => adj i o)
    (w := fun S => K / Z 1 1 S F) (P := H) (H := P) hO hI (fun o ho i hi a => by
      obtain ⟨y, w, C, pi, po⟩ := shape i hi o ho a
      exact inv_weight (dvd o (Or.inr ho)) (dvd i (Or.inl hi)) (pos o (Or.inr ho))
        (adjacent_perm w y C po pi F))
  rw [Nat.add_comm (List.sum _)]
  exact inclusion h

end
end Erdos1206.Swap
