import Erdos1206.FreeBits
import Erdos1206.CoverWidth
import Erdos1206.Swap

/-! Uniform free-coordinate estimates on a list of containers at a
fixed sample V. All rows outside the relevant population are ignored. -/
namespace Erdos1206.FreeBits
noncomputable section
open Classical Partition Concentration
variable {α β : Type}

theorem mass_local {V : List α} {g h : Event α}
    (iff : ∀ A, A.Sublist V → (g A ↔ h A)) :
    mass 1 1 V g = mass 1 1 V h :=
  Nat.le_antisymm (mass_sublist (.refl V) g h fun A s => (iff A s).mp)
    (mass_sublist (.refl V) h g fun A s => (iff A s).mpr)

/-- A fair bit only needs to avoid the induced rows. -/
theorem induced_half {V : List α} {z : α} (nd : V.Nodup) (hz : z ∈ V)
    (F : List (List α)) (iso : ∀ e ∈ F, e ⊆ V → z ∉ e) :
    2 * mass 1 1 V (fun A => free F A ∧ z ∈ A) = Z 1 1 V F := by
  let G := F.filter fun e => decide (e ⊆ V)
  have iff (A : List α) (s : A.Sublist V) : free F A ↔ free G A :=
    ⟨fun h e g => h e (List.mem_filter.mp g).1,fun h e g t =>
      h e (List.mem_filter.mpr ⟨g,decide_eq_true (List.Subset.trans t s.subset)⟩) t⟩
  unfold Z
  rw [mass_local (h := fun A => free G A ∧ z ∈ A) (fun A s => and_congr_left' (iff A s)),
    mass_local (h := free G) iff]
  exact toggle_half z V G nd hz fun e he =>
    iso e (List.mem_filter.mp he).1 (of_decide_eq_true (List.mem_filter.mp he).2)

def portion (C V : List α) := V.filter fun x => decide (x ∈ C)

/-- Restricting the population or requiring containment in the event
give the same count, including for events sensitive to the list order. -/
theorem part_count (C V : List α) (g : Event α) :
    mass 1 1 V (fun A => A ⊆ C ∧ g A) = mass 1 1 (portion C V) g := by
  induction V generalizing g with
  | nil => simp [portion,mass]
  | cons x V ih =>
    rw [mass,ih g]
    by_cases h : x ∈ C
    · have eq : portion C (x::V) = x :: portion C V := by simp [portion,h]
      simp only [eq,List.cons_subset,h,true_and,ih (fun A => g (x::A)),mass]
    · have eq : portion C (x::V) = portion C V := by simp [portion,h]
      simp only [eq,List.cons_subset,h,false_and,mass_false,Nat.one_mul,Nat.add_zero]

theorem part_tail (C V B T : List α) (F : List (List α))
    {p q K M : Nat} (le : q ≤ p)
    (iso : ∀ e ∈ F, e ⊆ keep B (portion C V) → ∀ z ∈ T, z ∉ e)
    (size : K+M = cnt (mem' T) (keep B (portion C V))) :
    mass 1 1 V (fun A => A ⊆ C ∧ free F A ∧ cnt (mem' T) A ≤ M)
        * (p^K*q^M*2^(K+M))
      ≤ (2^cnt (mem' B) (portion C V)*(p+q)^(K+M)) * Z 1 1 V F := by
  rw [part_count, size,Nat.mul_assoc (2^_) ((p+q)^_)]
  refine Nat.le_trans (isolated_tail B T le _ F iso K M size) ?_
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (mass_sublist List.filter_sublist (free F) (free F) fun _ _ h => h))

/-- The uniform form of (341). Thresholds and free-set sizes may vary.
The displayed hypothesis on P and Q just bounds each individual rational
tail by P/Q, after lifting. -/
theorem list_tail (V : List α) (F : List (List α)) (I : List β)
    (C B T : β → List α) (K M : β → Nat) {p q P Q : Nat} (le : q ≤ p)
    (pq : 0 < q)
    (iso : ∀ i ∈ I, ∀ e ∈ F, e ⊆ keep (B i) (portion (C i) V) → ∀ z ∈ T i, z ∉ e)
    (size : ∀ i ∈ I, K i+M i = cnt (mem' (T i)) (keep (B i) (portion (C i) V)))
    (budget : ∀ i ∈ I, Q * (2^cnt (mem' (B i)) (portion (C i) V)*(p+q)^(K i+M i))
        ≤ P * (p^K i*q^M i*2^(K i+M i))) :
    mass 1 1 V (fun A => ∃ i ∈ I, A ⊆ C i ∧ free F A ∧ cnt (mem' (T i)) A ≤ M i) * Q
      ≤ I.length * (P * Z 1 1 V F) := by
  let bad (i : β) : Event α := fun A => A ⊆ C i ∧ free F A ∧ cnt (mem' (T i)) A ≤ M i
  have one (i) (hi : i ∈ I) : mass 1 1 V (bad i) * Q ≤ P * Z 1 1 V F := by
    have h := part_tail _ _ _ _ F le (iso i hi) (size i hi)
    have t := Nat.le_trans (Nat.mul_le_mul_left Q h)
      (by rw [← Nat.mul_assoc Q]; exact Nat.mul_le_mul_right _ (budget i hi))
    have pos : 0 < p^K i*q^M i*2^(K i+M i) := Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (Nat.lt_of_lt_of_le pq le)) (Nat.pow_pos pq))
      (Nat.pow_pos (by decide))
    apply Nat.le_of_mul_le_mul_right _ pos
    unfold bad
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans t (Nat.le_of_eq (by ac_rfl)))
  refine Nat.le_trans (Nat.mul_le_mul_right Q (any_le V I bad)) ?_
  clear iso size budget
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun j hj => one j (List.mem_cons_of_mem _ hj)) (one i (by simp))

/-- The numerator of the conditional odds is the count of independent
sets after deletion which also avoid the completing triples. -/
theorem odds [DecidableEq α] {V : List α} {x : α} (nd : V.Nodup) (hx : x ∈ V)
    (F G : List (List α))
    (link : ∀ A : List α, A.Sublist (V.erase x) →
      (free F (x::A) ↔ free G A ∧ free F A)) :
    hit 1 1 V F [x] = mass 1 1 (V.erase x) (fun A => free G A ∧ free F A) := by
  have move := List.perm_cons_erase hx
  have h := Swap.Z_perm move F
  have u := erase_count nd hx F
  have eq := mass_local (V := V.erase x) (g := fun A => free F (x::A))
    (h := fun A => free G A ∧ free F A) link
  change Z 1 1 V F = mass 1 1 (x::V.erase x) (free F) at h
  rw [mass,eq,Nat.one_mul,Nat.one_mul] at h
  unfold Z at *
  omega

/-- Harris gives a lower bound on odds. In particular with one surviving
row the marginal is at least 7/15. -/
theorem odds_lower [DecidableEq α] {V : List α} {x : α} (nd : V.Nodup) (hx : x ∈ V)
    (F G : List (List α))
    (link : ∀ A : List α, A.Sublist (V.erase x) →
      (free F (x::A) ↔ free G A ∧ free F A))
    (triples : ∀ e ∈ G, e.Nodup ∧ e ⊆ V.erase x ∧ e.length = 3) :
    7^G.length * Z 1 1 (V.erase x) F ≤ 8^G.length * hit 1 1 V F [x] := by
  rw [odds nd hx F G link]
  have low := row_lower 1 1 (by decide) (nd.erase x) triples
  have both := harris 1 1 (V.erase x) (free_down G) (free_down F)
  change 7^G.length * 2^(V.erase x).length ≤ 8^G.length * Z 1 1 (V.erase x) G at low
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := (V.erase x).length) (by decide : 0 < 2))
  have p := Nat.mul_le_mul_right (Z 1 1 (V.erase x) F) low
  rw [Nat.mul_assoc (8^_)] at p
  have q := Nat.le_trans p (Nat.mul_le_mul_left _ both)
  rw [Nat.mul_left_comm (8^_)] at q
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) q

def triplesAt [DecidableEq α] (V : List α) (F : List (List α)) (x : α) :=
  (F.filter fun e => decide (x ∈ e ∧ e ⊆ V)).map fun e => e.erase x

theorem induced_odds [DecidableEq α] {V : List α} {x : α} (nd : V.Nodup) (hx : x ∈ V)
    (F : List (List α)) (four : ∀ e ∈ F, e.Nodup ∧ e.length = 4) :
    7^(triplesAt V F x).length * Z 1 1 (V.erase x) F ≤
      8^(triplesAt V F x).length * hit 1 1 V F [x] := by
  refine odds_lower nd hx F _ ?_ ?_
  · intro A sub
    constructor
    · intro yes
      refine ⟨?_, free_down F (List.subset_cons_self _ _) yes⟩
      intro t ht ta
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
      obtain ⟨hf,hh⟩ := List.mem_filter.mp he
      apply yes e hf
      intro y hy
      by_cases eq : y = x
      · exact List.mem_cons.mpr (.inl eq)
      · exact .tail _ (ta ((List.mem_erase_of_ne eq).mpr hy))
    · rintro ⟨link,fr⟩ e he bad
      by_cases tx : x ∈ e
      · have ev : e ⊆ V := fun y hy => (List.mem_cons.mp (bad hy)).elim
          (fun eq => eq.symm ▸ hx) fun h => List.mem_of_mem_erase (sub.subset h)
        have ne := (four e he).1
        exact link (e.erase x) (List.mem_map.mpr ⟨e,List.mem_filter.mpr
          ⟨he,decide_eq_true ⟨tx,ev⟩⟩,rfl⟩) fun y hy =>
          (List.mem_cons.mp (bad (List.mem_of_mem_erase hy))).resolve_left
            (ne.mem_erase_iff.mp hy).1
      · exact fr e he fun y hy => (List.mem_cons.mp (bad hy)).resolve_left fun eq => tx (eq ▸ hy)
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hf,hh⟩ := List.mem_filter.mp he
    obtain ⟨tx,ev⟩ := of_decide_eq_true (p := x ∈ e ∧ e ⊆ V) hh
    obtain ⟨ne,len⟩ := four e hf
    exact ⟨ne.erase _,fun y hy => nd.mem_erase_iff.mpr
      ⟨(ne.mem_erase_iff.mp hy).1,ev (List.mem_of_mem_erase hy)⟩,
      by rw [List.length_erase_of_mem tx,len]⟩

theorem degree_one [DecidableEq α] {V : List α} {x : α} (nd : V.Nodup) (hx : x ∈ V)
    (F : List (List α)) (four : ∀ e ∈ F, e.Nodup ∧ e.length = 4)
    (one : (triplesAt V F x).length = 1) :
    7*Z 1 1 V F ≤ 15*hit 1 1 V F [x] := by
  have h := induced_odds nd hx F four
  rw [one,Nat.pow_one,Nat.pow_one] at h
  have := erase_count nd hx F
  omega

end
end Erdos1206.FreeBits
