import Erdos1206.Concentration
import Erdos1206.Pressure

/-!
Round 90. The free-coordinate count behind R89 (341).

R89 §7 needs: fix a container `C`, a blocked set `B` and a list `T` of
"isolated" roots of `C \ B`, i.e. points met by **no** row that survives
inside the reduced population. Then, among the independent subsets of the
sample that are contained in `C`, the ones presenting fewer than half of
the `T`-coordinates are an exponentially small fraction of `Z(S)`, after
paying the lift factor `2^{|B ∩ S|}`.

Two exact integer steps, no reals and no Mathlib:

* `lift` — projecting away `B` has fibres of size at most `2^{|B ∩ S|}`.
* `free_tail` — the Chernoff **lower** tail on the free coordinates, with
  the independent sets as the reference measure: if no row of `F` meets
  `T` then for `q ≤ p` and `K + M = |T ∩ V|`
  `#{A free, |A ∩ T| ≤ M} · p^K q^M 2^{|T∩V|} ≤ (p+q)^{|T∩V|} Z(V,F)`.
  The induction is the one of `Concentration.tail_le`, except that a
  `T`-coordinate now splits `Z` itself (it is free), and an ordinary
  coordinate is handled by conditioning the row family (`Partition.outside`).
* `isolated_lift` — the two combined, the integer form of (341).

`toggle_half` is the companion exact statement used in the review of §7:
a point lying in no row has conditional marginal exactly `1/2`, so the
R89 overage `ℓ` is bounded below by `(1/2-θ)` times the density of
row-free points. Together with `free_tail` this is the quantitative
content of "free coordinates behave like fair coins".
-/
namespace Erdos1206.FreeBits
noncomputable section
open Classical
open Erdos1206.Partition
open Erdos1206.Concentration

variable {α : Type}

/-- Membership in a list, as a predicate (kept as a definition so that every
`cnt` below elaborates to the same term). -/
def mem' (T : List α) (z : α) : Prop := z ∈ T

theorem cntT_pos {T : List α} {x : α} (h : x ∈ T) (A : List α) :
    cnt (mem' T) (x :: A) = cnt (mem' T) A + 1 :=
  cnt_cons_pos (P := mem' T) h A

theorem cntT_neg {T : List α} {x : α} (h : x ∉ T) (A : List α) :
    cnt (mem' T) (x :: A) = cnt (mem' T) A :=
  cnt_cons_neg (P := mem' T) h A

/-- Coordinates kept after deleting the blocked list `B`. -/
def keep (B V : List α) : List α := V.filter (fun z => decide (z ∉ B))

@[simp] theorem keep_nil (B : List α) : keep B ([] : List α) = [] := rfl

theorem keep_cons_pos {B : List α} {x : α} (h : x ∈ B) (V : List α) :
    keep B (x :: V) = keep B V := by simp [keep, h]

theorem keep_cons_neg {B : List α} {x : α} (h : x ∉ B) (V : List α) :
    keep B (x :: V) = x :: keep B V := by simp [keep, h]

theorem filter_cons_pos {B : List α} {x : α} (h : x ∈ B) (A : List α) :
    (x :: A).filter (fun z => decide (z ∉ B)) = A.filter (fun z => decide (z ∉ B)) := by
  simp [h]

theorem filter_cons_neg {B : List α} {x : α} (h : x ∉ B) (A : List α) :
    (x :: A).filter (fun z => decide (z ∉ B)) = x :: A.filter (fun z => decide (z ∉ B)) := by
  simp [h]

/-- **Lift bound.** Deleting the blocked coordinates has fibres of size at
most `2^{|B ∩ V|}`: any event `g` is dominated by its projection `h`. -/
theorem lift (B : List α) :
    ∀ (V : List α) (g h : Event α),
      (∀ A, g A → h (A.filter (fun z => decide (z ∉ B)))) →
      mass 1 1 V g ≤ 2 ^ cnt (mem' B) V * mass 1 1 (keep B V) h := by
  intro V
  induction V with
  | nil =>
    intro g h hgh
    simp only [cnt_nil, keep_nil, Nat.pow_zero, Nat.one_mul, mass]
    split
    · rename_i hg
      have := hgh [] hg
      simp only [List.filter_nil] at this
      simp [this]
    · exact Nat.zero_le _
  | cons x V ih =>
    intro g h hgh
    by_cases hx : x ∈ B
    · rw [mass, keep_cons_pos hx, cntT_pos hx, Nat.pow_succ]
      have h₁ := ih g h hgh
      have h₂ := ih (fun A => g (x :: A)) h (by
        intro A hA
        have := hgh (x :: A) hA
        rwa [filter_cons_pos hx] at this)
      have : 2 ^ cnt (mem' B) V * 2 = 2 ^ cnt (mem' B) V + 2 ^ cnt (mem' B) V := by omega
      rw [this, Nat.add_mul]
      simp only [Nat.one_mul]
      exact Nat.add_le_add h₁ h₂
    · rw [mass, keep_cons_neg hx, cntT_neg hx, mass]
      have h₁ := ih g h hgh
      have h₂ := ih (fun A => g (x :: A)) (fun A => h (x :: A)) (by
        intro A hA
        have := hgh (x :: A) hA
        rwa [filter_cons_neg hx] at this)
      simp only [Nat.one_mul, Nat.mul_add]
      exact Nat.add_le_add h₁ h₂

/-- No row of `F` meets the free list `T`. -/
def Avoids (F : List (List α)) (T : List α) : Prop := ∀ f ∈ F, ∀ z ∈ T, z ∉ f

/-- Conditioning the family on one present coordinate. -/
def cond (x : α) (F : List (List α)) : List (List α) := F.map (outside [x])

theorem cond_avoids {F : List (List α)} {T : List α} (h : Avoids F T) (x : α) :
    Avoids (cond x F) T := by
  intro g hg z hz mem
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact h f hf z hz ((List.mem_filter.mp mem).1)

theorem free_cond (x : α) (F : List (List α)) (A : List α) :
    free (cond x F) A ↔ free F (x :: A) := by
  constructor
  · intro hA f hf sub
    exact hA (outside [x] f) (List.mem_map_of_mem hf)
      ((outside_iff [x] f A).mp (by simpa using sub))
  · intro hA g hg sub
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact hA f hf (by simpa using (outside_iff [x] f A).mpr sub)

/-- On a `T`-coordinate the family is blind to the bit. -/
theorem free_toggle {F : List (List α)} {T : List α} (h : Avoids F T) {x : α}
    (hx : x ∈ T) (A : List α) : free F (x :: A) ↔ free F A := by
  constructor
  · exact fun hA => free_down F (List.subset_cons_self _ _) hA
  · intro hA f hf sub
    refine hA f hf fun y hy => ?_
    rcases List.mem_cons.mp (sub hy) with rfl | h'
    · exact absurd hy (h f hf y hx)
    · exact h'

theorem mass_mem_zero {z : α} :
    ∀ (V : List α) (g : Event α), z ∉ V → mass 1 1 V (fun A => g A ∧ z ∈ A) = 0 := by
  intro V
  induction V with
  | nil => intro g _; simp [mass]
  | cons x V ih =>
    intro g hz
    have hx : x ≠ z := fun e => hz (by simp [e])
    have hV : z ∉ V := fun h => hz (List.mem_cons_of_mem _ h)
    rw [mass, ih g hV]
    have e : mass 1 1 V (fun A => g (x :: A) ∧ z ∈ x :: A)
        = mass 1 1 V (fun A => g (x :: A) ∧ z ∈ A) := by
      refine mass_congr' fun A => ⟨fun h => ⟨h.1, (List.mem_cons.mp h.2).resolve_left
        (fun e => hx e.symm)⟩, fun h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩⟩
    rw [e, ih (fun A => g (x :: A)) hV]

/-- **A row-free point is a fair coin.** If no row of `F` contains `z` then
exactly half of the independent subsets of a nodup `V ∋ z` contain `z`. -/
theorem toggle_half (z : α) :
    ∀ (V : List α) (F : List (List α)), V.Nodup → z ∈ V → (∀ f ∈ F, z ∉ f) →
      2 * mass 1 1 V (fun A => free F A ∧ z ∈ A) = Z 1 1 V F := by
  intro V
  induction V with
  | nil => intro _ _ h; simp at h
  | cons x V ih =>
    intro F nd hz hzF
    obtain ⟨out, ndV⟩ := List.nodup_cons.mp nd
    by_cases hx : x = z
    · subst hx
      have zero : mass 1 1 V (fun A => free F A ∧ x ∈ A) = 0 := mass_mem_zero V _ out
      have tog : ∀ A : List α, free F (x :: A) ↔ free F A := by
        intro A
        exact free_toggle (T := [x]) (fun f hf y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hzF f hf) (by simp) A
      have e : mass 1 1 V (fun A => free F (x :: A) ∧ x ∈ x :: A)
          = mass 1 1 V (free F) :=
        mass_congr' fun A => ⟨fun h => (tog A).mp h.1, fun h => ⟨(tog A).mpr h, by simp⟩⟩
      have zz : Z 1 1 (x :: V) F = mass 1 1 V (free F) + mass 1 1 V (free F) := by
        unfold Z
        rw [mass]
        simp only [Nat.one_mul]
        rw [mass_congr' (g := fun A => free F (x :: A)) (h := free F) tog]
      rw [mass, zz, zero, e]
      omega
    · have hzV : z ∈ V := (List.mem_cons.mp hz).resolve_left (fun e => hx e.symm)
      have cf : ∀ f ∈ cond x F, z ∉ f := by
        intro g hg
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        exact fun mem => hzF f hf ((List.mem_filter.mp mem).1)
      have h₁ := ih F ndV hzV hzF
      have h₂ := ih (cond x F) ndV hzV cf
      have e : mass 1 1 V (fun A => free F (x :: A) ∧ z ∈ x :: A)
          = mass 1 1 V (fun A => free (cond x F) A ∧ z ∈ A) := by
        refine mass_congr' fun A => ?_
        constructor
        · intro h
          exact ⟨(free_cond x F A).mpr h.1,
            (List.mem_cons.mp h.2).resolve_left (fun e => hx e.symm)⟩
        · intro h
          exact ⟨(free_cond x F A).mp h.1, List.mem_cons_of_mem _ h.2⟩
      have zz : Z 1 1 (x :: V) F = Z 1 1 V F + Z 1 1 V (cond x F) := by
        unfold Z
        rw [mass]
        simp only [Nat.one_mul]
        rw [mass_congr' (g := fun A => free F (x :: A)) (h := free (cond x F))
          (fun A => (free_cond x F A).symm)]
      rw [mass, zz, e]
      omega

/-- The crude end of the tail: the whole independent count, at the cheap
threshold `K = 0`. -/
theorem low_crude (T : List α) {p q : Nat} (hq : q ≤ p) (V : List α) (F : List (List α))
    (M : Nat) :
    mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M) * (q ^ cnt (mem' T) V * 2 ^ cnt (mem' T) V)
      ≤ (p + q) ^ cnt (mem' T) V * Z 1 1 V F := by
  have h₁ : mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M) ≤ Z 1 1 V F :=
    mass_mono 1 1 V fun A hA => hA.1
  have h₂ : q ^ cnt (mem' T) V * 2 ^ cnt (mem' T) V ≤ (p + q) ^ cnt (mem' T) V := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  calc mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M) * (q ^ cnt (mem' T) V * 2 ^ cnt (mem' T) V)
      ≤ Z 1 1 V F * (p + q) ^ cnt (mem' T) V := Nat.mul_le_mul h₁ h₂
    _ = (p + q) ^ cnt (mem' T) V * Z 1 1 V F := Nat.mul_comm _ _

/-- **Chernoff lower tail on the free coordinates.** If no row of `F` meets
`T`, then the independent subsets presenting at most `M` of the `|T ∩ V|`
free coordinates are a `p^{-K}q^{-M}((p+q)/2)^{|T∩V|}` fraction of all
`Z(V,F)` independent subsets, for every `q ≤ p` and `K + M = |T ∩ V|`. -/
theorem free_tail (T : List α) {p q : Nat} (hq : q ≤ p) :
    ∀ (V : List α) (F : List (List α)) (K M : Nat), Avoids F T → K + M = cnt (mem' T) V →
      mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
          * (p ^ K * q ^ M * 2 ^ cnt (mem' T) V)
        ≤ (p + q) ^ cnt (mem' T) V * Z 1 1 V F := by
  intro V
  induction V with
  | nil =>
    intro F K M _ hKM
    simp only [cnt_nil] at hKM
    have hK : K = 0 := by omega
    have hM : M = 0 := by omega
    subst hK; subst hM
    simp only [cnt_nil, Nat.pow_zero, Nat.one_mul, Nat.mul_one, mass, Z, cnt_nil]
    by_cases h : free F [] <;> simp [h]
  | cons x V ih =>
    intro F K M hav hKM
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      have hM : M = cnt (mem' T) (x :: V) := by omega
      subst hM
      simpa using low_crude T hq (x :: V) F (cnt (mem' T) (x :: V))
    by_cases hx : x ∈ T
    · -- a free coordinate: it splits `Z` as well as the event
      have tog : ∀ A : List α, free F (x :: A) ↔ free F A := free_toggle hav hx
      have zz : Z 1 1 (x :: V) F = 2 * Z 1 1 V F := by
        unfold Z
        rw [mass, mass_congr' (g := fun A => free F (x :: A)) (h := free F) tog]
        omega
      rw [cntT_pos hx] at hKM ⊢
      rcases Nat.eq_zero_or_pos M with hM | hM
      · -- no free coordinate may be present
        subst hM
        have zero : mass 1 1 V (fun A => free F (x :: A) ∧ cnt (mem' T) (x :: A) ≤ 0) = 0 := by
          refine Nat.le_antisymm (Nat.le_trans (mass_mono 1 1 V ?_)
            (Nat.le_of_eq (mass_false V))) (Nat.zero_le _)
          intro A hA
          rw [cntT_pos hx] at hA
          omega
        have base := ih F (K - 1) 0 hav (by omega)
        rw [mass, zero]
        simp only [Nat.one_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one] at base ⊢
        have step : mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ 0) * (p ^ K * 2 ^ cnt (mem' T) V)
            ≤ p * ((p + q) ^ cnt (mem' T) V * Z 1 1 V F) := by
          have hp : p ^ K = p ^ (K - 1) * p := by
            rw [← Nat.pow_succ]; congr 1; omega
          calc mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ 0) * (p ^ K * 2 ^ cnt (mem' T) V)
              = (mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ 0)
                  * (p ^ (K - 1) * 2 ^ cnt (mem' T) V)) * p := by rw [hp]; grind
            _ ≤ ((p + q) ^ cnt (mem' T) V * Z 1 1 V F) * p := Nat.mul_le_mul_right _ base
            _ = p * ((p + q) ^ cnt (mem' T) V * Z 1 1 V F) := Nat.mul_comm _ _
        have grow : p * ((p + q) ^ cnt (mem' T) V * Z 1 1 V F) * 2
            ≤ (p + q) ^ (cnt (mem' T) V + 1) * (2 * Z 1 1 V F) := by
          rw [Nat.pow_succ]
          calc p * ((p + q) ^ cnt (mem' T) V * Z 1 1 V F) * 2
              = ((p + q) ^ cnt (mem' T) V * p) * (2 * Z 1 1 V F) := by grind
            _ ≤ ((p + q) ^ cnt (mem' T) V * (p + q)) * (2 * Z 1 1 V F) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        rw [zz, Nat.pow_succ (m := cnt (mem' T) V)]
        rw [Nat.pow_succ] at grow
        calc mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ 0) * (p ^ K * (2 ^ cnt (mem' T) V * 2))
            = (mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ 0)
                * (p ^ K * 2 ^ cnt (mem' T) V)) * 2 := by grind
          _ ≤ (p * ((p + q) ^ cnt (mem' T) V * Z 1 1 V F)) * 2 := Nat.mul_le_mul_right _ step
          _ ≤ (p + q) ^ cnt (mem' T) V * (p + q) * (2 * Z 1 1 V F) := grow
      · -- the two inductive children, paying `p` for the present bit and `q` for the absent one
        have first := ih F (K - 1) M hav (by omega)
        have second := ih F K (M - 1) hav (by omega)
        have e : mass 1 1 V (fun A => free F (x :: A) ∧ cnt (mem' T) (x :: A) ≤ M)
            = mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M - 1) := by
          refine mass_congr' fun A => ?_
          rw [cntT_pos hx]
          constructor
          · intro h; exact ⟨(tog A).mp h.1, by omega⟩
          · intro h; exact ⟨(tog A).mpr h.1, by omega⟩
        rw [mass, e, zz, Nat.pow_succ (m := cnt (mem' T) V), Nat.pow_succ (n := p + q)]
        simp only [Nat.one_mul]
        have s₁ : mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
              * (p ^ K * q ^ M * (2 ^ cnt (mem' T) V * 2))
            ≤ (p + q) ^ cnt (mem' T) V * Z 1 1 V F * (2 * p) := by
          have hp : p ^ K = p ^ (K - 1) * p := by rw [← Nat.pow_succ]; congr 1; omega
          calc mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
                * (p ^ K * q ^ M * (2 ^ cnt (mem' T) V * 2))
              = (mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
                  * (p ^ (K - 1) * q ^ M * 2 ^ cnt (mem' T) V)) * (2 * p) := by rw [hp]; grind
            _ ≤ ((p + q) ^ cnt (mem' T) V * Z 1 1 V F) * (2 * p) := Nat.mul_le_mul_right _ first
        have s₂ : mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M - 1)
              * (p ^ K * q ^ M * (2 ^ cnt (mem' T) V * 2))
            ≤ (p + q) ^ cnt (mem' T) V * Z 1 1 V F * (2 * q) := by
          have hqq : q ^ M = q ^ (M - 1) * q := by rw [← Nat.pow_succ]; congr 1; omega
          calc mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M - 1)
                * (p ^ K * q ^ M * (2 ^ cnt (mem' T) V * 2))
              = (mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M - 1)
                  * (p ^ K * q ^ (M - 1) * 2 ^ cnt (mem' T) V)) * (2 * q) := by rw [hqq]; grind
            _ ≤ ((p + q) ^ cnt (mem' T) V * Z 1 1 V F) * (2 * q) := Nat.mul_le_mul_right _ second
        have expand : (mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
              + mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M - 1))
              * (p ^ K * q ^ M * (2 ^ cnt (mem' T) V * 2))
            = mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
                * (p ^ K * q ^ M * (2 ^ cnt (mem' T) V * 2))
              + mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M - 1)
                * (p ^ K * q ^ M * (2 ^ cnt (mem' T) V * 2)) := by rw [Nat.add_mul]
        have target : (p + q) ^ cnt (mem' T) V * Z 1 1 V F * (2 * p)
              + (p + q) ^ cnt (mem' T) V * Z 1 1 V F * (2 * q)
            = (p + q) ^ cnt (mem' T) V * (p + q) * (2 * Z 1 1 V F) := by grind
        omega
    · -- an ordinary coordinate: condition the family
      rw [cntT_neg hx] at hKM ⊢
      have e : mass 1 1 V (fun A => free F (x :: A) ∧ cnt (mem' T) (x :: A) ≤ M)
          = mass 1 1 V (fun A => free (cond x F) A ∧ cnt (mem' T) A ≤ M) := by
        refine mass_congr' fun A => ?_
        rw [cntT_neg hx]
        exact ⟨fun h => ⟨(free_cond x F A).mpr h.1, h.2⟩,
          fun h => ⟨(free_cond x F A).mp h.1, h.2⟩⟩
      have zz : Z 1 1 (x :: V) F = Z 1 1 V F + Z 1 1 V (cond x F) := by
        unfold Z
        rw [mass, mass_congr' (g := fun A => free F (x :: A)) (h := free (cond x F))
          (fun A => (free_cond x F A).symm)]
        omega
      have h₁ := ih F K M hav hKM
      have h₂ := ih (cond x F) K M (cond_avoids hav x) hKM
      rw [mass, e, zz]
      simp only [Nat.one_mul, Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add h₁ h₂

/-- **R89 (341), integer form.** `F'` is any subfamily of `F` whose rows miss
the isolated list `T`, and `keep B V` is the population left after deleting
the blocked points `B`. Independent subsets of `V` presenting at most `M` of
the free coordinates are bounded by the lift factor `2^{|B ∩ V|}` times the
Chernoff tail against `Z(keep B V, F')`. -/
theorem isolated_lift (B T : List α) {p q : Nat} (hq : q ≤ p) (V : List α)
    (F F' : List (List α)) (hsub : ∀ f ∈ F', f ∈ F) (hav : Avoids F' T) (K M : Nat)
    (hKM : K + M = cnt (mem' T) (keep B V)) :
    mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
        * (p ^ K * q ^ M * 2 ^ cnt (mem' T) (keep B V))
      ≤ 2 ^ cnt (mem' B) V
        * ((p + q) ^ cnt (mem' T) (keep B V) * Z 1 1 (keep B V) F') := by
  have proj := lift B V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
    (fun A => free F' A ∧ cnt (mem' T) A ≤ M) (by
      intro A hA
      refine ⟨fun f hf sub => hA.1 f (hsub f hf)
        (List.Subset.trans sub List.filter_sublist.subset), ?_⟩
      exact Nat.le_trans List.filter_sublist.countP_le hA.2)
  have tail := free_tail T hq (keep B V) F' K M hav hKM
  calc mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
        * (p ^ K * q ^ M * 2 ^ cnt (mem' T) (keep B V))
      ≤ (2 ^ cnt (mem' B) V * mass 1 1 (keep B V) (fun A => free F' A ∧ cnt (mem' T) A ≤ M))
          * (p ^ K * q ^ M * 2 ^ cnt (mem' T) (keep B V)) := Nat.mul_le_mul_right _ proj
    _ = 2 ^ cnt (mem' B) V * (mass 1 1 (keep B V) (fun A => free F' A ∧ cnt (mem' T) A ≤ M)
          * (p ^ K * q ^ M * 2 ^ cnt (mem' T) (keep B V))) := by rw [Nat.mul_assoc]
    _ ≤ 2 ^ cnt (mem' B) V
          * ((p + q) ^ cnt (mem' T) (keep B V) * Z 1 1 (keep B V) F') :=
        Nat.mul_le_mul_left _ tail

/-- Enlarging the population can only add subsets; the event may also be
weakened, as long as the weakening is only needed on sublists. -/
theorem mass_sublist : ∀ {W V : List α}, W.Sublist V → ∀ g h : Event α,
    (∀ A, A.Sublist W → g A → h A) → mass 1 1 W g ≤ mass 1 1 V h := by
  intro W V hs
  induction hs with
  | slnil =>
    intro g h imp
    simp only [mass]
    split
    · rename_i hg; simp [imp [] (List.Sublist.refl _) hg]
    · exact Nat.zero_le _
  | @cons W V x _ ih =>
    intro g h imp
    rw [mass]
    simp only [Nat.one_mul]
    exact Nat.le_trans (ih g h imp) (Nat.le_add_right _ _)
  | @cons_cons W V x _ ih =>
    intro g h imp
    rw [mass, mass]
    simp only [Nat.one_mul]
    refine Nat.add_le_add (ih g h fun A hA => imp A (hA.cons _))
      (ih (fun A => g (x :: A)) (fun A => h (x :: A)) fun A hA => imp (x :: A) (hA.cons_cons _))

/-- Rows of `F` living inside the reduced population. -/
def inner (B V : List α) (F : List (List α)) : List (List α) :=
  F.filter fun f => decide (f ⊆ keep B V)

theorem reduced_le (B V : List α) (F : List (List α)) :
    Z 1 1 (keep B V) (inner B V F) ≤ Z 1 1 V F := by
  refine mass_sublist List.filter_sublist _ (free F) ?_
  intro A hA hfree f hf sub
  exact hfree f (List.mem_filter.mpr ⟨hf, decide_eq_true (List.Subset.trans sub hA.subset)⟩) sub

/-- **R89 (341) for one population and family.** `T` need only be isolated
inside the reduced population `keep B V`; the bound is against the
independent count of the **original** population. -/
theorem isolated_tail (B T : List α) {p q : Nat} (hq : q ≤ p) (V : List α)
    (F : List (List α))
    (iso : ∀ f ∈ F, f ⊆ keep B V → ∀ z ∈ T, z ∉ f) (K M : Nat)
    (hKM : K + M = cnt (mem' T) (keep B V)) :
    mass 1 1 V (fun A => free F A ∧ cnt (mem' T) A ≤ M)
        * (p ^ K * q ^ M * 2 ^ cnt (mem' T) (keep B V))
      ≤ 2 ^ cnt (mem' B) V * ((p + q) ^ cnt (mem' T) (keep B V) * Z 1 1 V F) := by
  refine Nat.le_trans (isolated_lift B T hq V F (inner B V F)
    (fun f hf => (List.mem_filter.mp hf).1) (fun f hf z hz => ?_) K M hKM) ?_
  · obtain ⟨hF, hsub⟩ := List.mem_filter.mp hf
    exact iso f hF (of_decide_eq_true hsub) z hz
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (reduced_le B V F))

/-- A row-free point halves the independent count: `Z(V) = 2 Z(V - x)`. -/
theorem erase_half [DecidableEq α] {x : α} {V : List α} (nd : V.Nodup) (hx : x ∈ V)
    (F : List (List α)) (iso : ∀ f ∈ F, x ∉ f) :
    2 * Z 1 1 (V.erase x) F = Z 1 1 V F := by
  have h := erase_count nd hx F
  have t := toggle_half x V F nd hx iso
  have e : hit 1 1 V F [x] = mass 1 1 V (fun A => free F A ∧ x ∈ A) :=
    mass_congr' fun A => by simp only [List.cons_subset, List.nil_subset, and_true]; exact ⟨fun u => ⟨u.2, u.1⟩, fun u => ⟨u.2, u.1⟩⟩
  omega

/-- **The overage integrand at a row-free point.** With the R89 threshold
`θ = 1 - c/k` the deletion surplus `c Z(S) - k Z(S-x)` of a point lying in no
row is exactly `(1/2-θ)` times `Z(S)`: row-free points contribute
`(1/2-θ)` each to `ℓ(θ)`, so `ℓ(θ) ≥ (1/2-θ)` times their density. -/
theorem iso_overage [DecidableEq α] {x : α} {V : List α} (nd : V.Nodup) (hx : x ∈ V)
    (F : List (List α)) (iso : ∀ f ∈ F, x ∉ f) (k c : Nat) :
    2 * (c * Z 1 1 V F - k * Z 1 1 (V.erase x) F) = (2 * c - k) * Z 1 1 V F := by
  have h := erase_half nd hx F iso
  generalize Z 1 1 (V.erase x) F = m at h
  generalize Z 1 1 V F = M at h
  subst h
  rw [Nat.sub_mul, Nat.mul_sub]
  grind

end
end Erdos1206.FreeBits
