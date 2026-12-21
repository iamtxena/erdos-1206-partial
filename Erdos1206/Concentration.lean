import Erdos1206.Partition

/-!
Round 88. The concentration budget behind R87 §4.

`§4` needs: for a family of `M` containers of size `cN`, a uniformly
retained half `S` meets every container in at most `(1/2+ε)c` points,
with failure probability `M · 2^{-Θ(ε² N)}`. This file proves the exact
integer form of the one-container tail and the union bound over a list
of containers, with no real analysis and no Mathlib.

Weights: `wmass P p q V` is the subset sum where a point with `P x`
contributes `p` when present and `q` when absent, and a point outside
the container contributes `1` either way. Its total is
`2^{out} (p+q)^{cnt}`. Comparing a subset of intersection size `≥ K`
with the threshold weight `p^K q^{M}` gives the Chernoff tail
(`tail_le`), the only inequality needed. Instantiating `p=3, q=2`
at the threshold `3/5` gives the explicit decay `(3125/3456)^t`
(`three_fifths`), and `any_le` is the union bound.
-/
namespace Erdos1206.Concentration
noncomputable section
open Classical
open Erdos1206.Partition

variable {α β : Type}

theorem mass_congr' {g h : Event α} {V : List α} (e : ∀ A, g A ↔ h A) :
    mass 1 1 V g = mass 1 1 V h :=
  Nat.le_antisymm (mass_mono 1 1 V fun A x => (e A).mp x)
    (mass_mono 1 1 V fun A x => (e A).mpr x)

theorem mass_false (V : List α) : mass 1 1 V (fun _ : List α => False) = 0 := by
  induction V with
  | nil => simp [mass]
  | cons x V ih => rw [mass]; simp only [Nat.one_mul]; omega

/-- Number of container points of a list. -/
def cnt (P : α → Prop) (A : List α) : Nat := A.countP (fun x => decide (P x))

/-- Number of non-container points of a list. -/
def out (P : α → Prop) (A : List α) : Nat := A.countP (fun x => decide (¬ P x))

@[simp] theorem cnt_nil (P : α → Prop) : cnt P ([] : List α) = 0 := rfl
@[simp] theorem out_nil (P : α → Prop) : out P ([] : List α) = 0 := rfl

theorem cnt_cons_pos {P : α → Prop} {x : α} (h : P x) (A : List α) :
    cnt P (x :: A) = cnt P A + 1 := by simp [cnt, h]

theorem cnt_cons_neg {P : α → Prop} {x : α} (h : ¬ P x) (A : List α) :
    cnt P (x :: A) = cnt P A := by simp [cnt, h]

theorem out_cons_pos {P : α → Prop} {x : α} (h : P x) (A : List α) :
    out P (x :: A) = out P A := by simp [out, h]

theorem out_cons_neg {P : α → Prop} {x : α} (h : ¬ P x) (A : List α) :
    out P (x :: A) = out P A + 1 := by simp [out, h]

theorem cnt_add_out (P : α → Prop) (A : List α) : cnt P A + out P A = A.length := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    by_cases h : P x
    · rw [cnt_cons_pos h, out_cons_pos h, List.length_cons]; omega
    · rw [cnt_cons_neg h, out_cons_neg h, List.length_cons]; omega

/-- Subsets weighted `p` for a present container point, `q` for an absent one
and `1` for every point outside the container. -/
def wmass (P : α → Prop) (p q : Nat) : List α → Event α → Nat
  | [], g => if g [] then 1 else 0
  | x :: V, g =>
      (if P x then q else 1) * wmass P p q V g
        + (if P x then p else 1) * wmass P p q V (fun A => g (x :: A))

/-- The total weight splits as `2^{out}(p+q)^{cnt}`. -/
theorem wmass_full (P : α → Prop) (p q : Nat) (V : List α) :
    wmass P p q V (fun _ => True) = 2 ^ out P V * (p + q) ^ cnt P V := by
  induction V with
  | nil => simp [wmass]
  | cons x V ih =>
    by_cases h : P x
    · rw [wmass, cnt_cons_pos h, out_cons_pos h]
      simp only [h, ite_true, ih, Nat.pow_succ]
      grind
    · rw [wmass, cnt_cons_neg h, out_cons_neg h]
      simp only [h, ite_false, ih, Nat.pow_succ]
      grind

/-- No subset of `V` can have more container points than `V`. -/
theorem over (P : α → Prop) (V : List α) :
    mass 1 1 V (fun A => cnt P V < cnt P A) = 0 := by
  induction V with
  | nil => simp [mass]
  | cons x V ih =>
    rw [mass]
    have h₁ : mass 1 1 V (fun A => cnt P (x :: V) < cnt P A) = 0 := by
      refine Nat.le_antisymm (Nat.le_trans (mass_mono 1 1 V ?_) (Nat.le_of_eq ih)) (Nat.zero_le _)
      intro A hA
      by_cases h : P x
      · rw [cnt_cons_pos h] at hA; omega
      · rw [cnt_cons_neg h] at hA; omega
    have h₂ : mass 1 1 V (fun A => cnt P (x :: V) < cnt P (x :: A)) = 0 := by
      refine Nat.le_antisymm (Nat.le_trans (mass_mono 1 1 V ?_) (Nat.le_of_eq ih)) (Nat.zero_le _)
      intro A hA
      by_cases h : P x
      · rw [cnt_cons_pos h, cnt_cons_pos h] at hA; omega
      · rw [cnt_cons_neg h, cnt_cons_neg h] at hA; omega
    rw [h₁, h₂]

/-- **Integer Chernoff tail.** For `q ≤ p` and any splitting
`K + M = cnt P V` of the container size, the number of subsets meeting the
container in at least `K` points, scaled by the threshold weight
`p^K q^M`, is at most the total weight `2^{out}(p+q)^{cnt}`. -/
theorem tail_le (P : α → Prop) {p q : Nat} (hq : q ≤ p) :
    ∀ (V : List α) (K M : Nat), K + M = cnt P V →
      mass 1 1 V (fun A => K ≤ cnt P A) * (p ^ K * q ^ M)
        ≤ 2 ^ out P V * (p + q) ^ cnt P V := by
  intro V
  induction V with
  | nil =>
    intro K M hKM
    simp only [cnt_nil] at hKM
    have hK : K = 0 := by omega
    have hM : M = 0 := by omega
    subst hK; subst hM
    simp [mass, out_nil, cnt_nil]
  | cons x V ih =>
    intro K M hKM
    by_cases h : P x
    · -- a container coordinate: count(K) + count(K-1), weight (p+q)·W
      rw [cnt_cons_pos h] at hKM
      have key : mass 1 1 (x :: V) (fun A => K ≤ cnt P A)
          = mass 1 1 V (fun A => K ≤ cnt P A) + mass 1 1 V (fun A => K - 1 ≤ cnt P A) := by
        rw [mass]
        have e : mass 1 1 V (fun A => K ≤ cnt P (x :: A))
            = mass 1 1 V (fun A => K - 1 ≤ cnt P A) :=
          mass_congr' (fun A => by rw [cnt_cons_pos h]; omega)
        rw [e]; omega
      rw [key, cnt_cons_pos h, out_cons_pos h, Nat.pow_succ]
      rcases Nat.eq_zero_or_pos M with hM | hM
      · -- M = 0 forces K = cnt P V + 1: the first term vanishes
        subst hM
        have hK : K = cnt P V + 1 := by omega
        have z : mass 1 1 V (fun A => K ≤ cnt P A) = 0 := by
          refine Nat.le_antisymm (Nat.le_trans (mass_mono 1 1 V ?_) (Nat.le_of_eq (over P V)))
            (Nat.zero_le _)
          intro A hA; omega
        have hprev : K - 1 = cnt P V := by omega
        have base := ih (K - 1) 0 (by omega)
        rw [hprev] at base
        rw [z, hK]
        calc (0 + mass 1 1 V (fun A => cnt P V ≤ cnt P A)) * (p ^ (cnt P V + 1) * q ^ 0)
            = (mass 1 1 V (fun A => cnt P V ≤ cnt P A) * (p ^ cnt P V * q ^ 0)) * p := by
              rw [Nat.zero_add, Nat.pow_succ]; grind
          _ ≤ (2 ^ out P V * (p + q) ^ cnt P V) * p := Nat.mul_le_mul_right _ base
          _ ≤ 2 ^ out P V * ((p + q) ^ cnt P V * (p + q)) := by
              rw [Nat.mul_assoc]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      · -- M ≥ 1: pay q for the first term and p for the second
        have first := ih K (M - 1) (by omega)
        have e1 : mass 1 1 V (fun A => K ≤ cnt P A) * (p ^ K * q ^ M)
            ≤ (2 ^ out P V * (p + q) ^ cnt P V) * q := by
          have : mass 1 1 V (fun A => K ≤ cnt P A) * (p ^ K * q ^ M)
              = (mass 1 1 V (fun A => K ≤ cnt P A) * (p ^ K * q ^ (M - 1))) * q := by
            have : q ^ M = q ^ (M - 1) * q := by
              rw [← Nat.pow_succ]; congr 1; omega
            rw [this]; grind
          rw [this]
          exact Nat.mul_le_mul_right _ first
        have e2 : mass 1 1 V (fun A => K - 1 ≤ cnt P A) * (p ^ K * q ^ M)
            ≤ (2 ^ out P V * (p + q) ^ cnt P V) * p := by
          rcases Nat.eq_zero_or_pos K with hK | hK
          · -- K = 0: the second term equals the first, and q ≤ p
            subst hK
            have : mass 1 1 V (fun A => 0 - 1 ≤ cnt P A) * (p ^ 0 * q ^ M)
                ≤ (2 ^ out P V * (p + q) ^ cnt P V) * q := by
              simpa using e1
            exact Nat.le_trans this (Nat.mul_le_mul_left _ hq)
          · have second := ih (K - 1) M (by omega)
            have : mass 1 1 V (fun A => K - 1 ≤ cnt P A) * (p ^ K * q ^ M)
                = (mass 1 1 V (fun A => K - 1 ≤ cnt P A) * (p ^ (K - 1) * q ^ M)) * p := by
              have hp : p ^ K = p ^ (K - 1) * p := by
                rw [← Nat.pow_succ]; congr 1; omega
              rw [hp]; grind
            rw [this]
            exact Nat.mul_le_mul_right _ second
        calc (mass 1 1 V (fun A => K ≤ cnt P A) + mass 1 1 V (fun A => K - 1 ≤ cnt P A))
              * (p ^ K * q ^ M)
            = mass 1 1 V (fun A => K ≤ cnt P A) * (p ^ K * q ^ M)
              + mass 1 1 V (fun A => K - 1 ≤ cnt P A) * (p ^ K * q ^ M) := by
              rw [Nat.add_mul]
          _ ≤ (2 ^ out P V * (p + q) ^ cnt P V) * q + (2 ^ out P V * (p + q) ^ cnt P V) * p :=
              Nat.add_le_add e1 e2
          _ = 2 ^ out P V * ((p + q) ^ cnt P V * (p + q)) := by grind
    · -- a free coordinate: the count doubles and so does the weight
      rw [cnt_cons_neg h] at hKM
      have key : mass 1 1 (x :: V) (fun A => K ≤ cnt P A)
          = 2 * mass 1 1 V (fun A => K ≤ cnt P A) := by
        rw [mass]
        have e : mass 1 1 V (fun A => K ≤ cnt P (x :: A))
            = mass 1 1 V (fun A => K ≤ cnt P A) :=
          mass_congr' (fun A => by rw [cnt_cons_neg h])
        rw [e]; omega
      rw [key, cnt_cons_neg h, out_cons_neg h, Nat.pow_succ]
      calc 2 * mass 1 1 V (fun A => K ≤ cnt P A) * (p ^ K * q ^ M)
          = 2 * (mass 1 1 V (fun A => K ≤ cnt P A) * (p ^ K * q ^ M)) := by
            rw [Nat.mul_assoc]
        _ ≤ 2 * (2 ^ out P V * (p + q) ^ cnt P V) := Nat.mul_le_mul_left _ (ih K M hKM)
        _ = 2 ^ out P V * 2 * (p + q) ^ cnt P V := by grind

/-- **Explicit decay at the 3/5 threshold.** With a container of size `5t`,
the subsets meeting it in at least `3t` points are at most a
`(3125/3456)^t` fraction of all `2^{|V|}` subsets. -/
theorem three_fifths (P : α → Prop) (V : List α) (t : Nat) (h : cnt P V = 5 * t) :
    mass 1 1 V (fun A => 3 * t ≤ cnt P A) * 3456 ^ t ≤ 2 ^ V.length * 3125 ^ t := by
  have base := tail_le P (p := 3) (q := 2) (by omega) V (3 * t) (2 * t) (by omega)
  rw [h] at base
  -- rewrite the powers as t-th powers of 27, 4, 3125
  have p3 : (3 : Nat) ^ (3 * t) = 27 ^ t := by
    rw [Nat.pow_mul]
  have q2 : (2 : Nat) ^ (2 * t) = 4 ^ t := by
    rw [Nat.pow_mul]
  have p5 : ((3 : Nat) + 2) ^ (5 * t) = 3125 ^ t := by
    rw [Nat.pow_mul]
  rw [p3, q2, p5] at base
  -- multiply through by 2^{5t} = 32^t and use out + cnt = length
  have len : out P V + 5 * t = V.length := by
    have := cnt_add_out P V; omega
  have e32 : (2 : Nat) ^ V.length = 2 ^ out P V * 32 ^ t := by
    rw [← len, Nat.pow_add]
    congr 1
    rw [Nat.pow_mul]
  have step : (mass 1 1 V (fun A => 3 * t ≤ cnt P A) * (27 ^ t * 4 ^ t)) * 32 ^ t
      ≤ (2 ^ out P V * 3125 ^ t) * 32 ^ t := Nat.mul_le_mul_right _ base
  have lhs : (mass 1 1 V (fun A => 3 * t ≤ cnt P A) * (27 ^ t * 4 ^ t)) * 32 ^ t
      = mass 1 1 V (fun A => 3 * t ≤ cnt P A) * 3456 ^ t := by
    have : (27 : Nat) ^ t * 4 ^ t * 32 ^ t = 3456 ^ t := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
    calc (mass 1 1 V (fun A => 3 * t ≤ cnt P A) * (27 ^ t * 4 ^ t)) * 32 ^ t
        = mass 1 1 V (fun A => 3 * t ≤ cnt P A) * (27 ^ t * 4 ^ t * 32 ^ t) := by
          rw [Nat.mul_assoc]
      _ = _ := by rw [this]
  have rhs : (2 ^ out P V * 3125 ^ t) * 32 ^ t = 2 ^ V.length * 3125 ^ t := by
    rw [e32]; grind
  rw [lhs, rhs] at step
  exact step

/-! ### Union bound over a list of containers -/

theorem or_le (V : List α) (g h : Event α) :
    mass 1 1 V (fun A => g A ∨ h A) ≤ mass 1 1 V g + mass 1 1 V h := by
  have s := split 1 1 V (fun A => g A ∨ h A) h
  have l : mass 1 1 V (fun A => ¬ h A ∧ (g A ∨ h A)) ≤ mass 1 1 V g :=
    mass_mono 1 1 V fun A hA => hA.2.resolve_right hA.1
  have r : mass 1 1 V (fun A => h A ∧ (g A ∨ h A)) ≤ mass 1 1 V h :=
    mass_mono 1 1 V fun A hA => hA.1
  omega

/-- The union bound: the weight of the subsets failing at **some** container
is at most the sum of the single-container weights. -/
theorem any_le (V : List α) (Cs : List β) (g : β → Event α) :
    mass 1 1 V (fun A => ∃ c ∈ Cs, g c A) ≤ (Cs.map fun c => mass 1 1 V (g c)).sum := by
  induction Cs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    refine Nat.le_trans (mass_mono 1 1 V ?_) (Nat.le_of_eq (mass_false V))
    intro A hA
    obtain ⟨c, hc, _⟩ := hA
    exact absurd hc (by simp)
  | cons c Cs ih =>
    rw [List.map_cons, List.sum_cons]
    refine Nat.le_trans (Nat.le_trans (mass_mono 1 1 V ?_) (or_le V (g c)
      (fun A => ∃ d ∈ Cs, g d A))) (Nat.add_le_add_left ih _)
    intro A hA
    obtain ⟨d, hd, hgd⟩ := hA
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inl hgd
    · exact Or.inr ⟨d, hd, hgd⟩

/-- Combined form: `M` containers of common size `5t` fail the `3/5`
threshold on at most an `M (3125/3456)^t` fraction of all subsets. -/
theorem cover_tail (V : List α) (Cs : List β) (Ps : β → α → Prop) (t : Nat)
    (hs : ∀ c ∈ Cs, cnt (Ps c) V = 5 * t) :
    mass 1 1 V (fun A => ∃ c ∈ Cs, 3 * t ≤ cnt (Ps c) A) * 3456 ^ t
      ≤ Cs.length * (2 ^ V.length * 3125 ^ t) := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (any_le V Cs fun c A => 3 * t ≤ cnt (Ps c) A)) ?_
  have bound : ∀ c ∈ Cs, mass 1 1 V (fun A => 3 * t ≤ cnt (Ps c) A) * 3456 ^ t
      ≤ 2 ^ V.length * 3125 ^ t := fun c hc => three_fifths (Ps c) V t (hs c hc)
  clear hs
  induction Cs with
  | nil => simp
  | cons c Cs ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_mul, List.length_cons]
    have h1 := bound c (by simp)
    have h2 := ih fun d hd => bound d (List.mem_cons_of_mem c hd)
    have e : (Cs.length + 1) * (2 ^ V.length * 3125 ^ t)
        = 2 ^ V.length * 3125 ^ t + Cs.length * (2 ^ V.length * 3125 ^ t) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

/-- Complement form: all but a `M(3125/3456)^t` fraction of the `2^{|V|}`
subsets meet **every** container of size `5t` in fewer than `3t` points.
This is the step R87 §4 applies to a container family of size `2^{λN}`:
the conclusion is nontrivial exactly when `M·3125^t < 3456^t`. -/
theorem good_count (V : List α) (Cs : List β) (Ps : β → α → Prop) (t : Nat)
    (hs : ∀ c ∈ Cs, cnt (Ps c) V = 5 * t) :
    2 ^ V.length * 3456 ^ t
      ≤ mass 1 1 V (fun A => ∀ c ∈ Cs, cnt (Ps c) A < 3 * t) * 3456 ^ t
        + Cs.length * (2 ^ V.length * 3125 ^ t) := by
  have bad := cover_tail V Cs Ps t hs
  have tot : mass 1 1 V (fun A => ∀ c ∈ Cs, cnt (Ps c) A < 3 * t)
      + mass 1 1 V (fun A => ∃ c ∈ Cs, 3 * t ≤ cnt (Ps c) A) = 2 ^ V.length := by
    have s := split 1 1 V (fun _ => True) (fun A => ∃ c ∈ Cs, 3 * t ≤ cnt (Ps c) A)
    have f := full 1 1 V
    have e₁ : mass 1 1 V (fun A => ¬ (∃ c ∈ Cs, 3 * t ≤ cnt (Ps c) A) ∧ True)
        = mass 1 1 V (fun A => ∀ c ∈ Cs, cnt (Ps c) A < 3 * t) := by
      refine mass_congr' fun A => ?_
      constructor
      · intro hA c hc
        exact Nat.lt_of_not_le fun u => hA.1 ⟨c, hc, u⟩
      · intro hA
        exact ⟨fun u => by obtain ⟨c, hc, hu⟩ := u; exact absurd (hA c hc) (by omega), trivial⟩
    have e₂ : mass 1 1 V (fun A => (∃ c ∈ Cs, 3 * t ≤ cnt (Ps c) A) ∧ True)
        = mass 1 1 V (fun A => ∃ c ∈ Cs, 3 * t ≤ cnt (Ps c) A) :=
      mass_congr' fun A => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    rw [e₁, e₂] at s
    have : (1 + 1 : Nat) ^ V.length = 2 ^ V.length := rfl
    omega
  have expand : 2 ^ V.length * 3456 ^ t
      = mass 1 1 V (fun A => ∀ c ∈ Cs, cnt (Ps c) A < 3 * t) * 3456 ^ t
        + mass 1 1 V (fun A => ∃ c ∈ Cs, 3 * t ≤ cnt (Ps c) A) * 3456 ^ t := by
    rw [← Nat.add_mul, tot]
  omega

end
end Erdos1206.Concentration
