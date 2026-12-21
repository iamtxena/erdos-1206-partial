import Erdos1206.FreeBits

/-!
Round 92. The deletion chain against a hitting set.

R91 §4 bounds the number of *low* points of a sample from a small hitting
set, through the entropy chain rule and concavity of binary entropy:
if `h` points meet every row then at most `h/(1-H₂(θ))` points have
marginal `≤ θ`. The concavity step passes from the conditional (sequential)
marginals to the unconditional ones; this file formalises the *sequential*
half with no reals at all, and with a much better constant.

The whole content is the exact identity

  `Z(x :: V, F) = Z(V, F) + Z(V, cond x F)`,

where `cond x F` is the family conditioned on `x` being present, so
`Z(V, cond x F)` counts exactly the free subsets of `x :: V` that contain
`x`. Hence the conditional marginal of the head is
`m = Z(V, cond x F) / Z(x :: V, F)`, and

* `step_any`   : always `Z(x :: V) ≤ 2 Z(V)`   (`m ≤ 1/2`),
* `step_low`   : if `m ≤ s/t` then `(t-s) Z(x :: V) ≤ t Z(V)`.

Iterating along the list (`chain`) and comparing with the hitting-set
lower bound `2^{|V \ H|} ≤ Z(V, F)` (`hitting_lower`) gives the clean
integer inequality (`low_le_hit`)

  `(2(t-s))^n ≤ 2^h · t^n`,

`n` = number of stages whose conditional marginal is `≤ s/t`,
`h` = `|H ∩ V|`. At `θ = s/t = 7/15` this reads `(16/15)^n ≤ 2^h`, i.e.
`n ≤ 10.75 h`, against `n ≤ 312 h` from `1 - H₂(7/15)`; at `θ = 1/4` it
reads `(3/2)^n ≤ 2^h`, i.e. `n ≤ 1.71 h` against `5.30 h`.

Caveat, stated for the record: these `n` stages are counted with the
*conditional* marginals of the successive suffixes, which is what the
R85 (320) log-partition drop uses, and not the unconditional marginals of
`D(S)`. Deletion may move a marginal in either direction, so the counts are
genuinely different statements.
-/
namespace Erdos1206.Chain
noncomputable section
open Classical
open Erdos1206.Partition
open Erdos1206.Concentration
open Erdos1206.FreeBits

variable {α : Type}

/-- Splitting the head: the free subsets of `x :: V` either omit `x`, or
contain it and are counted by the conditioned family. -/
theorem Z_cons (x : α) (V : List α) (F : List (List α)) :
    Z 1 1 (x :: V) F = Z 1 1 V F + Z 1 1 V (cond x F) := by
  unfold Z
  rw [mass, mass_congr' (g := fun A => free F (x :: A)) (h := free (cond x F))
    (fun A => (free_cond x F A).symm)]
  omega

/-- Conditioning on a present point only forbids more. -/
theorem cond_le (x : α) (V : List α) (F : List (List α)) :
    Z 1 1 V (cond x F) ≤ Z 1 1 V F :=
  mass_mono 1 1 V fun A hA =>
    free_down F (List.subset_cons_self x A) ((free_cond x F A).mp hA)

/-- **Every marginal is at most `1/2`.** -/
theorem step_any (x : α) (V : List α) (F : List (List α)) :
    Z 1 1 (x :: V) F ≤ 2 * Z 1 1 V F := by
  have h := Z_cons x V F
  have c := cond_le x V F
  omega

/-- **A low stage pays a factor `t/(t-s)` instead of `2`.** If the head has
conditional marginal at most `s/t`, that is
`t * Z(V, cond x F) ≤ s * Z(x :: V, F)`, then `(t-s) Z(x :: V) ≤ t Z(V)`. -/
theorem step_low {s t : Nat} {x : α} {V : List α} {F : List (List α)}
    (low : t * Z 1 1 V (cond x F) ≤ s * Z 1 1 (x :: V) F) :
    (t - s) * Z 1 1 (x :: V) F ≤ t * Z 1 1 V F := by
  have h := Z_cons x V F
  generalize hZ : Z 1 1 (x :: V) F = T at low h
  generalize Z 1 1 V F = Z0 at h
  generalize Z 1 1 V (cond x F) = Zc at low h
  subst h
  calc (t - s) * (Z0 + Zc) = t * (Z0 + Zc) - s * (Z0 + Zc) := Nat.sub_mul _ _ _
    _ ≤ t * (Z0 + Zc) - t * Zc := Nat.sub_le_sub_left low _
    _ = t * Z0 := by rw [Nat.mul_add]; omega

/-- The reduced population has the expected length. -/
theorem keep_length (H : List α) : ∀ V : List α, (keep H V).length = out (mem' H) V
  | [] => rfl
  | y :: W => by
      by_cases hy : y ∈ H
      · rw [keep_cons_pos hy, out_cons_pos (P := mem' H) hy, keep_length H W]
      · rw [keep_cons_neg hy, out_cons_neg (P := mem' H) hy, List.length_cons,
          keep_length H W]

/-- **Hitting-set lower bound.** If every row of `F` meets `H`, then all
subsets of `V` avoiding `H` are free, so `Z(V,F) ≥ 2^{|V \ H|}`. -/
theorem hitting_lower (H V : List α) (F : List (List α))
    (hit : ∀ f ∈ F, ∃ z ∈ f, z ∈ H) :
    2 ^ out (mem' H) V ≤ Z 1 1 V F := by
  have base : mass 1 1 (keep H V) (fun _ => True) = 2 ^ (keep H V).length :=
    full 1 1 (keep H V)
  have len := keep_length H V
  have step : mass 1 1 (keep H V) (fun _ => True) ≤ Z 1 1 V F := by
    refine mass_sublist (List.filter_sublist) _ (free F) ?_
    intro A hA _ f hf sub
    obtain ⟨z, hz, hzH⟩ := hit f hf
    have : z ∈ keep H V := hA.subset (sub hz)
    exact (of_decide_eq_true (List.mem_filter.mp this).2) hzH
  rw [base, len] at step
  exact step

/-- **The deletion chain.** `low` marks the stages that are assumed to have
conditional marginal at most `s/t`; the hypothesis is required exactly at
the suffixes of `V`, which are the populations that actually occur. -/
theorem chain (low : α → Prop) (s t : Nat) (F : List (List α)) :
    ∀ V : List α,
      (∀ (x : α) (W : List α), (x :: W) <:+ V → low x →
          t * Z 1 1 W (cond x F) ≤ s * Z 1 1 (x :: W) F) →
      (t - s) ^ cnt low V * Z 1 1 V F ≤ t ^ cnt low V * 2 ^ out low V := by
  intro V
  induction V with
  | nil =>
    intro _
    have : Z 1 1 ([] : List α) F ≤ 1 := by
      unfold Z; rw [mass]; split <;> omega
    simpa using this
  | cons x V ih =>
    intro hyp
    have tail := ih fun y W hs hy => hyp y W (hs.trans (List.suffix_cons x V)) hy
    by_cases hx : low x
    · have head := step_low (hyp x V (List.suffix_refl _) hx)
      rw [cnt_cons_pos hx, out_cons_pos hx, Nat.pow_succ (m := cnt low V),
        Nat.pow_succ (m := cnt low V)]
      calc (t - s) ^ cnt low V * (t - s) * Z 1 1 (x :: V) F
          = (t - s) ^ cnt low V * ((t - s) * Z 1 1 (x :: V) F) := by ac_rfl
        _ ≤ (t - s) ^ cnt low V * (t * Z 1 1 V F) := Nat.mul_le_mul_left _ head
        _ = ((t - s) ^ cnt low V * Z 1 1 V F) * t := by ac_rfl
        _ ≤ (t ^ cnt low V * 2 ^ out low V) * t := Nat.mul_le_mul_right _ tail
        _ = t ^ cnt low V * t * 2 ^ out low V := by ac_rfl
    · have head := step_any x V F
      rw [cnt_cons_neg hx, out_cons_neg hx, Nat.pow_succ (m := out low V)]
      calc (t - s) ^ cnt low V * Z 1 1 (x :: V) F
          ≤ (t - s) ^ cnt low V * (2 * Z 1 1 V F) := Nat.mul_le_mul_left _ head
        _ = ((t - s) ^ cnt low V * Z 1 1 V F) * 2 := by ac_rfl
        _ ≤ (t ^ cnt low V * 2 ^ out low V) * 2 := Nat.mul_le_mul_right _ tail
        _ = t ^ cnt low V * (2 ^ out low V * 2) := by ac_rfl

/-- **Few low stages against a hitting set.** With `n` low stages and
`h = |H ∩ V|` blocked points, `(2(t-s))^n ≤ 2^h t^n`. No real numbers and
no hypothesis on `V` beyond the ones above. -/
theorem low_le_hit (low : α → Prop) (s t : Nat) (H V : List α)
    (F : List (List α)) (hit : ∀ f ∈ F, ∃ z ∈ f, z ∈ H)
    (hyp : ∀ (x : α) (W : List α), (x :: W) <:+ V → low x →
        t * Z 1 1 W (cond x F) ≤ s * Z 1 1 (x :: W) F) :
    (2 * (t - s)) ^ cnt low V ≤ 2 ^ cnt (mem' H) V * t ^ cnt low V := by
  have ch := chain low s t F V hyp
  have lower := hitting_lower H V F hit
  -- `(t-s)^n 2^{|V|-h} ≤ (t-s)^n Z ≤ t^n 2^{|V|-n}`
  have mid : (t - s) ^ cnt low V * 2 ^ out (mem' H) V
      ≤ t ^ cnt low V * 2 ^ out low V :=
    Nat.le_trans (Nat.mul_le_mul_left _ lower) ch
  have hH := cnt_add_out (mem' H) V
  have hL := cnt_add_out low V
  -- multiply by `2^{h+n}` and cancel `2^{|V|}`
  have key : ((t - s) ^ cnt low V * 2 ^ out (mem' H) V)
        * (2 ^ cnt (mem' H) V * 2 ^ cnt low V)
      ≤ (t ^ cnt low V * 2 ^ out low V) * (2 ^ cnt (mem' H) V * 2 ^ cnt low V) :=
    Nat.mul_le_mul_right _ mid
  have p1 : 2 ^ out (mem' H) V * 2 ^ cnt (mem' H) V = 2 ^ V.length := by
    rw [← Nat.pow_add]; congr 1; omega
  have p2 : 2 ^ out low V * 2 ^ cnt low V = 2 ^ V.length := by
    rw [← Nat.pow_add]; congr 1; omega
  have el : (2 * (t - s)) ^ cnt low V * 2 ^ V.length
      = ((t - s) ^ cnt low V * 2 ^ out (mem' H) V)
        * (2 ^ cnt (mem' H) V * 2 ^ cnt low V) := by
    rw [Nat.mul_pow, ← p1]; ac_rfl
  have er : (2 ^ cnt (mem' H) V * t ^ cnt low V) * 2 ^ V.length
      = (t ^ cnt low V * 2 ^ out low V) * (2 ^ cnt (mem' H) V * 2 ^ cnt low V) := by
    rw [← p2]; ac_rfl
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := V.length) (by omega : 0 < 2))
  rw [el, er]
  exact key

end
end Erdos1206.Chain
