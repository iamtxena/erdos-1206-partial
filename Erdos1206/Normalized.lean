import Erdos1206.Half

/-!
# The normalized series: the self-improvement step, in integers

Round 136. Round 135 §4 derives the criterion (496)

  `α = 0  ↔  Σ_{h ≥ 2} h μ_h / S*(h) = ∞`

from a self-improvement argument on the logarithmic mean

  `M(t) = 1 + α t + Σ_h μ_h min(t, log(h+1))`.

Two facts carry that argument. First, `M` is concave with `M(0) ≥ 0`,
so `M(t)/t` is nonincreasing and hence

  `min(t, t_h) ≤ M(t) · t_h / M(t_h)`.

Second, if the tail of `Σ_h μ_h t_h / M(t_h)` is below `1/2`, the two
facts bound `M(t)` by twice its head, contradicting `M(t) → ∞`.

Everything below is stated with natural numbers only: a rational weight
`w h / K` is carried as the pair `(w h, K)`, and the comparison
`w h · t_h / M(t_h) ≤ q h / K` is the hypothesis `cap`. No real numbers,
no analysis, no solver; the statements are exactly the inequalities the
paper argument uses, so they can be reused verbatim once the analytic
inputs are available.
-/
namespace Erdos1206.Normalized
open Half

/-- `M(t)/t` is nonincreasing: the shape of any concave `M` with
`M 0 ≥ 0`. Written multiplicatively so that it is an integer statement. -/
def Ratio (M : Nat → Nat) := ∀ t s : Nat, t ≤ s → t * M s ≤ s * M t

def Mono (M : Nat → Nat) := ∀ t s : Nat, t ≤ s → M t ≤ M s

/-- The §4 comparison `min(t,t_h) ≤ M(t) t_h / M(t_h)`, cleared of
denominators. Only monotonicity and the ratio shape are used. -/
theorem ratio_min {M : Nat → Nat} (mo : Mono M) (ra : Ratio M) (t s : Nat) :
    min t s * M s ≤ s * M t := by
  rcases Nat.le_total t s with h | h
  · rw [Nat.min_eq_left h]
    exact ra t s h
  · rw [Nat.min_eq_right h]
    exact Nat.mul_le_mul_left s (mo s t h)

/-- One tail term. With `K * (w * s) ≤ q * M s` (the normalized weight of
height `s` being at most `q/K`) and `M s > 0`, the contribution of that
height to `M t` is at most `(q/K) · M t`. -/
theorem term_cap {M : Nat → Nat} (mo : Mono M) (ra : Ratio M)
    {w q s t : Nat} {K : Nat} (pos : 0 < M s) (cap : K * (w * s) ≤ q * M s) :
    K * (w * min t s) ≤ q * M t := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc K * (w * min t s) * M s
      = (K * w) * (min t s * M s) := by ac_rfl
    _ ≤ (K * w) * (s * M t) := Nat.mul_le_mul_left _ (ratio_min mo ra t s)
    _ = (K * (w * s)) * M t := by ac_rfl
    _ ≤ (q * M s) * M t := Nat.mul_le_mul_right _ cap
    _ = q * M t * M s := by ac_rfl

/-- The whole tail. `L` lists the heights of the tail, `th` their
logarithms, `w` their numerators over the common denominator `K`, and
`q` a per-height budget. -/
theorem tail_cap {M : Nat → Nat} (mo : Mono M) (ra : Ratio M)
    (L : List Nat) (th w q : Nat → Nat) (K t : Nat)
    (pos : ∀ h ∈ L, 0 < M (th h))
    (cap : ∀ h ∈ L, K * (w h * th h) ≤ q h * M (th h)) :
    K * sum L (fun h => w h * min t (th h)) ≤ sum L q * M t := by
  have step : sum L (fun h => K * (w h * min t (th h)))
      ≤ sum L (fun h => q h * M t) :=
    Half.mono fun h hm => term_cap mo ra (pos h hm) (cap h hm)
  have left : sum L (fun h => K * (w h * min t (th h)))
      = K * sum L (fun h => w h * min t (th h)) := Half.mul _ _ _
  have right : sum L (fun h => q h * M t) = sum L q * M t := by
    rw [Half.congr_sum (g := fun h => M t * q h) (fun h _ => Nat.mul_comm _ _),
      Half.mul, Nat.mul_comm]
  rw [left, right] at step
  exact step

/-- **Self-improvement.** If `M t` never exceeds a head `A` plus the tail
mass, and the tail budget is at most half of the common denominator,
then `M` is bounded by twice its head -- uniformly in `t`. This is the
step that contradicts `M(t) → ∞` in Round 135 (496). -/
theorem bounded_of_tail {M : Nat → Nat} (mo : Mono M) (ra : Ratio M)
    (L : List Nat) (th w q : Nat → Nat) (K A : Nat) (hK : 0 < K)
    (pos : ∀ h ∈ L, 0 < M (th h))
    (cap : ∀ h ∈ L, K * (w h * th h) ≤ q h * M (th h))
    (half : 2 * sum L q ≤ K)
    (bd : ∀ t, M t ≤ A + sum L (fun h => w h * min t (th h))) (t : Nat) :
    M t ≤ 2 * A := by
  have tail := tail_cap mo ra L th w q K t pos cap
  have key : K * M t ≤ K * A + sum L q * M t := by
    calc K * M t ≤ K * (A + sum L (fun h => w h * min t (th h))) :=
          Nat.mul_le_mul_left _ (bd t)
      _ = K * A + K * sum L (fun h => w h * min t (th h)) := Nat.mul_add _ _ _
      _ ≤ K * A + sum L q * M t := Nat.add_le_add_left tail _
  have twice : 2 * (K * M t) ≤ 2 * (K * A) + K * M t := by
    have : 2 * (sum L q * M t) ≤ K * M t := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ half
    calc 2 * (K * M t) ≤ 2 * (K * A + sum L q * M t) := Nat.mul_le_mul_left _ key
      _ = 2 * (K * A) + 2 * (sum L q * M t) := Nat.mul_add _ _ _
      _ ≤ 2 * (K * A) + K * M t := Nat.add_le_add_left this _
  have : K * M t ≤ K * (2 * A) := by
    have h2 : K * M t ≤ 2 * (K * A) := by omega
    calc K * M t ≤ 2 * (K * A) := h2
      _ = K * (2 * A) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left this hK

/-- The contradiction of Round 135 (496): an unbounded `M` admits no such
tail decomposition. Divergence of the normalized series is exactly the
statement that no finite head `A` and half-budget tail exist. -/
theorem no_tail_of_unbounded {M : Nat → Nat} (mo : Mono M) (ra : Ratio M)
    (unb : ∀ C : Nat, ∃ t, C < M t)
    (L : List Nat) (th w q : Nat → Nat) (K A : Nat) (hK : 0 < K)
    (pos : ∀ h ∈ L, 0 < M (th h))
    (cap : ∀ h ∈ L, K * (w h * th h) ≤ q h * M (th h))
    (half : 2 * sum L q ≤ K)
    (bd : ∀ t, M t ≤ A + sum L (fun h => w h * min t (th h))) : False := by
  obtain ⟨t, ht⟩ := unb (2 * A)
  exact Nat.not_lt.mpr (bounded_of_tail mo ra L th w q K A hK pos cap half bd t) ht

/-- A concave profile really does have the ratio shape: if the increments
of `M` are nonincreasing and `M 0 = 0`, then `t * M s ≤ s * M t` for
`t ≤ s`. Stated for the increments `g` so that it is checkable. -/
theorem ratio_of_increments (g : Nat → Nat) (dec : ∀ i j, i ≤ j → g j ≤ g i)
    (M : Nat → Nat) (hM : ∀ t, M t = sum (List.range t) g) : Ratio M := by
  intro t s le
  -- `M t ≥ t * g (s-1)`-style comparison, done by induction on the gap.
  have key : ∀ a b : Nat, a ≤ b → b * sum (List.range a) g ≥ a * sum (List.range b) g := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := Nat.le_zero.mp hab
      simp [this]
    | succ b ih =>
      rcases Nat.lt_or_ge a (b+1) with lt | ge
      · have hab' : a ≤ b := Nat.le_of_lt_succ lt
        have prev := ih hab'
        have expand : sum (List.range (b+1)) g = sum (List.range b) g + g b := by
          simp [Half.sum, List.range_succ]
        -- a * (S b + g b) ≤ (b+1) * S a : from a * S b ≤ b * S a and a * g b ≤ S a
        have small : a * g b ≤ sum (List.range a) g := by
          have : ∀ i ∈ List.range a, g b ≤ g i := by
            intro i hi
            exact dec i b (Nat.le_of_lt_succ (Nat.lt_succ_of_lt
              (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hab')))
          calc a * g b = sum (List.range a) (fun _ => g b) := by
                rw [Half.const]; simp
            _ ≤ sum (List.range a) g := Half.mono this
        calc a * sum (List.range (b+1)) g
            = a * sum (List.range b) g + a * g b := by rw [expand, Nat.mul_add]
          _ ≤ b * sum (List.range a) g + sum (List.range a) g := by
              exact Nat.add_le_add prev small
          _ = (b+1) * sum (List.range a) g := by rw [Nat.succ_mul]
      · have : a = b + 1 := Nat.le_antisymm hab ge
        subst this
        exact Nat.le_refl _
  rw [hM t, hM s]
  exact key t s le

/-- Adding a constant (the `1` in `M(t) = 1 + α t + …`) preserves both
shapes, so the criterion applies to the paper's `M`. -/
theorem ratio_add_const {M : Nat → Nat} (ra : Ratio M) (c : Nat) :
    Ratio (fun t => c + M t) := by
  intro t s le
  simp only [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right c le) (ra t s le)

theorem mono_add_const {M : Nat → Nat} (mo : Mono M) (c : Nat) :
    Mono (fun t => c + M t) := fun t s le => Nat.add_le_add_left (mo t s le) c

/-- A linear term `α t` also keeps the ratio shape. -/
theorem ratio_add_linear {M : Nat → Nat} (ra : Ratio M) (a : Nat) :
    Ratio (fun t => a * t + M t) := by
  intro t s le
  simp only [Nat.mul_add]
  refine Nat.add_le_add ?_ (ra t s le)
  calc t * (a * s) = a * (t * s) := by ac_rfl
    _ = s * (a * t) := by ac_rfl
    _ ≤ s * (a * t) := Nat.le_refl _

end Erdos1206.Normalized
