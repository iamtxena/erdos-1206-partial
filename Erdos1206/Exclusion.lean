import Erdos1206.Rotation
import Erdos1206.Sieve

/-!
Exclusion of unintended prime factors (Round 12, Claude).

In the variable-slope construction write `X + Y√(-3) = α β̄ γ²` with
norms `p, q, R`, and `U = pX - q²R`, `V = p²R - qX`. The four raw
bases are `U ± 3pY`, `V ± 3qY`. For a prime `ℓ ≥ 5` dividing all four,
one of the following holds:
two of `p, q, R` vanish mod ℓ; `γ ≡ 0` mod ℓ; or `p, q` are units,
`ℓ ∣ p³ - q³` and `ℓ ∣ Y`.
This is the mod-ℓ step in Astra_06_notes §2 ("Uniform exclusion of
unintended factors"). No coprimality `(Y,R) = 1` is assumed; it is a
consequence. `Form.prime_dvd` specializes to the `Rotation` data: any
prime `ℓ ≥ 5` dividing the removed common factor `k` either divides both
coordinates of `γ`, or divides `Y` and `p³ - q³`.
-/

namespace Erdos1206.Exclusion
open Rotation Sieve

variable {l : Nat}

private theorem split (hl : Sieve.Prime l) {x y : Int} (h : (l:Int) ∣ x*y) :
    (l:Int) ∣ x ∨ (l:Int) ∣ y := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases hl.split h with h | h
  · exact Or.inl (Int.ofNat_dvd_left.mpr h)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h)

private theorem small (_hl : Sieve.Prime l) {m : Nat} (hm : 0 < m) (h : (l:Int) ∣ (m:Int)) :
    l ≤ m := Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp h)

private theorem cancel2 (hl : Sieve.Prime l) (h2 : l ≠ 2) {x : Int} (h : (l:Int) ∣ 2*x) :
    (l:Int) ∣ x := by
  rcases split hl h with h | h
  · have := small hl (m := 2) (by decide) h; have := hl.1; omega
  · exact h

private theorem cancel3 (hl : Sieve.Prime l) (h3 : l ≠ 3) (h2 : l ≠ 2) {x : Int}
    (h : (l:Int) ∣ 3*x) : (l:Int) ∣ x := by
  rcases split hl h with h | h
  · have := small hl (m := 3) (by decide) h; have := hl.1; omega
  · exact h

private theorem sq (hl : Sieve.Prime l) {x : Int} (h : (l:Int) ∣ x*x) : (l:Int) ∣ x :=
  (split hl h).elim id id

private theorem comb {x y z : Int} (hx : (l:Int) ∣ x) (hy : (l:Int) ∣ y) (m n : Int)
    (e : z = m*x + n*y) : (l:Int) ∣ z :=
  e ▸ Int.dvd_add (Int.dvd_trans hx (Int.dvd_mul_left m x))
    (Int.dvd_trans hy (Int.dvd_mul_left n y))

private theorem comb1 {x z : Int} (hx : (l:Int) ∣ x) (m : Int) (e : z = m*x) :
    (l:Int) ∣ z := e ▸ Int.dvd_trans hx (Int.dvd_mul_left m x)

/-- A square vanishing mod ℓ in `Z[√-3]` forces the element to vanish (ℓ ≠ 2, 3). -/
theorem square_zero (hl : Sieve.Prime l) (h2 : l ≠ 2) (h3 : l ≠ 3) {c : Z}
    (h : (l:Int) ∣ (mul c c).1) (h' : (l:Int) ∣ (mul c c).2) :
    (l:Int) ∣ c.1 ∧ (l:Int) ∣ c.2 := by
  simp only [mul] at h h'
  have h' : (l:Int) ∣ 2*(c.1*c.2) := comb1 h' 1 (by grind)
  rcases split hl (cancel2 hl h2 h') with h1 | h1
  · have : (l:Int) ∣ 3*(c.2*c.2) := comb h h1 (-1) c.1 (by grind)
    exact ⟨h1, sq hl (cancel3 hl h3 h2 this)⟩
  · have : (l:Int) ∣ c.1*c.1 := comb h h1 1 (3*c.2) (by grind)
    exact ⟨sq hl this, h1⟩

/-- Multiplication by an element of unit norm mod ℓ is injective mod ℓ. -/
theorem unit_cancel (hl : Sieve.Prime l) {z w : Z} (hz : ¬ (l:Int) ∣ size z)
    (h : (l:Int) ∣ (mul z w).1) (h' : (l:Int) ∣ (mul z w).2) :
    (l:Int) ∣ w.1 ∧ (l:Int) ∣ w.2 := by
  simp only [mul, size] at h h' hz
  have e1 : (l:Int) ∣ (z.1^2+3*z.2^2)*w.1 := comb h h' z.1 (3*z.2) (by grind)
  have e2 : (l:Int) ∣ (z.1^2+3*z.2^2)*w.2 := comb h h' (-z.2) z.1 (by grind)
  exact ⟨(split hl e1).resolve_left hz, (split hl e2).resolve_left hz⟩

private theorem size_mul' (a b : Z) : size (mul a b) = size a * size b := by
  simp only [size, mul]; grind

private theorem size_bar' (a : Z) : size (bar a) = size a := by
  simp only [size, bar]; grind

/-- The local event lemma over the integers. -/
theorem events (hl : Sieve.Prime l) (h2 : l ≠ 2) (h3 : l ≠ 3) {a b c : Z}
    {p q r X Y : Int} (hp : size a = p) (hq : size b = q) (hr : size c = r)
    (hxy : mul (mul a (bar b)) (mul c c) = (X, Y))
    (e1 : (l:Int) ∣ p*X - q^2*r - 3*p*Y) (e2 : (l:Int) ∣ p*X - q^2*r + 3*p*Y)
    (e3 : (l:Int) ∣ p^2*r - q*X - 3*q*Y) (e4 : (l:Int) ∣ p^2*r - q*X + 3*q*Y) :
    ((l:Int) ∣ p ∧ (l:Int) ∣ q) ∨ ((l:Int) ∣ p ∧ (l:Int) ∣ r) ∨
    ((l:Int) ∣ q ∧ (l:Int) ∣ r) ∨ ((l:Int) ∣ c.1 ∧ (l:Int) ∣ c.2) ∨
    (¬ (l:Int) ∣ p ∧ ¬ (l:Int) ∣ q ∧ (l:Int) ∣ p^3 - q^3 ∧ (l:Int) ∣ Y) := by
  have hn : X^2 + 3*Y^2 = p*q*r^2 := by
    have := congrArg size hxy
    rw [size_mul', size_mul', size_mul', size_bar', hp, hq, hr] at this
    simp only [size] at this; grind
  have hU : (l:Int) ∣ p*X - q^2*r := cancel2 hl h2 (comb e1 e2 1 1 (by grind))
  have hV : (l:Int) ∣ p^2*r - q*X := cancel2 hl h2 (comb e3 e4 1 1 (by grind))
  have hpY : (l:Int) ∣ p*Y :=
    cancel3 hl h3 h2 (cancel2 hl h2 (comb e1 e2 (-1) 1 (by grind)))
  have hqY : (l:Int) ∣ q*Y :=
    cancel3 hl h3 h2 (cancel2 hl h2 (comb e3 e4 (-1) 1 (by grind)))
  by_cases dp : (l:Int) ∣ p
  · by_cases dq : (l:Int) ∣ q
    · exact Or.inl ⟨dp, dq⟩
    · have dX : (l:Int) ∣ X :=
        (split hl (comb dp hV (p*r) (-1) (by grind) : (l:Int) ∣ q*X)).resolve_left dq
      have : (l:Int) ∣ q*(q*r) := comb dp hU X (-1) (by grind)
      have dr := (split hl ((split hl this).resolve_left dq)).resolve_left dq
      exact Or.inr (Or.inl ⟨dp, dr⟩)
  · have dY := (split hl hpY).resolve_left dp
    by_cases dq : (l:Int) ∣ q
    · have dX : (l:Int) ∣ X :=
        (split hl (comb hU dq 1 (q*r) (by grind) : (l:Int) ∣ p*X)).resolve_left dp
      have : (l:Int) ∣ p*(p*r) := comb hV dX 1 q (by grind)
      have dr := (split hl ((split hl this).resolve_left dp)).resolve_left dp
      exact Or.inr (Or.inr (Or.inl ⟨dq, dr⟩))
    · have hW : (l:Int) ∣ (p^3 - q^3)*r := comb hU hV q p (by grind)
      by_cases dr : (l:Int) ∣ r
      · have dX : (l:Int) ∣ X := sq hl (comb dr dY (p*q*r) (-3*Y) (by grind))
        have hz : ¬ (l:Int) ∣ size (mul a (bar b)) := by
          rw [size_mul', size_bar', hp, hq]
          intro h; rcases split hl h with h | h <;> contradiction
        have hc := unit_cancel hl hz (by rw [hxy]; exact dX) (by rw [hxy]; exact dY)
        exact Or.inr (Or.inr (Or.inr (Or.inl (square_zero hl h2 h3 hc.1 hc.2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨dp, dq, (split hl hW).resolve_right dr, dY⟩)))

private theorem size_lift' (a : Vec) : size (lift a) = ((norm a : Nat) : Int) := by
  simp only [size, lift, norm]; push_cast; rfl

private theorem not_both (hl : Sieve.Prime l) {m n : Nat} (h : Nat.gcd m n = 1)
    (hm : l ∣ m) (hn : l ∣ n) : False := by
  have := Nat.dvd_gcd hm hn
  rw [h] at this
  have := Nat.le_of_dvd (by decide) this
  have := hl.1; omega

/-- Specialization to the `Rotation` construction. Every prime `ℓ ≥ 5` dividing the
removed common factor `k` divides both coordinates of `γ`, or divides `Y` and
`p³ - q³`. So if both events are excluded at every prime `ℓ > B₀`, the
large-prime part of `k` is trivial. -/
theorem prime_dvd {f : Data} {k : Nat} {w : Collisions.Quad} {a b c : Vec}
    (h : Form f k w) (e : Factors f a b c)
    (hl : Sieve.Prime l) (h2 : l ≠ 2) (h3 : l ≠ 3) (hk : l ∣ k) :
    (l ∣ c.1 ∧ l ∣ c.2) ∨ (l ∣ f.y ∧ (l:Int) ∣ (f.p:Int)^3 - (f.q:Int)^3) := by
  have hk' : (l:Int) ∣ (k:Int) := Int.natCast_dvd_natCast.mpr hk
  have ha := h.a; have hc := h.c; have hd := h.d; have hb := h.b
  have Ia : ((k*w.a : Nat) : Int) = f.p*f.x - f.q^2*f.r - 3*f.p*f.y := by
    have := congrArg (fun n : Nat => (n:Int)) ha; push_cast at this ⊢; grind
  have Ic : ((k*w.c : Nat) : Int) = f.p*f.x - f.q^2*f.r + 3*f.p*f.y := by
    have := congrArg (fun n : Nat => (n:Int)) hc; push_cast at this ⊢; grind
  have Id : ((k*w.d : Nat) : Int) = f.p^2*f.r - f.q*f.x - 3*f.q*f.y := by
    have := congrArg (fun n : Nat => (n:Int)) hd; push_cast at this ⊢; grind
  have Ib : ((k*w.b : Nat) : Int) = f.p^2*f.r - f.q*f.x + 3*f.q*f.y := by
    have := congrArg (fun n : Nat => (n:Int)) hb; push_cast at this Id ⊢; grind
  have dv (n : Nat) : (l:Int) ∣ ((k*n : Nat) : Int) := by
    push_cast; exact Int.dvd_trans hk' (Int.dvd_mul_right _ _)
  have hxy : mul (mul (lift a) (bar (lift b))) (mul (lift c) (lift c)) =
      ((f.x:Int), (f.y:Int)) := e.eq
  have r := events hl h2 h3 (by rw [size_lift', e.na]) (by rw [size_lift', e.nb])
    (by rw [size_lift', e.nc]) hxy (Ia ▸ dv w.a) (Ic ▸ dv w.c) (Id ▸ dv w.d) (Ib ▸ dv w.b)
  simp only [Int.natCast_dvd_natCast, lift] at r
  rcases r with ⟨hp, hq⟩ | ⟨hp, hr⟩ | ⟨hq, hr⟩ | hc | ⟨_, _, h3', hy⟩
  · exact (not_both hl e.left hp (Nat.dvd_trans hq (Nat.dvd_mul_right _ _))).elim
  · exact (not_both hl e.left hp
      (Nat.dvd_trans hr (Nat.dvd_trans (Nat.pow_two _ ▸ Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)))).elim
  · exact (not_both hl e.right hq
      (Nat.dvd_trans hr (Nat.dvd_trans (Nat.pow_two _ ▸ Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)))).elim
  · exact Or.inl hc
  · exact Or.inr ⟨hy, h3'⟩

end Erdos1206.Exclusion
