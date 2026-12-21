import Erdos1206.PairInvariant

/-!
Round 78 (Claude). The degree step of R77 §2 ("a short interval in a
single coordinate"): a binary quadratic form vanishing at three points
of an affine line `γ₁ = c ≠ 0` with distinct second coordinates is zero.
Hence agreement of two (scaled, pulled back) forms at three such points
gives an identity of forms, which is exactly the hypothesis of
`PairInvariant.invariant`. Also the collinearity step: three integer
points whose 3×3 determinant is smaller than one in absolute value are
collinear, i.e. satisfy the affine interpolation identity.
-/
namespace Erdos1206.ThreePoint
open Rulings Rotation PairInvariant

theorem vanish_three {F : Bin} {c x₁ x₂ x₃ : Int} (hc : c ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (e₁ : val F (c,x₁) = 0) (e₂ : val F (c,x₂) = 0) (e₃ : val F (c,x₃) = 0) :
    F.a = 0 ∧ F.b = 0 ∧ F.c = 0 := by
  simp only [val] at e₁ e₂ e₃
  have f12 : (x₁ - x₂) * (2*F.b*c + F.c*(x₁+x₂)) = 0 := by grind
  have f13 : (x₁ - x₃) * (2*F.b*c + F.c*(x₁+x₃)) = 0 := by grind
  have g12 := (Int.mul_eq_zero.mp f12).resolve_left (by omega)
  have g13 := (Int.mul_eq_zero.mp f13).resolve_left (by omega)
  have k : (x₂ - x₃) * F.c = 0 := by grind
  have hC : F.c = 0 := (Int.mul_eq_zero.mp k).resolve_left (by omega)
  have bc : (2*F.b) * c = 0 := by rw [hC] at g12; grind
  have hB : F.b = 0 := by
    have := (Int.mul_eq_zero.mp bc).resolve_right hc
    omega
  have ac : F.a * (c*c) = 0 := by rw [hB, hC] at e₁; grind
  have hA : F.a = 0 := (Int.mul_eq_zero.mp ac).resolve_right (Int.mul_ne_zero hc hc)
  exact ⟨hA, hB, hC⟩

def sub (F G : Bin) : Bin := ⟨F.a - G.a, F.b - G.b, F.c - G.c⟩

theorem val_sub (F G : Bin) (z : Z) : val (sub F G) z = val F z - val G z := by
  simp only [val, sub]; grind

theorem agree_three {F G : Bin} {c x₁ x₂ x₃ : Int} (hc : c ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (e₁ : val F (c,x₁) = val G (c,x₁)) (e₂ : val F (c,x₂) = val G (c,x₂))
    (e₃ : val F (c,x₃) = val G (c,x₃)) : F = G := by
  have := vanish_three (F := sub F G) hc h12 h13 h23
    (by rw [val_sub]; omega) (by rw [val_sub]; omega) (by rw [val_sub]; omega)
  obtain ⟨a, b, c'⟩ := this
  simp only [sub] at a b c'
  cases F; cases G; simp only [Bin.mk.injEq] at *; omega

theorem val_scale (t : Int) (F : Bin) (z : Z) : val (scale t F) z = t * val F z := by
  simp only [val, scale]; grind

/-- Three values of `γ₂` on the line `γ₁ = c` at which the primed form, pulled
back by the linear map `γ ↦ γ₁ x + γ₂ y`, agrees with the prescribed scaled
unprimed form, force an identity of forms. -/
theorem pulled_identity {F G : Bin} {x y : Z} {u w c x₁ x₂ x₃ : Int} (hc : c ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (e : ∀ t, t = x₁ ∨ t = x₂ ∨ t = x₃ →
      u * val F (c,t) = w * val G (x.1*c + y.1*t, x.2*c + y.2*t)) :
    scale u F = scale w (pull G x y) := by
  apply agree_three hc h12 h13 h23 <;>
  · rw [val_scale, val_scale, val_pull]
    exact e _ (by simp)

/-- Two scaled identities at the same three points give equality of the
projective invariant (290). -/
theorem same_of_three {F H G K : Bin} {x y : Z} {u v w c x₁ x₂ x₃ : Int}
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (eF : ∀ t, t = x₁ ∨ t = x₂ ∨ t = x₃ →
      u * val F (c,t) = w * val G (x.1*c + y.1*t, x.2*c + y.2*t))
    (eH : ∀ t, t = x₁ ∨ t = x₂ ∨ t = x₃ →
      v * val H (c,t) = w * val K (x.1*c + y.1*t, x.2*c + y.2*t)) :
    Same F H G K :=
  invariant hu hv (pulled_identity hc h12 h13 h23 eF) (pulled_identity hc h12 h13 h23 eH)

/-- 3×3 determinant of the columns `1, a, b` at three points. -/
def det3 (a₁ a₂ a₃ b₁ b₂ b₃ : Int) : Int :=
  (a₂ - a₁) * (b₃ - b₁) - (a₃ - a₁) * (b₂ - b₁)

/-- An integer determinant of absolute value below one vanishes; equivalently
the three points satisfy the affine interpolation identity. -/
theorem collinear_of_small {a₁ a₂ a₃ b₁ b₂ b₃ : Int}
    (small : (det3 a₁ a₂ a₃ b₁ b₂ b₃).natAbs < 1) :
    (a₂ - a₁) * (b₃ - b₁) = (a₃ - a₁) * (b₂ - b₁) := by
  have : det3 a₁ a₂ a₃ b₁ b₂ b₃ = 0 := by omega
  unfold det3 at this; omega

end Erdos1206.ThreePoint
