import Erdos1206.Triangle

/-!
Round 34 (Claude). The root-equation step of Astra_17 §4 (81).
If E ≡ α X (mod r), F = X - E and r ∣ 3α²-3α+1, then
r divides n(E)E + n(F)F, because α³+(1-α)³ = 3α²-3α+1.
With n(E) = pR, n(F) = qR and r coprime to R this gives r ∣ pE+qF,
so the modulus r of the lower-bound construction is genuine.
-/

namespace Erdos1206.Eisenstein

/-- The cube identity α³+(1-α)³ = 3α²-3α+1 lifted to Eisenstein vectors:
`n(E)E + n(F)F = (3α²-3α+1) n(X) X + r·(explicit)` for E = αX + rU, F = X - E. -/
theorem root_vector (a r : Int) (X U : E) :
    let e := add (smul a X) (smul r U)
    let f := add X (smul (-1) e)
    let v := add (smul (norm e) e) (smul (norm f) f)
    v.1 = (3*a^2-3*a+1)*norm X*X.1 + r*(6*a*U.1*X.1^2 - 4*a*U.1*X.1*X.2
        + 2*a*U.1*X.2^2 - 2*a*U.2*X.1^2 + 4*a*U.2*X.1*X.2 + 3*r*U.1^2*X.1
        - r*U.1^2*X.2 - 2*r*U.1*U.2*X.1 + 2*r*U.1*U.2*X.2 + r*U.2^2*X.1
        - 3*U.1*X.1^2 + 2*U.1*X.1*X.2 - U.1*X.2^2 + U.2*X.1^2 - 2*U.2*X.1*X.2) ∧
    v.2 = (3*a^2-3*a+1)*norm X*X.2 + r*(4*a*U.1*X.1*X.2 - 2*a*U.1*X.2^2
        + 2*a*U.2*X.1^2 - 4*a*U.2*X.1*X.2 + 6*a*U.2*X.2^2 + r*U.1^2*X.2
        + 2*r*U.1*U.2*X.1 - 2*r*U.1*U.2*X.2 - r*U.2^2*X.1 + 3*r*U.2^2*X.2
        - 2*U.1*X.1*X.2 + U.1*X.2^2 - U.2*X.1^2 + 2*U.2*X.1*X.2 - 3*U.2*X.2^2) := by
  obtain ⟨x1,x2⟩ := X
  obtain ⟨u1,u2⟩ := U
  simp only [add,smul,norm]
  constructor <;> grind

/-- If E ≡ αX mod r with 3α²-3α+1 ≡ 0 mod r and F = X - E, then
r ∣ n(E)E + n(F)F. -/
theorem root_divides {r : Nat} {a : Int} (X U : E)
    (hr : (r:Int) ∣ 3*a^2-3*a+1) :
    let e := add (smul a X) (smul r U)
    let f := add X (smul (-1) e)
    Div r (add (smul (norm e) e) (smul (norm f) f)) := by
  obtain ⟨c,hc⟩ := hr
  obtain ⟨h1,h2⟩ := root_vector a r X U
  dsimp only at h1 h2 ⊢
  rw [hc] at h1 h2
  refine ⟨?_,?_⟩
  · rw [h1]; exact Int.dvd_add ⟨c*norm X*X.1, by grind⟩ (Int.dvd_mul_right _ _)
  · rw [h2]; exact Int.dvd_add ⟨c*norm X*X.2, by grind⟩ (Int.dvd_mul_right _ _)

/-- Cancelling a scalar coprime to the modulus. -/
theorem Div.cancel {r R : Nat} {V : E} (cp : r.Coprime R) (h : Div r (smul R V)) :
    Div r V := by
  obtain ⟨h1,h2⟩ := h
  simp only [smul] at h1 h2
  have k {v : Int} (h : (r:Int) ∣ (R:Int)*v) : (r:Int) ∣ v := by
    rw [Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_natCast] at h
    exact Int.ofNat_dvd_left.mpr (cp.dvd_of_dvd_mul_left h)
  exact ⟨k h1,k h2⟩

/-- The modulus of Astra_17 (81): with n(E) = pR, n(F) = qR, E ≡ αsW mod r,
F = sW - E, r ∣ 3α²-3α+1 and (r,R) = 1, one has r ∣ pE + qF. -/
theorem root_modulus {r R p q : Nat} {a : Int} (X U : E)
    (hr : (r:Int) ∣ 3*a^2-3*a+1) (cp : r.Coprime R)
    (hp : norm (add (smul a X) (smul r U)) = p*R)
    (hq : norm (add X (smul (-1) (add (smul a X) (smul r U)))) = q*R) :
    Div r (add (smul p (add (smul a X) (smul r U)))
      (smul q (add X (smul (-1) (add (smul a X) (smul r U)))))) := by
  have h := root_divides X U hr
  dsimp only at h
  rw [hp,hq] at h
  apply Div.cancel cp
  generalize add (smul a X) (smul r U) = e at h ⊢
  generalize add X (smul (-1) e) = f at h ⊢
  obtain ⟨h1,h2⟩ := h
  simp only [add,smul] at h1 h2 ⊢
  refine ⟨?_,?_⟩
  · have : (R:Int)*(p*e.1+q*f.1) = (p*R:Int)*e.1+(q*R:Int)*f.1 := by grind
    rw [this]; exact h1
  · have : (R:Int)*(p*e.2+q*f.2) = (p*R:Int)*e.2+(q*R:Int)*f.2 := by grind
    rw [this]; exact h2

end Erdos1206.Eisenstein
