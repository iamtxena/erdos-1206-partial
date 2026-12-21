/-!
Round 48 (Claude). The polynomial core of the sharpness construction in
Astra_24 §3, (161): with `U = pX - q²R`, `V = p²R - qX`, one has the
rotation identity and the cube-difference identity, and hence, on the
norm surface `X² + 3Y² = pqR²`, the four raw outputs give a collision
`(U+3pY)³ + (V-3qY)³ = (U-3pY)³ + (V+3qY)³`.
Pure core Lean (`grind`), no Mathlib.
-/
namespace Erdos1206.RotationCollision

/-- The rotation identity of Astra_24 §3. -/
theorem rotation_identity (p q R X Y : Int) :
    p*((p*X - q^2*R)^2 + 3*p^2*Y^2) - q*((p^2*R - q*X)^2 + 3*q^2*Y^2)
      = (p^3 - q^3)*(X^2 + 3*Y^2 - p*q*R^2) := by
  grind

/-- The midpoint identity `qU + pV = (p³ - q³)R`. -/
theorem midpoint_identity (p q R X : Int) :
    q*(p*X - q^2*R) + p*(p^2*R - q*X) = (p^3 - q^3)*R := by
  grind

/-- Difference of cubes of a symmetric pair: `(U+t)³ - (U-t)³ = 2t(3U² + t²)`. -/
theorem cube_pair (U t : Int) : (U + t)^3 - (U - t)^3 = 2*t*(3*U^2 + t^2) := by
  grind

/-- The four raw outputs of (161) form a cube collision on the norm surface.
(Note the pairing: `U+3pY` is paired with `V-3qY`, not with `U-3pY`.) -/
theorem collision (p q R X Y : Int) (h : X^2 + 3*Y^2 = p*q*R^2) :
    (p*X - q^2*R + 3*p*Y)^3 + (p^2*R - q*X - 3*q*Y)^3
      = (p*X - q^2*R - 3*p*Y)^3 + (p^2*R - q*X + 3*q*Y)^3 := by
  have r := rotation_identity p q R X Y
  have e : X^2 + 3*Y^2 - p*q*R^2 = 0 := by omega
  rw [e, Int.mul_zero] at r
  have c1 := cube_pair (p*X - q^2*R) (3*p*Y)
  have c2 := cube_pair (p^2*R - q*X) (3*q*Y)
  -- difference of the two sides is 18Y · (rotation identity LHS) = 0
  have key : 2*(3*p*Y)*(3*(p*X - q^2*R)^2 + (3*p*Y)^2)
      = 2*(3*q*Y)*(3*(p^2*R - q*X)^2 + (3*q*Y)^2) := by
    have : 2*(3*p*Y)*(3*(p*X - q^2*R)^2 + (3*p*Y)^2)
        - 2*(3*q*Y)*(3*(p^2*R - q*X)^2 + (3*q*Y)^2)
        = 18*Y*(p*((p*X - q^2*R)^2 + 3*p^2*Y^2) - q*((p^2*R - q*X)^2 + 3*q^2*Y^2)) := by
      grind
    rw [r, Int.mul_zero] at this
    omega
  omega

/-- Sanity instance at the norm-surface point `(p,q,R,X,Y) = (1,3,1,0,1)`:
`(-6)³ + (-8)³ = (-12)³ + 10³ = -728`. -/
example : collision 1 3 1 0 1 (by decide) =
    collision 1 3 1 0 1 (by decide) := rfl

example : ((-6 : Int))^3 + (-8)^3 = (-12)^3 + 10^3 := by decide

end Erdos1206.RotationCollision
