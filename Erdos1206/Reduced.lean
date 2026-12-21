import Erdos1206.Eisenstein

/-!
Round 32 (Claude). Two facts used implicitly by the reduced-form search
of Astra_16 §3.

* `reduced_min`: for a Gauss-reduced integral form `|b| ≤ a ≤ c`, every
  nonzero integral vector has value at least `a`. So the least reduced
  coefficient of `Q/m` is its true minimum on the lattice.
* `reduced_hermite`: such a form satisfies `3a² ≤ 4ac-b²`. With the
  discriminant `12pC` of (67) this gives `a² ≤ 4pC`, i.e. λ ≤ 2√(pC).
* `rows_cube`: the three rows of §3 built from `(U,V,Y)` with
  `qV² = pU² + 3CY²` are cube-sum collisions. Combined with
  `spin_conic` this holds for every lattice vector (`spin_rows`).
-/

namespace Erdos1206.Reduced

open Erdos1206.Eisenstein

/-- Values of a reduced form on nonzero integral vectors are at least `a`. -/
theorem reduced_min {a b c : Int} {x : E} (hb1 : -a ≤ b) (hb2 : b ≤ a) (hac : a ≤ c)
    (hx : x ≠ (0,0)) : a ≤ a*x.1^2+b*x.1*x.2+c*x.2^2 := by
  have ha : 0 ≤ a := by omega
  have hc : 0 ≤ (c-a)*x.2^2 := Int.mul_nonneg (by omega) (by
    have := Int.sq_nonneg x.2; omega)
  by_cases hs : 0 ≤ x.1*x.2
  · have n1 := norm_pos hx
    have h1 : 0 ≤ a*(norm x-1) := Int.mul_nonneg ha (by omega)
    have h2 : 0 ≤ (a+b)*(x.1*x.2) := Int.mul_nonneg (by omega) hs
    unfold norm at h1
    grind
  · have hy : ((x.1,-x.2) : E) ≠ (0,0) := by
      intro e; apply hx; simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1 (by have := e.2; dsimp; omega)
    have n1 := norm_pos hy
    have h1 : 0 ≤ a*(norm ((x.1,-x.2) : E)-1) := Int.mul_nonneg ha (by omega)
    have hab : 0 ≤ a-b := by omega
    have hn : 0 ≤ -(x.1*x.2) := by omega
    have h2 : 0 ≤ (a-b)*(-(x.1*x.2)) := Int.mul_nonneg hab hn
    unfold norm at h1
    simp only at h1
    grind

/-- Hermite's bound for a reduced form. -/
theorem reduced_hermite {a b c : Int} (hb1 : -a ≤ b) (hb2 : b ≤ a) (hac : a ≤ c) :
    3*a^2 ≤ 4*a*c-b^2 := by
  have h1 : 0 ≤ 4*a*(c-a) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (a-b)*(a+b) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- In particular, the first coefficient of a reduced form of
discriminant `12 p C` (as in (67)) satisfies `a² ≤ 4 p C`. -/
theorem reduced_first_le {a b c p C : Int} (hb1 : -a ≤ b) (hb2 : b ≤ a) (hac : a ≤ c)
    (hd : 4*a*c-b^2 = 12*p*C) : a^2 ≤ 4*p*C := by
  have := reduced_hermite hb1 hb2 hac
  have e : 12*p*C = 3*(4*p*C) := by grind
  omega

/-- The three rows of Astra_16 §3 are cube-sum collisions. -/
theorem rows_cube {p q U V Y : Int} (h : q*V^2 = p*U^2+3*(p^3-q^3)*Y^2) :
    (3*q*Y-V)^3+(3*q*Y+V)^3 = (3*p*Y-U)^3+(3*p*Y+U)^3 ∧
    (U-3*p*Y)^3+(V+3*q*Y)^3 = (U+3*p*Y)^3+(V-3*q*Y)^3 ∧
    (U-3*p*Y)^3+(V+3*q*Y)^3 = (V-3*q*Y)^3+(U+3*p*Y)^3 := by
  have e1 : (3*q*Y-V)^3+(3*q*Y+V)^3-((3*p*Y-U)^3+(3*p*Y+U)^3) =
      18*Y*(q*V^2-(p*U^2+3*(p^3-q^3)*Y^2)) := by grind
  have e2 : (U-3*p*Y)^3+(V+3*q*Y)^3-((U+3*p*Y)^3+(V-3*q*Y)^3) =
      18*Y*(q*V^2-(p*U^2+3*(p^3-q^3)*Y^2)) := by grind
  rw [h,Int.sub_self,Int.mul_zero] at e1 e2
  refine ⟨by omega,by omega,by omega⟩

/-- Every vector `x`, for any lifts `a,b` of norms `p,q`, yields
cube-sum collisions via (69). No divisibility or primitivity is needed;
the lattice condition only governs the common factor `m` (`raw_dvd`). -/
theorem spin_rows {p q : Nat} {a b : E} (ha : norm a = p) (hb : norm b = q) (x : E) :
    let s := spin a b x
    let U := p*real2 s-(q:Int)^2*(2*norm x)
    let V := height p q a b x
    let Y := s.2
    (3*q*Y-V)^3+(3*q*Y+V)^3 = (3*p*Y-U)^3+(3*p*Y+U)^3 ∧
    (U-3*p*Y)^3+(V+3*q*Y)^3 = (U+3*p*Y)^3+(V-3*q*Y)^3 := by
  intro s U V Y
  have h := spin_conic ha hb x
  simp only at h
  have h' : (q:Int)*V^2 = p*U^2+3*((p:Int)^3-(q:Int)^3)*Y^2 := by
    simp only [V,U,Y,s]; grind
  exact ⟨(rows_cube h').1,(rows_cube h').2.1⟩

end Erdos1206.Reduced
