import Erdos1206.FactorBudget

/-! Generator for the prime process with jumps of sizes one and two.
Here v = a/b, beta = 199/200, gamma = 3/5 and
phi(v) = v + 5v/(3(v+1)) + 8v/(v+4). -/
namespace Erdos1206.PrefixTree.SplitDrift

private def pos (x y : Nat) :=
  240*x^9 + 2457*x^8*y + 2122*x^7*y^2 + 194164*x^4*y^5 +
  493684*x^3*y^6 + 155304*x^2*y^7 + 65280*y^9

private def neg (x y : Nat) :=
  39973*x^6*y^3 + 75670*x^5*y^4 + 41344*x*y^8

private theorem large (u y : Nat) : neg (u+3*y) y ≤ pos (u+3*y) y := by
  have eq : pos (u+3*y) y = neg (u+3*y) y +
      (240*u^9 + 8937*u^8*y + 138850*u^7*y^2 + 1168073*u^6*y^3 +
       5770298*u^5*y^4 + 16947559*u^4*y^5 + 28575298*u^3*y^6 +
       25961751*u^2*y^7 + 14250674*u*y^8 + 8352720*y^9) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

private theorem small (x u : Nat) : neg (3*x) (x+u) ≤ pos (3*x) (x+u) := by
  have eq : pos (3*x) (x+u) = neg (3*x) (x+u) +
      (8352720*x^9 + 32422458*x^8*u + 192337503*x^7*u^2 + 368629131*x^6*u^3 +
       308654430*x^5*u^4 + 126336036*x^4*u^5 + 25124244*x^3*u^6 +
       2755560*x^2*u^7 + 463488*x*u^8 + 65280*u^9) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

/-- 600 b times the eight denominator factors times
gamma phi + (phi(v+1)+phi(v+2)-2phi(v))/2 <= (v+beta) phi'. -/
theorem scalar (a b : Nat) :
    let s := a+b
    let t := a+4*b
    let r := s+b
    let w := s+2*b
    let u := t+b
    let l := t+2*b
    120*a*(3*s^2*t^2+5*b*s*t^2+24*b*t*s^2)*r*w*u*l +
    900*b*s^2*t^2*r*w*u*l +
    500*b^3*s*t^2*(w+2*r)*u*l + 9600*b^3*t*s^2*(l+2*u)*r*w ≤
      (200*a+199*b)*(3*s^2*t^2+5*b^2*t^2+96*b^2*s^2)*r*w*u*l := by
  intro s t r w u l
  have p : neg a b ≤ pos a b := by
    rcases Nat.le_total a (3*b) with h|h
    · have h' := small a (3*b-a)
      rw [Nat.add_sub_of_le h] at h'
      have pn : neg (3*a) (3*b) = 3^9 * neg a b := by unfold neg; grind
      have pp : pos (3*a) (3*b) = 3^9 * pos a b := by unfold pos; grind
      rw [pn,pp] at h'
      omega
    simpa only [Nat.sub_add_cancel h] using large (a-3*b) b
  have eq : (200*a+199*b)*(3*s^2*t^2+5*b^2*t^2+96*b^2*s^2)*r*w*u*l + neg a b =
      120*a*(3*s^2*t^2+5*b*s*t^2+24*b*t*s^2)*r*w*u*l +
      900*b*s^2*t^2*r*w*u*l +
      500*b^3*s*t^2*(w+2*r)*u*l + 9600*b^3*t*s^2*(l+2*u)*r*w + pos a b := by
    unfold neg pos
    dsimp [w,r,t,s,u,l]
    grind
  omega

end Erdos1206.PrefixTree.SplitDrift
