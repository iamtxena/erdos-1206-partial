import Erdos1206.DriftBarrier

/-! Drift for jumps of size 1 and 9/5 at beta = 199/200.
The potential is v + 48v/(5(4v+5)) + 11v/(v+7). -/
namespace Erdos1206.PrefixTree.FastDrift

private def pos (x y : Nat) :=
  448000*x^9 + 5625600*x^8*y + 137616566*x^5*y^4 + 2956427781*x^4*y^5 +
  3741809274*x^3*y^6 + 193726474*x^2*y^7 + 2228524816*x*y^8 + 707410704*y^9

private def neg (x y : Nat) :=
  5195200*x^7*y^2 + 193694848*x^6*y^3

private theorem large (u y : Nat) : neg (u+3*y) y ≤ pos (u+3*y) y := by
  have eq : pos (u+3*y) y = neg (u+3*y) y +
      (448000*u^9 + 17721600*u^8*y + 274971200*u^7*y^2 + 2130921152*u^6*y^3 +
       8747411702*u^5*y^4 + 19576423791*u^4*y^5 + 36267716466*u^3*y^6 +
       118924920214*u^2*y^7 + 295409899252*u*y^8 + 276238948623*y^9) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

private theorem small (x u : Nat) : neg (3*x) (x+u) ≤ pos (3*x) (x+u) := by
  have eq : pos (3*x) (x+u) = neg (3*x) (x+u) +
      (276238948623*x^9 + 1599920839851*x^8*u + 3925088850306*x^7*u^2 +
       4902681776064*x^6*u^3 + 3364374632187*x^5*u^4 + 1345783974027*x^4*u^5 +
       359852201940*x^3*u^6 + 80694919194*x^2*u^7 + 13052270784*x*u^8 +
       707410704*u^9) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

/-- At v = a/b multiply the drift inequality by 200 b s² t² r w u l.
The left side consists of 13/20 times the potential, then the expected
linear jump, then the expected jumps of the two rational summands. -/
theorem scalar (a b : Nat) :
    let s := 4*a+5*b
    let t := a+7*b
    let r := 4*a+9*b
    let w := 20*a+61*b
    let u := a+8*b
    let l := 5*a+44*b
    26*a*(5*s^2*t^2+48*b*s*t^2+55*b*t*s^2)*r*w*u*l +
    280*b*s^2*t^2*r*w*u*l +
    4800*b^3*s*t^2*(w+9*r)*u*l + 7700*b^3*t*s^2*(l+9*u)*r*w ≤
      (200*a+199*b)*(s^2*t^2+48*b^2*t^2+77*b^2*s^2)*r*w*u*l := by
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
  have eq : (200*a+199*b)*(s^2*t^2+48*b^2*t^2+77*b^2*s^2)*r*w*u*l + neg a b =
      26*a*(5*s^2*t^2+48*b*s*t^2+55*b*t*s^2)*r*w*u*l +
      280*b*s^2*t^2*r*w*u*l +
      4800*b^3*s*t^2*(w+9*r)*u*l + 7700*b^3*t*s^2*(l+9*u)*r*w + pos a b := by
    unfold neg pos
    dsimp [w,r,t,s,u,l]
    grind
  omega

end Erdos1206.PrefixTree.FastDrift
