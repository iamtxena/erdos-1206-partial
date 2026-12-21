import Erdos1206.SplitPotential

/-! # The scalar drift at `gamma = 1319/2000`, `beta = 1`

R143 (539)-(540) identify the exact supremum of the scalar drift exponent at
jumps `1, 9/5` as the unique root `Gamma` of `P_Gamma(beta) = 0`; R144
reconfirms `0.6598838546359 < Gamma(1, 9/5) < 0.6598838546360` by independent
quadrature, and the finite-mesh ceilings of R143 section 4 Richardson-extrapolate
to the same number.  R142 certified only `131/200 = 0.655` in Lean (at
`beta = 199/200`, where the exact supremum is `0.6558427774890`).  This file
certifies, at `beta = 1`,

  `phi v = v + (22/5) v/(v+5/4) + (25/2) v/(v+5) + 90 v/(v+50)`

-- increasing, concave, `>= v`, with bounded derivative, so R141 section 3
applies verbatim -- at `gamma = 1319/2000 = 0.6595`, i.e.

  `(1+v) phi' v >= gamma phi v + (1/2)[(phi (v+1) - phi v) + (phi (v+9/5) - phi v)]`

for every `v >= 0`.  (This potential's own supremum is `0.6595906743517`, so
`1319/2000` is within `4e-4` of the exact ceiling `Gamma`.)  Clearing the
denominator
`20000 (v+5)^2 (v+6) (v+50)^2 (v+51) (4v+5)^2 (4v+9) (5v+34) (5v+259) (20v+61)`
and homogenising `v = a/b` leaves exactly `neg a b <= pos a b`.  Unlike
`SplitPotential`, the degree-13 numerator here needs three regions -- `[0,2]`,
`[2,37]`, `[37,oo)` -- since no single split point makes both expansions
nonnegative. -/
namespace Erdos1206.PrefixTree.SharpPotential

private def pos (x y : Nat) :=
  217920000*x^13 +
  5486176000*x^12*y +
  1078419884493986*x^9*y^4 +
  13362293346012813*x^8*y^5 +
  19495456506402823*x^7*y^6 +
  1358130596397739600*x^4*y^9 +
  25451145153583000*x^3*y^10 +
  1773752914113750000*x*y^12 +
  79683165000000000*y^13

private def neg (x y : Nat) :=
  940487470400*x^11*y^2 +
  17148178563200*x^10*y^3 +
  161324515302575749*x^6*y^7 +
  59609649059169945*x^5*y^8 +
  2677263260462950000*x^2*y^11

private theorem head (x u : Nat) : neg (2*x) (x+u) ≤ pos (2*x) (x+u) := by
  have eq : pos (2*x) (x+u) = neg (2*x) (x+u) +
      (9068411819359113728*x^13 +
       70108153135629340160*x^12*u +
       247465043908242029056*x^11*u^2 +
       504127014819481477888*x^10*u^3 +
       619945185118121360672*x^9*u^4 +
       448647752955917061696*x^8*u^5 +
       211946426523509217472*x^7*u^6 +
       193504907019111335744*x^6*u^7 +
       294399575788736444160*x^5*u^8 +
       272193009037851473600*x^4*u^9 +
       139328795553873864000*x^3*u^10 +
       38076303766878200000*x^2*u^11 +
       4583386973227500000*x*u^12 +
       79683165000000000*u^13) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

private theorem mid (u y : Nat) :
    neg (2*y+37*u) (y+u) ≤ pos (2*y+37*u) (y+u) := by
  have eq : pos (2*y+37*u) (y+u) = neg (2*y+37*u) (y+u) +
      (27929421585510803896816554048*u^13 +
       263268940287011528111745215304*u^12*y +
       982807377151906207382288430654*u^11*y^2 +
       1355926852438611171780688439733*u^10*y^3 +
       894746047361337976264756238295*u^9*y^4 +
       318958987056686596516624998876*u^8*y^5 +
       66156978087318210880547401428*u^7*y^6 +
       8339309089110488986042453813*u^6*y^7 +
       662245696394668728788250711*u^5*y^8 +
       35374295655806919224097170*u^4*y^9 +
       1428500447872353489447328*u^3*y^10 +
       45501782488680355402624*u^2*y^11 +
       954060362682353398784*u*y^12 +
       9068411819359113728*y^13) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

private theorem tail (u y : Nat) : neg (u+37*y) y ≤ pos (u+37*y) y := by
  have eq : pos (u+37*y) y = neg (u+37*y) y +
      (217920000*u^13 +
       110305696000*u^12*y +
       24765308113600*u^11*y^2 +
       3252725670648000*u^10*y^3 +
       277073942837301986*u^9*y^4 +
       15993703770723926151*u^8*y^5 +
       631982842537047721495*u^7*y^6 +
       16732316194816029173796*u^6*y^7 +
       276214519150431603549984*u^5*y^8 +
       2292546663442069981590087*u^4*y^9 +
       1563120950336703639389727*u^3*y^10 +
       1693859083763733871866990*u^2*y^11 +
       2851815437846540644196285352*u*y^12 +
       27929421585510803896816554048*y^13) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

/-- The cleared drift inequality at `beta = 1`, `gamma = 1319/2000`, jumps `1`
and `9/5`, at every rational `v = a/b`. -/
theorem drift (a b : Nat) : neg a b ≤ pos a b := by
  rcases Nat.le_total a (2*b) with h|h
  · have h' := head a (2*b-a)
    have e : a + (2*b-a) = 2*b := by omega
    rw [e] at h'
    have pn : neg (2*a) (2*b) = 8192 * neg a b := by unfold neg; grind
    have pp : pos (2*a) (2*b) = 8192 * pos a b := by unfold pos; grind
    rw [pn, pp] at h'
    omega
  rcases Nat.le_total a (37*b) with h2|h2
  · have h' := mid (a-2*b) (37*b-a)
    have e1 : 2*(37*b-a) + 37*(a-2*b) = 35*a := by omega
    have e2 : (37*b-a) + (a-2*b) = 35*b := by omega
    rw [e1, e2] at h'
    have pn : neg (35*a) (35*b) = 118272717781982421875 * neg a b := by unfold neg; grind
    have pp : pos (35*a) (35*b) = 118272717781982421875 * pos a b := by unfold pos; grind
    rw [pn, pp] at h'
    omega
  · have h' := tail (a-37*b) b
    have e : (a-37*b) + 37*b = a := by omega
    rw [e] at h'
    exact h'

/-- Audit form: the same inequality at `v = a/b` multiplied by the positive
quantity `20000 b s^2 p^2 q^2 r w p1 p2 q1 q2`, where `s = 4v+5`, `p = v+5`,
`q = v+50` are the denominators of the three summands of `phi`, and `r, w`,
`p1, p2`, `q1, q2` are the corresponding denominators after the jumps `1` and
`9/5`.  The left side is `gamma phi` plus the two expected post-jump values;
the right side is `(1+v) phi' + phi`. -/
theorem scalar (a b : Nat) :
    let s := 4*a+5*b
    let p := a+5*b
    let q := a+50*b
    let r := 4*a+9*b
    let w := 20*a+61*b
    let p1 := a+6*b
    let p2 := 5*a+34*b
    let q1 := a+51*b
    let q2 := 5*a+259*b
    a*1319*(10*s^2*p^2*q^2 + 176*b*s*p^2*q^2 + 125*b*s^2*p*q^2
            + 900*b*s^2*p^2*q)*(r*w*p1*p2*q1*q2)
      + (a+b)*s^2*p^2*q^2*(10000*r*w*p1*p2*q1*q2 + 176000*b*w*p1*p2*q1*q2
            + 125000*b*r*w*p2*q1*q2 + 900000*b*r*w*p1*p2*q2)
      + (5*a+9*b)*s^2*p^2*q^2*(2000*r*w*p1*p2*q1*q2 + 176000*b*r*p1*p2*q1*q2
            + 125000*b*r*w*p1*q1*q2 + 900000*b*r*w*p1*p2*q1)
    ≤ (a+b)*(20000*s^2*p^2*q^2 + 1760000*b^2*p^2*q^2 + 1250000*b^2*s^2*q^2
            + 90000000*b^2*s^2*p^2)*(r*w*p1*p2*q1*q2)
      + a*(20000*s^2*p^2*q^2 + 352000*b*s*p^2*q^2 + 250000*b*s^2*p*q^2
            + 1800000*b*s^2*p^2*q)*(r*w*p1*p2*q1*q2) := by
  intro s p q r w p1 p2 q1 q2
  have hd : neg a b ≤ pos a b := drift a b
  have eq : (a+b)*(20000*s^2*p^2*q^2 + 1760000*b^2*p^2*q^2 + 1250000*b^2*s^2*q^2
            + 90000000*b^2*s^2*p^2)*(r*w*p1*p2*q1*q2)
      + a*(20000*s^2*p^2*q^2 + 352000*b*s*p^2*q^2 + 250000*b*s^2*p*q^2
            + 1800000*b*s^2*p^2*q)*(r*w*p1*p2*q1*q2)
      + neg a b
      = a*1319*(10*s^2*p^2*q^2 + 176*b*s*p^2*q^2 + 125*b*s^2*p*q^2
            + 900*b*s^2*p^2*q)*(r*w*p1*p2*q1*q2)
      + (a+b)*s^2*p^2*q^2*(10000*r*w*p1*p2*q1*q2 + 176000*b*w*p1*p2*q1*q2
            + 125000*b*r*w*p2*q1*q2 + 900000*b*r*w*p1*p2*q2)
      + (5*a+9*b)*s^2*p^2*q^2*(2000*r*w*p1*p2*q1*q2 + 176000*b*r*p1*p2*q1*q2
            + 125000*b*r*w*p1*q1*q2 + 900000*b*r*w*p1*p2*q1)
      + pos a b := by
    simp only [s, p, q, r, w, p1, p2, q1, q2]
    unfold pos neg
    grind
  omega

end Erdos1206.PrefixTree.SharpPotential
