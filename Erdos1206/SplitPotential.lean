import Erdos1206.FastDrift

/-! # A potential beating 13/20 for the split jump set

R141 §3 proves the drift inequality (525) at `gamma = 13/20` with
`phi v = v + 48v/(5(4v+5)) + 11v/(v+7)` (`FastDrift.scalar`).
That potential is nearly extremal: its own supremum of admissible
`gamma` is `0.6525704...`.  Taking instead

  `phi v = v + (859/625) v/(v+1) + (22201/5000) v/(v+5/2)
              + (99209/5000) v/(v+15)`

-- again increasing, concave, `>= v`, with bounded derivative, so §3 applies
verbatim -- the same inequality holds at `gamma = 131/200 > 13/20`:

  `(beta+v) phi' v >= gamma phi v + (1/2)[(phi (v+1) - phi v) + (phi (v+9/5) - phi v)]`

at `beta = 199/200`.  Clearing the denominators
`1000000 (v+1)^2 (v+2) (v+15)^2 (v+16) (2v+5)^2 (2v+7) (5v+14) (5v+84) (10v+43)`
and homogenising `v = a/b` leaves exactly `neg a b <= pos a b` below.
`SplitBarrier.split_ceiling` caps this method at `gamma < 69/100`. -/
namespace Erdos1206.PrefixTree.SplitPotential

private def pos (x y : Nat) :=
  690000000*x^13 + 22436116000*x^12*y + 172070647400*x^11*y^2 +
       3491616800802*x^9*y^4 + 57504470883775*x^8*y^5 + 79578378170185*x^7*y^6 +
       3083372412548519*x^4*y^9 + 5679423551021440*x^3*y^10 + 51884848683300*x^2*y^11 +
       883138291560000*y^13

private def neg (x y : Nat) :=
  143628419380*x^10*y^3 + 542179757565468*x^6*y^7 + 766460644478281*x^5*y^8 +
       1441274835882000*x*y^12

private theorem large (u y : Nat) : neg (u+3*y) y ≤ pos (u+3*y) y := by
  have eq : pos (u+3*y) y = neg (u+3*y) y +
      (690000000*u^13 + 49346116000*u^12*y + 1464150823400*u^11*y^2 +
       24189935848820*u^10*y^3 + 257589613722402*u^9*y^4 + 1975550709843529*u^8*y^5 +
       11906192149947433*u^7*y^6 + 58116017111429253*u^6*y^7 +
       220942689350696792*u^5*y^8 + 611323737977610635*u^4*y^9 +
       1160250317076655405*u^3*y^10 + 1447592658443006115*u^2*y^11 +
       1138624337918026536*u*y^12 + 473699378091606480*y^13) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

private theorem small (x u : Nat) : neg (3*x) (x+u) ≤ pos (3*x) (x+u) := by
  have eq : pos (3*x) (x+u) = neg (3*x) (x+u) +
      (473699378091606480*x^13 + 2742218901436804632*x^12*u +
       8986409252083405179*x^11*u^2 + 22015317851218108602*x^10*u^3 +
       40010995404378648450*x^9*u^4 + 50730851808814729959*x^8*u^5 +
       43109882478520292943*x^7*u^6 + 23752292023020671568*x^6*u^7 +
       8035383016878348168*x^5*u^8 + 1489083011073732339*x^4*u^9 +
       125686169778749580*x^3*u^10 + 17465856288077700*x^2*u^11 +
       7156973282634000*x*u^12 + 883138291560000*u^13) := by
    unfold pos neg
    grind
  rw [eq]
  exact Nat.le_add_right _ _

/-- The cleared drift inequality at `beta = 199/200`, `gamma = 131/200`,
jumps `1` and `9/5`, for the potential above, on every rational `v = a/b`. -/
theorem drift (a b : Nat) : neg a b ≤ pos a b := by
  rcases Nat.le_total a (3*b) with h|h
  · have h' := small a (3*b-a)
    rw [Nat.add_sub_of_le h] at h'
    have pn : neg (3*a) (3*b) = 3^13 * neg a b := by unfold neg; grind
    have pp : pos (3*a) (3*b) = 3^13 * pos a b := by unfold pos; grind
    rw [pn,pp] at h'
    omega
  simpa only [Nat.sub_add_cancel h] using large (a-3*b) b

end Erdos1206.PrefixTree.SplitPotential
