import Erdos1206.DensePadding
import Erdos1206.SeedCompression
import Erdos1206.BandCharge
import Erdos1206.PaddedScale
import Erdos1206.SlopeConic
import Erdos1206.LocalSlope
import Erdos1206.SeedColour
import Erdos1206.Profile
import Erdos1206.SlotTypes
import Erdos1206.Descent
import Erdos1206.BandRounding
import Erdos1206.ShapeRecovery
import Erdos1206.PairInvariant
import Erdos1206.ThreePoint
import Erdos1206.TwoMatchings
import Erdos1206.Simultaneous
import Erdos1206.StarRule
import Erdos1206.Induced
import Erdos1206.FourLabels
import Erdos1206.SharedRanges
import Erdos1206.SharedPrime
import Erdos1206.FractionalCover
import Erdos1206.Layer300
import Erdos1206.MinimalCover
import Erdos1206.RowPairing
import Erdos1206.Mixture
import Erdos1206.MatchingGame
import Erdos1206.DeficitSeries
import Erdos1206.PrimeLinks
import Erdos1206.RoughSums
import Erdos1206.FiniteSlices
import Erdos1206.TicketAccuracy
import Erdos1206.DivisorSampling
import Erdos1206.WindowRotation
import Erdos1206.CubicChart
import Erdos1206.SharpScores
import Erdos1206.RotationCollision
import Erdos1206.SieveLift
import Erdos1206.ParamBox
import Erdos1206.ProgressionRegion
import Erdos1206.ProgressionMaximal
import Erdos1206.ProgressionDifference
import Erdos1206.SortCheck
import Erdos1206.HalfThousand
import Erdos1206.Tensor
import Erdos1206.CubicSeed
import Erdos1206.ProgressionTail
import Erdos1206.Dilation
import Erdos1206.ProgressionDirections
import Erdos1206.ProgressionSparse
import Erdos1206.PairRealization
import Erdos1206.PairHull
import Erdos1206.Corner
import Erdos1206.Representative
import Erdos1206.Group
import Erdos1206.Powers
import Erdos1206.Rough
import Erdos1206.Dyadic
import Erdos1206.Composite
import Erdos1206.Split
import Erdos1206.Packing
import Erdos1206.Local
import Erdos1206.Narrow
import Erdos1206.Rotation
import Erdos1206.RotationSpacing
import Erdos1206.Slopes
import Erdos1206.Polar
import Erdos1206.Angular
import Erdos1206.Labels
import Erdos1206.Inert
import Erdos1206.Drift
import Erdos1206.CubeRoots
import Erdos1206.PrimePower
import Erdos1206.EndpointSieve
import Erdos1206.SlopeProduct
import Erdos1206.ExactSlopes
import Erdos1206.TwoSlopes
import Erdos1206.ChartProducts
import Erdos1206.ChartNorms
import Erdos1206.Complement
import Erdos1206.Eisenstein
import Erdos1206.Reduced
import Erdos1206.Triangle
import Erdos1206.Root
import Erdos1206.LiftClasses
import Erdos1206.ResidueRotation
import Erdos1206.ResidueInverse
import Erdos1206.ResidueLift
import Erdos1206.RotationPowers
import Erdos1206.Density
import Erdos1206.Compact
import Erdos1206.Parity
import Erdos1206.Collisions
import Erdos1206.Alteration
import Erdos1206.Counting
import Erdos1206.Exclusion
import Erdos1206.Content
import Erdos1206.Rulings
import Erdos1206.Review14
import Erdos1206.Volume
import Erdos1206.Moment
import Erdos1206.SoftCover
import Erdos1206.Triples
import Erdos1206.Greedy
import Erdos1206.Families
import Erdos1206.Fibre
import Erdos1206.Cofactors
import Erdos1206.Certificate
import Erdos1206.Collinear
import Erdos1206.CollinearRows
import Erdos1206.Paired
import Erdos1206.BoundedDegree
import Erdos1206.Residual
import Erdos1206.Extract
import Erdos1206.Extensions
import Erdos1206.Occupancy
import Erdos1206.CapSum
import Erdos1206.Marginal
import Erdos1206.Polarization
import Erdos1206.Isolates
import Erdos1206.Swap
import Erdos1206.Decoder
import Erdos1206.Concentration
import Erdos1206.FreeBits
import Erdos1206.UniformBits
import Erdos1206.BoundedDifferences
import Erdos1206.NormLinks
import Erdos1206.SliceTail
import Erdos1206.ContainerEntropy
import Erdos1206.DecoderVariation
import Erdos1206.CoverWidth
import Erdos1206.Chain
import Erdos1206.Deficiency
import Erdos1206.RowExcess
import Erdos1206.RowSharp
import Erdos1206.PairCharge
import Erdos1206.PairFocus
import Erdos1206.ThinCopies
import Erdos1206.PrefixTree
import Erdos1206.ColumnMass
import Erdos1206.PrunedTree
import Erdos1206.InertPowers
import Erdos1206.TransversalSearch
import Erdos1206.TreeDepth
import Erdos1206.TerminalWeight
import Erdos1206.PairLabels
import Erdos1206.SliceLinks
import Erdos1206.SliceCovariance
import Erdos1206.NormFibres
import Erdos1206.Allocations
import Erdos1206.Capture

/-!
Bounds for Sidon subsets of the cubes.

* `GlobalDensity.sampling` transfers an eventual density cap to tests
  recovered from random divisors. `GlobalDensity.vanishes_of_deficit`
  iterates a loss on such tests down to zero density.
  `GlobalDensity.vanishes_iff_superlinear` gives the equivalent global
  collision estimate on arbitrary dense lists.
  `GlobalDensity.superlinear_of_smooth` separates the arithmetic
  sampling input from collision forcing in the smooth population.
* `Tensor.Bounds.product` and `Tensor.Bounds.fourth` give the fourth moment
  lower bound for products of local laws with a uniform spectral bound.
* `cubeSidon_interval` and `cubeSidon_interval_sharp` give a sharp uniform
  criterion for retaining an entire interval.
* `cubeSidon_progression_obstruction` rules out keeping a fixed residue class.
  `cubeSidon_progression_length` makes the bound explicit.
* `cube_collision_progression_gap` bounds spacing in a reduced class.
  `cubeSidon_reduced_class` gives the threshold (9+√249)/6 times the
  square of the step, with `reduced_class_near_sharp` within 10⁻¹².
  For steps prime to 3, `cubeSidon_reduced_class_unit_three` raises the
  threshold to 4+√52, with a collision within 10⁻¹³.
* `avoid_small_part` gives near-linear sets avoiding all collisions with
  bounded squarefree part of the conic coefficient product.
* `reduced_collision_count` bounds all collisions in reduced classes at
  one step. `cubeSidon_progression_four_sevenths_sub` gives whole
  progressions of every exponent below 4/7 at every height.
  `reduced_collision_tail` counts all reduced steps above a cutoff.
  `cubeSidon_progression_five_eighths_sub` gives a whole reduced class
  of every exponent below 5/8 for every N.
* `ProgressionHeight.lcm_count` counts all step incidences with small
  lcm, including multiple steps for the same row.
  `erdos_1206_of_sparse_labels` can discard every primitive family
  with a power saving in the number of labels at the full step.
  `dense_avoiding_shifted_labels` allows any centre f(n) for J.
  `erdos_1206_of_sparse_steps` and `ProgressionSparse.dense` allow
  the reduced step to be chosen separately for each row.
* `ProgressionShift.nonzero` counts all reduced steps near a rational
  quadratic centre. `ProgressionScores.three_scores` bounds the
  product of the three shifted scores by the seventh power of the
  gap divided by 64 at step one.
* `SharpScores.sharp` gives primitive collisions at every integer
  parameter t ≥ 24 with all three full steps equal to one. Each
  shifted lcm has cube at least the seventh power of the height
  divided by 10¹¹, uniformly over integer shifts.
* `WindowRotation.frequency_bound` gives a nonzero norm for every nonzero
  frequency across two separated square classes. `WindowRotation.pair`
  constructs collisions near the two real double points.
* `CubicChart.inverse`, `recover` and `positive` give a quadratic
  projective inverse for a cubic parametrization of ordered
  collisions. `CubicChart.jacobian` checks its first three rows.
* `ProgressionDual.of_label` identifies the second root of the
  quadratic in the first sum and its exact reduced denominator.
  `primitive_direction_count` allows A arbitrary rational directions.
  `dense_avoiding_low_directions` discards every multiple of the
  primitive maxima with small second-root height.
* `short_label_dilations` bounds all dilations of rows with a small
  lcm of the conic parameters. This includes large reduced steps.
  `dense_avoiding_short_labels` excludes all multiples of their heights.
  `erdos_1206_of_long_labels` reduces the linear question to the rest.
* `cubeSidon_window_omissions` forces linear losses in every fixed relative
  window and residue class, even with local colours.
* `cubeSidon_upper_bound_packed` counts disjoint dilations of two collisions.
* `Cofactors.cubeSidon_upper_bound_256` gives an explicit upper density
  of 0.924575667 from 256 rows on 1,024 distinct smooth integers.
* `Collinear.half_bound` excludes collinear difference triples in the
  half-width band. `Collinear.rotation` constructs variable-slope triples.
* `IsCubeSidon.of_flat_moments` bounds omissions from below when the
  four endpoint second moments are close to minimal.
* `cubeSidon_triples_moment` combines triples of equal differences with
  a bound in terms of the four endpoint second moments.
* `Greedy.disjoint` packs the 3367 sextuples on a denser greedy scale set
  (density ≈ 0.5905 versus 187/324 for `Triples.Allowed`).
* `cubeSidon_gadgets_moment` allows families of any size with equal sums
  or differences. `cubeSidon_cofactor_bound` counts omissions in a packing
  that changes with the cofactor.
* `Fibre.permutation` proves the local quadratic permutation criterion
  used in the endpoint calculation.
* `CubeProgression.signed` proves that twice a nonzero cube has only
  the diagonal representation. `Good.strict` excludes repeated bases
  and `Corner.completion` proves uniqueness given any three bases.
* `Corner.classify` characterizes the six-edge seven-point configuration.
  `Corner.price` checks the weighted cover obstruction.
* `cubeSidon_weighted_selection`, `cubeSidon_supersaturation` and
  `cubeSidon_of_collision_count` give the fourth-power selection bound
  with arbitrary rational probabilities and its optimized constant.
* `cubeSidon_three_fifths` uses the determinant count in `Erdos1206.Counting`
  to retain a large subset of a longer interval.
* `cubeSidon_seven_ninths_sub` combines an integral conic count with
  conditional expectations to achieve every exponent below 7/9.
* `cubeSidon_eight_ninths_sub` uses projective spacing on three conics
  to achieve every exponent below 8/9.
* `Polar.slope_count` uses submoduli of all three conic coefficients.
  `Inert.slope` and `Inert.split_step` restrict which slopes occur.
  `Angular.rays` counts all heights within one polar congruence class.
* `CubeRoots.box_count` bounds primitive slope pairs satisfying a divisor
  condition, including prime powers and the exceptional prime 3.
* `EndpointSieve.split_of_hit` and `EndpointSieve.sieve_bound` check the arithmetic
  of the construction avoiding small slopes in the Round 23 notes.
* `SlopeProduct.gcd_product` and `four_norms` give exact products on
  primitive collisions. `TwoSlopes.injective` proves that any two
  slope ratios determine an ordered primitive collision.
* `ChartProducts.Eqn.products` and `Eqn.total` relate all three
  pairs of inverse rotations on the normalized cubic.
* `Complement.all_charts` gives the exact product of each pair of
  complementary rotation gcds, including at the primes 2 and 3.
* `Eisenstein.raw_dvd`, `discriminant` and `ellipse` give the
  lattice modulus, binary discriminant and spacing for a rotation.
* `Eisenstein.lattice_basis` and `split_pair` build the kernel basis and
  the Eisenstein factors of a conic point. `reduced_basis` proves that
  reduction attains the true minimum. `below_iff` characterizes the
  minimum exactly. `collision_cutoffs` applies this test to all three charts.
* `Eisenstein.lift_classes` and `Lift.units` give one or two lift classes
  for every signed joint primitive point, including ramification at 3.
* `ResidueRotation.minors` and `first_digit` give the four Jacobian minors
  and the linearization of the normalized rotation modulo a square.
* `ResidueInverse.power_inverse` and `power_lift` give unique lifts of the
  normalized chart above every image row with nonzero first pair at p > 3.
* `RotationPowers.classify` proves that the only relation among like
  powers of the entries is the cubic equation and its multiples.
  `IsCubeSidon.soft_cover` tests all four endpoints with bounded scores.
* `Eisenstein.weighted_triangle` and `pell_unit` support the repeated-slope
  estimate. `local_conic` gives a congruence solution for every first coordinate.
* `Drift.single_change` and `Drift.step` check local steps of a
  probabilistic refinement of the lower bound in the Round 21 notes.
* `IsCubeSidon.omit_collinear` applies two-window averaging to
  overlapping triples from `Collinear.triple_valid`.
* `Rotation.inverse` recovers a reduced rotation from every primitive
  collision. `RotationSpacing.collision_count` packs several slopes
  at once by fixing a divisor, a denominator and two residue labels.
* `Rotation.injective` recovers the six parameters of a variable-slope
  family even after removing a common factor from all four bases.
* `Content.normalize` proves the exact gcd and a common invertible residue
  for the rotation family under local congruences and exclusions.
* `Rulings.denominators` bounds the product of the two denominators
  for a pair of forms with square determinant ratio.
* `Volume.count` bounds the number of distinct rational isometries of
  one sign with bounded denominators and bounded first columns.
* `Local.star` constructs distinct collisions at one vertex from norm
  representations in a sector.
* `local_monochromatic_obstruction` rules out a linear exception budget
  for colourings unchanged by multiplication by numbers 1 modulo a fixed D.
* `cubeSidon_infinite_of_weighted_exceptions` gives one set of positive
  lower density under the same hypothesis as the finite weighted reduction.
* `cubeSidon_infinite_of_divisor_colours` only requires positive proportions
  on divisor-closed prefixes, without bounds on sums of reciprocals.
* `Group.exponent`: cancelling colourings are finite group characters.
* `rough_dyadic_obstruction` gives a necessary deletion bound along a subsequence.
* `divisor_closed_zero_density_of_matchings` reduces a sublinear bound on
  divisor-closed lists to a rough matching estimate.
* `terminal_divisor_budget` controls omitted numbers with large prime factors.
* `Composite.prime_factor_cap`: composite vertices of L_r up to X use only
  primes p with p^r ≤ X^(r-1).
* `cubeSidon_infinite_of_rough_blockers` needs only terminal densities.
* `forced_singleton_iff` characterizes individually forced primitive edges.
* `composite_gadget_bound` limits what disjoint gadgets can prove.
* `gadget_budget` extends the coprime budget to uncolourable edge families.
* `Split.paired_root_bound` obstructs split polynomial parametrisations.
* `additive_two_obstruction` rules out a completely additive two-colouring.
  `erdos_1206_of_weighted_exceptions` permits some monochromatic edges.
-/

namespace Erdos1206

/-- A finite list of natural numbers forms a cube Sidon set if all pairwise sums
    `a^3 + b^3` (with `a ≤ b`) are uniquely determined. -/
def IsCubeSidon (A : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≤ b → c ≤ d → a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → a = c ∧ b = d

/-- Toy verified example: `{1, 2, 3, 4}` is a cube Sidon set. -/
theorem cubeSidon_1_to_4 : IsCubeSidon [1, 2, 3, 4] := by
  intro a ha b hb c hc d hd hab hcd heq
  simp at ha hb hc hd
  rcases ha with rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl <;>
  rcases hd with rfl | rfl | rfl | rfl <;>
  omega

/-! ## Collision parameters and intervals -/

theorem cube_mod_six (a : Nat) : a^3 % 6 = a % 6 := by
  rw [Nat.pow_mod]
  have h : ∀ i : Fin 6, i.val ^ 3 % 6 = i.val := by decide
  exact h ⟨_, Nat.mod_lt a (by decide)⟩

private theorem sq_mod_two (a : Nat) : a^2 % 2 = a % 2 := by
  rw [Nat.pow_mod]
  have h : ∀ i : Fin 2, i.val ^ 2 % 2 = i.val := by decide
  exact h ⟨_, Nat.mod_lt a (by decide)⟩

theorem cube_pair_identity {a b : Nat} (hab : a ≤ b) :
    4 * (a^3 + b^3) = (a+b)^3 + 3*(a+b)*(b-a)^2 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  grind

/-- The positive integral remainder r controls collisions at a fixed sum gap k. -/
theorem collision_parameters {s k x y : Nat} (hk : k > 0)
    (h : s^3 + 3*s*x^2 = (s+k)^3 + 3*(s+k)*y^2) :
    ∃ r : Nat, 0 < r ∧ x^2 = y^2 + k*(s+k) + r ∧ 3*s*r = k*(k^2 + 3*y^2) := by
  have he : 3*s*x^2 = 3*s*(y^2 + k*(s+k)) + k*(k^2 + 3*y^2) := by
    grind
  have hp : 0 < k*(k^2 + 3*y^2) :=
    Nat.mul_pos hk (Nat.add_pos_left (Nat.pow_pos hk) _)
  have hl : y^2 + k*(s+k) < x^2 :=
    Nat.lt_of_mul_lt_mul_left (by rw [he]; omega : 3*s*(y^2 + k*(s+k)) < 3*s*x^2)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hl)
  refine ⟨r, by omega, hr, ?_⟩
  rw [hr, Nat.mul_add (3*s)] at he
  exact Nat.add_left_cancel he

namespace ProgressionScores
open Collisions

private theorem unit_chart {s k x y : Nat} (hk : 0 < k) (hk2 : k%2 = 0)
    (hxy : x%2 = y%2) (he : s^3+3*s*x^2 = (s+k)^3+3*(s+k)*y^2) :
    ∃ J, Chart s k y 1 (k/2) J := by
  obtain ⟨r,hr,hx,hf⟩ := collision_parameters hk he
  have hd : k*(s+k)%2 = 0 := by rw [Nat.mul_mod,hk2]; simp
  have := sq_mod_two x
  have := sq_mod_two y
  have er : r = 2*(r/2) := by omega
  have ek : k = 2*(k/2) := by omega
  refine ⟨r/2,by decide,by omega,by omega,by omega,y,(Nat.one_mul _).symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [er,ek] at hf
  grind

private theorem sub_pair {a b : Nat} (h : a ≤ b) :
    (b-a)^3+3*(b-a)*(b+a)^2+4*a^3 = 4*b^3 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  grind

/-- All three signed arrangements have integral labels at step one.
The three floor-shift scores have geometric mean at most k^(7/3)/4. -/
theorem three_scores {N : Nat} {w : Quad} (hw : Good N w) (prim : Rotation.gcd w = 1) :
    let k := w.c+w.d-(w.a+w.b)
    let n := k/2
    ∃ J₁ J₂ J₃,
      Chart (w.a+w.b) k (w.d-w.c) 1 n J₁ ∧ Chart (w.b-w.d) k (w.c+w.a) 1 n J₂ ∧ Chart (w.b-w.c) k (w.d+w.a) 1 n J₃ ∧
      64*(score n J₁ * score n J₂ * score n J₃) ≤ k^7 := by
  let k := w.c+w.d-(w.a+w.b)
  have ⟨_,ac,cd,db,_,he⟩ := hw
  have hk := Collisions.gap ac cd db he
  have hk' : w.c+w.d = w.a+w.b+k := by unfold k; omega
  have hk0 : 0 < k := by omega
  have h6 := congrArg (· % 6) he
  rw [Nat.add_mod, Nat.add_mod (w.c^3), cube_mod_six, cube_mod_six,
    cube_mod_six, cube_mod_six, ← Nat.add_mod, ← Nat.add_mod] at h6
  have hk2 : k%2 = 0 := by omega
  obtain ⟨J₁,h₁⟩ := unit_chart (s := w.a+w.b) (x := w.b-w.a) (y := w.d-w.c)
    hk0 hk2 (by omega) (by rw [← hk',← cube_pair_identity (by omega),← cube_pair_identity cd,he])
  obtain ⟨J₂,h₂⟩ := unit_chart (s := w.b-w.d) (x := w.b+w.d) (y := w.c+w.a)
    hk0 hk2 (by omega) (by
      rw [show w.b-w.d+k = w.c-w.a by omega]
      have := sub_pair (Nat.le_of_lt db)
      have := sub_pair (Nat.le_of_lt ac)
      omega)
  obtain ⟨J₃,h₃⟩ := unit_chart (s := w.b-w.c) (x := w.b+w.c) (y := w.d+w.a)
    hk0 hk2 (by omega) (by
      rw [show w.b-w.c+k = w.d-w.a by omega]
      have := sub_pair (show w.c ≤ w.b by omega)
      have := sub_pair (show w.a ≤ w.d by omega)
      omega)
  exact ⟨J₁,J₂,J₃,h₁,h₂,h₃,product hw prim rfl h₁ h₂ h₃⟩

end ProgressionScores

/-- The two divisibility constraints are symmetric in the two pairs.
Eliminating s puts (x,y) on a conic depending only on k and r. -/
theorem collision_conic {s k r x y : Nat}
    (hx : x^2 = y^2 + k*(s+k) + r) (hy : 3*s*r = k*(k^2 + 3*y^2)) :
    3*(s+k)*(r+k^2) = k*(k^2 + 3*x^2) ∧
    3*r*x^2 = 3*(r+k^2)*y^2 + k^4 + 3*k^2*r + 3*r^2 := by
  grind

-- The remainder is even, so r ≥ 2. At k = 6 this gives s ≤ 3y² + 36.
-- For k ≥ 12 the term k(s+k) already suffices.
private theorem gap_aux {s k x y : Nat}
    (hk : k > 0) (hk6 : k % 6 = 0)
    (hx : x % 2 = s % 2) (hy : y % 2 = (s+k) % 2)
    (h : s^3 + 3*s*x^2 = (s+k)^3 + 3*(s+k)*y^2) :
    19*s + 78 ≤ 3*x^2 := by
  obtain ⟨r, hrpos, hxr, he⟩ := collision_parameters hk h
  have hx2 := sq_mod_two x
  have hy2 := sq_mod_two y
  have heven : k*(s+k) % 2 = 0 := by
    rw [Nat.mul_mod, show k % 2 = 0 by omega, Nat.zero_mul]
  have hr : y^2 + k*(s+k) + 2 ≤ x^2 := by omega
  by_cases hk' : k = 6
  · subst k
    have hl' := Nat.mul_le_mul_left (3*s) (show 2 ≤ r by omega)
    rw [he] at hl'
    omega
  · have := Nat.mul_le_mul_right (s+k) (show 12 ≤ k by omega)
    omega

theorem cube_collision_gap {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d)
    (hs : a + b < c + d) (he : a^3 + b^3 = c^3 + d^3) :
    19*(a+b) + 78 ≤ 3*(b-a)^2 := by
  have hid := cube_pair_identity hab
  rw [he, cube_pair_identity hcd] at hid
  have hmod := congrArg (· % 6) he
  change (a^3 + b^3) % 6 = (c^3 + d^3) % 6 at hmod
  rw [Nat.add_mod, Nat.add_mod (c^3), cube_mod_six, cube_mod_six,
      cube_mod_six, cube_mod_six, ← Nat.add_mod, ← Nat.add_mod] at hmod
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hs)
  rw [hk] at hid
  exact gap_aux (by omega) (by omega) (by omega) (by omega) hid.symm

theorem cube_pair_unique_of_sum_eq {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d)
    (hs : a + b = c + d) (he : a^3 + b^3 = c^3 + d^3) :
    a = c ∧ b = d := by
  by_cases hz : c + d = 0
  · omega
  have hid := cube_pair_identity hab
  rw [he, cube_pair_identity hcd, hs] at hid
  have hsquare := Nat.eq_of_mul_eq_mul_left (show 0 < 3*(c+d) by omega)
    (Nat.add_left_cancel hid)
  have := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsquare
  omega

theorem cubeSidon_of_gap {A : List Nat}
    (hgap : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → 3*(b-a)^2 < 19*(a+b) + 78) :
    IsCubeSidon A := by
  intro a ha b hb c hc d hd hab hcd he
  rcases Nat.lt_trichotomy (a+b) (c+d) with h | h | h
  · exact False.elim (Nat.not_lt_of_ge (cube_collision_gap hab hcd h he) (hgap a ha b hb hab))
  · exact cube_pair_unique_of_sum_eq hab hcd h he
  · exact False.elim (Nat.not_lt_of_ge (cube_collision_gap hcd hab h he.symm) (hgap c hc d hd hcd))

private theorem gap_mono {x w : Nat} (hx : x ≤ w) :
    3*x^2 ≤ 19*x ∨ 3*x^2 + 19*w ≤ 3*w^2 + 19*x := by
  by_cases h : 3*x ≤ 19
  · left
    rw [Nat.pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right x h
  · right
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hx
    have := Nat.mul_le_mul_right z (show 19 ≤ 3*(x+x+z) by omega)
    grind

/-- A sufficient condition for all bases from L through L+w to work together. -/
theorem cubeSidon_interval (L w : Nat) (hw : 3*w^2 < 38*L + 19*w + 78) :
    IsCubeSidon (List.range' L (w+1)) := by
  apply cubeSidon_of_gap
  intro a ha b hb hab
  simp only [List.mem_range', Nat.one_mul] at ha hb
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  rcases gap_mono (show L + j - (L + i) ≤ w by omega) with h | h <;> omega

/-- The strict criterion for L = N-w is equivalent to (6w+19)² ≤ 456N+1296. -/
def intervalWidth (N : Nat) := (Nat.sqrt (456*N + 1296) - 19) / 6

theorem cubeSidon_lower_bound (N : Nat) (hN : 1 ≤ N) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      A.length = min N (intervalWidth N + 1) := by
  let w := min (N-1) (intervalWidth N)
  have hw : w ≤ N - 1 := Nat.min_le_left _ _
  have hroot : 6*w + 19 ≤ Nat.sqrt (456*N + 1296) := by
    have hlo := Nat.lt_succ_sqrt (456*N + 1296)
    have ht : 19 ≤ Nat.sqrt (456*N + 1296) := by
      apply Nat.le_of_not_gt
      intro ht
      have := Nat.mul_self_le_mul_self (show (Nat.sqrt (456*N + 1296)).succ ≤ 19 by omega)
      omega
    unfold w intervalWidth
    omega
  have hsquare := Nat.le_trans (Nat.mul_self_le_mul_self hroot) (Nat.sqrt_le _)
  have hi : 3*w^2 < 38*(N-w) + 19*w + 78 := by
    have hid : (6*w+19)*(6*w+19) = 36*w^2+228*w+361 := by grind
    omega
  refine ⟨List.range' (N-w) (w+1), List.nodup_range', ?_, cubeSidon_interval _ _ hi, ?_⟩
  · intro a ha
    simp only [List.mem_range', Nat.one_mul] at ha
    omega
  · rw [List.length_range']
    unfold w
    omega

theorem not_cubeSidon_42_to_69 : ¬ IsCubeSidon (List.range' 42 28) := by
  intro h
  have := h 42 (by decide) 69 (by decide) 56 (by decide) 61 (by decide)
    (by decide) (by decide) (by decide)
  omega

-- With x = 2u+1, y = 2v+1 the step is multiplication by 170 + 39√19.
private theorem pell_family (B : Nat) :
    ∃ u v : Nat, B ≤ v ∧ v + 3 ≤ u ∧ u ≤ 6*v + 2 ∧
      (2*u + 1)^2 = 19*(2*v + 1)^2 + 254 := by
  induction B with
  | zero => exact ⟨13, 2, by decide, by decide, by decide, by decide⟩
  | succ B ih =>
    obtain ⟨u, v, hv, hl, hu, he⟩ := ih
    refine ⟨170*u + 741*v + 455, 39*u + 170*v + 104, by omega, by omega, by omega, ?_⟩
    grind

/-- At equality in the interval criterion, arbitrarily large counterexamples
exist. The parameters are k = 6, r = 2, s = 3(y²+12), x² = 19y²+254. -/
theorem cubeSidon_interval_sharp (B : Nat) :
    ∃ L w : Nat, B ≤ L ∧ 3*w^2 = 38*L + 19*w + 78 ∧
      ¬ IsCubeSidon (List.range' L (w+1)) := by
  obtain ⟨u, v, hv, hl, hu, he⟩ := pell_family B
  let m := 6*v^2 + 6*v + 19
  let a := m - u
  let b := m + u + 1
  let c := m + 3 - v
  let d := m + v + 4
  have hm : 2*m+1 = 3*((2*v+1)^2+12) := by unfold m; grind
  have hv2 : v ≤ v^2 := by
    rw [Nat.pow_two]
    cases v with
    | zero => decide
    | succ v => exact Nat.le_mul_of_pos_right _ (by omega)
  have hlo : B ≤ a := by unfold a m; omega
  have hmu : u ≤ m := by unfold m; omega
  have hmv : v ≤ m := by unfold m; omega
  have hab : a + b = 2*m + 1 := by unfold a b; omega
  have hcd : c + d = 2*m + 7 := by unfold c d; omega
  have hx : b - a = 2*u + 1 := by unfold a b; omega
  have hy : d - c = 2*v + 1 := by unfold c d; omega
  have hac : a < c := by unfold a c; omega
  have hmid : c ≤ d := by unfold c d; omega
  have hdb : d ≤ b := by unfold d b; omega
  have heq : a^3 + b^3 = c^3 + d^3 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide)
    rw [cube_pair_identity (show a ≤ b by omega), cube_pair_identity hmid,
        hab, hcd, hx, hy, he]
    grind
  refine ⟨a, 2*u+1, hlo, by omega, ?_⟩
  intro h
  have hmem : ∀ i, a ≤ i → i ≤ b → i ∈ List.range' a (2*u+1+1) := by
    intro i hi hj
    rw [List.mem_range']
    exact ⟨i-a, by omega, by rw [Nat.one_mul]; omega⟩
  have := h a (hmem _ (by omega) (by omega)) b (hmem _ (by omega) (by omega))
    c (hmem _ (by omega) (by omega)) d (hmem _ (by omega) (by omega)) (by omega) hmid heq
  omega

/-! ## Arithmetic progressions -/

theorem IsCubeSidon.subset {A B : List Nat} (h : IsCubeSidon A) (hs : B ⊆ A) :
    IsCubeSidon B := by
  intro a ha b hb c hc d hd
  exact h a (hs ha) b (hs hb) c (hs hc) d (hs hd)

theorem IsCubeSidon.no_crossing {A : List Nat} (h : IsCubeSidon A)
    {a b c d : Nat} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≤ b) (hac : a < c) (had : a < d) :
    a^3 + b^3 ≠ c^3 + d^3 := by
  intro he
  rcases Nat.le_total c d with hcd | hdc
  · have := h a ha b hb c hc d hd hab hcd he
    omega
  · rw [Nat.add_comm (c^3)] at he
    have := h a ha b hb d hd c hc hab hdc he
    omega

/-- Certificate test using positive differences only. A repeated
summand in a sum is allowed in both directions of this equivalence. -/
theorem cubeSidon_iff_differences (A : List Nat) :
    IsCubeSidon A ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d →
        b^3 - a^3 = d^3 - c^3 → a = c ∧ b = d := by
  constructor
  · intro h a ha b hb c hc d hd hab hcd he
    have := Nat.pow_lt_pow_left hab (by decide : 3 ≠ 0)
    have := Nat.pow_lt_pow_left hcd (by decide : 3 ≠ 0)
    rcases Nat.lt_trichotomy a c with h1 | h1 | h1
    · exact False.elim (h.no_crossing ha hd hb hc (by omega) hab h1 (by omega))
    · exact ⟨h1,(Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by rw [h1] at he; omega)⟩
    · exact False.elim (h.no_crossing hc hb hd ha (by omega) hcd h1 (by omega))
  · intro h a ha b hb c hc d hd hab hcd he
    rcases Nat.lt_trichotomy a c with h1 | h1 | h1
    · have := Nat.pow_lt_pow_left h1 (by decide : 3 ≠ 0)
      have hdb : d < b := Nat.lt_of_not_ge fun le => by have := Nat.pow_le_pow_left le 3; omega
      have := h a ha c hc d hd b hb h1 hdb (by omega)
      omega
    · exact ⟨h1,(Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by rw [h1] at he; omega)⟩
    · have := Nat.pow_lt_pow_left h1 (by decide : 3 ≠ 0)
      have hbd : b < d := Nat.lt_of_not_ge fun le => by have := Nat.pow_le_pow_left le 3; omega
      have := h c hc a ha b hb d hd h1 hbd (by omega)
      omega

/-- Different witnesses can supply different prefixes. If the i-th
list works above the next cutoff, a finite chain certifies every
prefix. No nesting assumption on the lists is needed. -/
inductive PrefixChain (k : Nat) : Nat → Prop
  | start : PrefixChain k 0
  | step {n m : Nat} {A : List Nat}
      (prev : PrefixChain k n) (nd : A.Nodup) (pos : ∀ a ∈ A, 1 ≤ a)
      (sid : IsCubeSidon A)
      (count : ∀ i, n < i → i ≤ m → i ≤ (A.filter fun a => decide (a ≤ i)).length * k) :
      PrefixChain k m

theorem PrefixChain.bound {k m : Nat} (h : PrefixChain k m) (N : Nat)
    (hn : 1 ≤ N) (hm : N ≤ m) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧ A.length*k ≥ N := by
  induction h with
  | start => omega
  | @step n m A _ nd pos sid count ih =>
    by_cases h : N ≤ n
    · exact ih h
    refine ⟨A.filter fun a => decide (a ≤ N),List.Nodup.sublist List.filter_sublist nd,
      ?_,sid.subset (fun {_} ha => (List.mem_filter.mp ha).1),count _ (by omega) hm⟩
    intro a ha
    obtain ⟨h1,h2⟩ := List.mem_filter.mp ha
    exact ⟨pos a h1,of_decide_eq_true h2⟩

-- The first and third bases have midpoint l²-3(z²-m²) and half-gap 6zl.
-- The fourth and second have midpoint p(l²+3(z²-m²)) and half-gap 6pml.
-- Since z = mp³ the two differences of cubes agree. Expanding yields
-- nonnegative expressions for all four indices in the class 1 mod m.
private theorem residue_collision (m : Nat) :
    ∃ i j u v : Nat, i ≤ j ∧ i < u ∧ i < v ∧
      (1+m*i)^3 + (1+m*j)^3 = (1+m*u)^3 + (1+m*v)^3 := by
  let p := m+1
  let z := m*p^3
  let l := 7*z+1
  let i := 4*m*p^6+8*p^3+3*m
  let u := i+12*p^3*l
  let v := 1+p*(i+6*(m^3+3*m^2+3*m)*(z+m+l))
  let j := v+12*p*l
  have huv : i < v := by
    unfold v
    have hp : 1 ≤ p := by unfold p; omega
    have := Nat.le_mul_of_pos_left (i+6*(m^3+3*m^2+3*m)*(z+m+l)) hp
    omega
  have hiu : i < u := by
    have hp : 0 < p := by unfold p; omega
    have hl : 0 < l := by unfold l; omega
    have := Nat.mul_pos (Nat.mul_pos (show 0 < 12 by decide) (Nat.pow_pos (n := 3) hp)) hl
    unfold u
    omega
  refine ⟨i, j, u, v, by unfold j; omega, hiu, huv, ?_⟩
  unfold j v u i l z p
  grind

/-- Multiplication by r puts the collision in any prescribed progression. -/
theorem cubeSidon_progression_obstruction (r m : Nat) (hr : 0 < r) (hm : 0 < m) :
    ∃ bound : Nat, ∀ n ≥ bound, ¬ IsCubeSidon (List.range' r n m) := by
  obtain ⟨i, j, u, v, hij, hiu, hiv, he⟩ := residue_collision m
  refine ⟨r*i+r*j+r*u+r*v+1, ?_⟩
  intro n hn h
  have hmem : ∀ t, r*t < n → r*(1+m*t) ∈ List.range' r n m := by
    intro t ht
    exact List.mem_range'.mpr ⟨r*t, ht, by grind⟩
  apply h.no_crossing (hmem i (by omega)) (hmem j (by omega))
    (hmem u (by omega)) (hmem v (by omega))
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _)
  · exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hiu hm) _) hr
  · exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hiv hm) _) hr
  · rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.mul_add, ← Nat.mul_add, he]

/-! ## Disjoint dilations of the collision at 1729 -/

theorem IsCubeSidon.omit_1729 {A : List Nat} (h : IsCubeSidon A) (i : Nat) (hi : 0 < i) :
    ∃ x, (x = i ∨ x = 9*i ∨ x = 10*i ∨ x = 12*i) ∧ x ∉ A := by
  by_cases h1 : i ∈ A
  · by_cases h9 : 9*i ∈ A
    · by_cases h10 : 10*i ∈ A
      · refine ⟨12*i, by omega, ?_⟩
        intro h12
        have := h i h1 (12*i) h12 (9*i) h9 (10*i) h10 (by omega) (by omega) (by grind)
        omega
      · exact ⟨10*i, by omega, h10⟩
    · exact ⟨9*i, by omega, h9⟩
  · exact ⟨i, by omega, h1⟩

/-- Use both (1,9,10,12) and (51,64,75,82), then repeat on multiples
of 27. The asymptotic upper bound for the retained proportion is
1 − (27/26)(1/20 + (24/60)(1/82 − 1/612)). -/
theorem cubeSidon_upper_bound_packed {A : List Nat} (N : Nat) (h : IsCubeSidon A)
    (hd : A.Nodup) (hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    A.length + Packing.size N ≤ N := by
  have hits : Packing.Hits (fun x => x ∉ A) := by
    constructor
    · intro i hi
      obtain ⟨x,he,hx⟩ := h.omit_1729 i hi
      rcases he with rfl | rfl | rfl | rfl <;> simp [hx]
    · intro i hi
      by_cases ha : 51*i ∈ A
      · by_cases hc : 64*i ∈ A
        · by_cases hd' : 75*i ∈ A
          · exact Or.inr (Or.inr (Or.inr (fun hb' => h.no_crossing ha hb' hc hd'
              (by omega) (by omega) (by omega) (by grind))))
          · exact Or.inr (Or.inr (Or.inl hd'))
        · exact Or.inr (Or.inl hc)
      · exact Or.inl ha
  obtain ⟨l,hl,hlen,hm⟩ := Packing.packed hits N
  have hdis : (A++l).Nodup := by
    refine List.nodup_append.mpr ⟨hd,hl,?_⟩
    rintro a ha _ hx rfl
    exact (hm a hx).2.2 ha
  have hs : A++l ⊆ List.range' 1 N := by
    intro x hx
    rw [List.mem_range'_1]
    rcases List.mem_append.mp hx with hx | hx
    · have := hb x hx; omega
    · have := hm x hx; omega
  have := hdis.length_le_of_subset hs
  rw [List.length_append,List.length_range'] at this
  omega

/-- The two shapes and the geometric repetition give an explicit
asymptotic upper density of at most 342031 / 362440. -/
theorem cubeSidon_upper_bound_explicit {A : List Nat} (N : Nat) (h : IsCubeSidon A)
    (hd : A.Nodup) (hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    362440*A.length ≤ 342031*N + 19000000*(N.log2+1) := by
  have h1 := cubeSidon_upper_bound_packed N h hd hb
  have h2 := Packing.size_lower N
  omega

theorem cubeSidon_upper_bound {A : List Nat} (N : Nat) (h : IsCubeSidon A)
    (hd : A.Nodup) (hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    A.length + packingSize N ≤ N := by
  have := cubeSidon_upper_bound_packed N h hd hb
  rw [Packing.size] at this
  split at this
  · subst N; unfold packingSize; omega
  · omega

/-! ## Kernel-checked small cases -/

instance (A : List Nat) : Decidable (IsCubeSidon A) := by
  unfold IsCubeSidon
  infer_instance

def cubePairs (A : List Nat) : List (Nat × Nat) :=
  A.flatMap fun a => ((A.filter fun b => a ≤ b).map fun b => (a,b))

def pairSum (p : Nat × Nat) := p.1^3 + p.2^3

private theorem eq_of_nodup_map {α : Type} {f : α → Nat} {ps : List α}
    (h : (ps.map f).Nodup) {p q : α} (hp : p ∈ ps) (hq : q ∈ ps)
    (he : f p = f q) : p = q := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_, hq', he.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_, hp', he⟩))
    · exact ih h.2 hp' hq'

/-- This sufficient test includes the diagonal. It rejects duplicate bases
even though the predicate itself is insensitive to their multiplicities. -/
theorem cubeSidon_of_nodup_sums {A : List Nat}
    (h : ((cubePairs A).map pairSum).Nodup) : IsCubeSidon A := by
  intro a ha b hb c hc d hd hab hcd he
  have hp : (a,b) ∈ cubePairs A := by simp [cubePairs, ha, hb, hab]
  have hq : (c,d) ∈ cubePairs A := by simp [cubePairs, hc, hd, hcd]
  exact Prod.mk.inj (eq_of_nodup_map h hp hq he)

theorem cubeSidon_1_to_11 : IsCubeSidon (List.range' 1 11) := by
  apply cubeSidon_of_nodup_sums
  decide +kernel

theorem cubeSidon_1_to_23_erase_9 : IsCubeSidon ((List.range' 1 23).erase 9) := by
  apply cubeSidon_of_nodup_sums
  decide +kernel

theorem cube_pair_unique_below_1729 {a b c d : Nat} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) (he : a^3+b^3 = c^3+d^3) (hl : a^3+b^3 < 1729) :
    a = c ∧ b = d := by
  have bound (x y : Nat) (hx : 1 ≤ x) (h : x^3+y^3 < 1729) : y ≤ 11 := by
    apply Nat.le_of_not_gt
    intro hy
    have := Nat.pow_le_pow_left hx 3
    have := Nat.pow_le_pow_left (show 12 ≤ y by omega) 3
    omega
  have hb := bound a b ha hl
  have hd := bound c d hc (by omega)
  apply cubeSidon_1_to_11 a _ b _ c _ d _ hab hcd he <;> rw [List.mem_range'_1] <;> omega

theorem cubeSidon_optimum_12_to_23 (N : Nat) (hlo : 12 ≤ N) (hhi : N ≤ 23) :
    (∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      A.length = N-1) ∧
    ∀ A : List Nat, A.Nodup → (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → IsCubeSidon A →
      A.length ≤ N-1 := by
  constructor
  · have hm : 9 ∈ List.range' 1 N := by rw [List.mem_range'_1]; omega
    refine ⟨(List.range' 1 N).erase 9, List.Nodup.erase _ List.nodup_range', ?_, ?_, ?_⟩
    · intro a ha
      have := List.mem_range'_1.mp (List.mem_of_mem_erase ha)
      omega
    · apply cubeSidon_1_to_23_erase_9.subset
      intro a ha
      have hne : a ≠ 9 := by
        intro he
        subst a
        exact List.Nodup.not_mem_erase List.nodup_range' ha
      rw [List.mem_erase_of_ne hne, List.mem_range'_1]
      have := List.mem_range'_1.mp (List.mem_of_mem_erase ha)
      omega
    · rw [List.length_erase_of_mem hm, List.length_range']
  · intro A hd hb h
    have := cubeSidon_upper_bound N h hd hb
    unfold packingSize at this
    omega

/-! ## A uniform lower bound by deleting endpoints -/

/-- Every collision with the first pair sum smaller contributes a point to the count. -/
private theorem mem_cover {n a b c d : Nat} {bad : List Nat}
    (hbad : ∀ {k r : Nat} (p : Counting.Point n k r), (p.s-p.x)/2 ∈ bad)
    (ha : 64*n^5 ≤ a) (hb : b ≤ 64*n^5+8*n^3)
    (hc : 64*n^5 ≤ c) (hd : d ≤ 64*n^5+8*n^3)
    (hab : a ≤ b) (hcd : c ≤ d) (hs : a+b < c+d)
    (he : a^3+b^3 = c^3+d^3) : a ∈ bad := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hs)
  have hid := cube_pair_identity hab
  rw [he, cube_pair_identity hcd, hk] at hid
  obtain ⟨r, hr, he1, he2⟩ := collision_parameters (show 0 < k by omega) hid.symm
  let p : Counting.Point n k r := {
    s := a+b
    x := b-a
    y := d-c
    lo := by omega
    hi := by omega
    hx := by omega
    hy := by omega
    hk := by omega
    hr := hr
    eqx := he1
    eqy := he2
  }
  have := hbad p
  change (a+b-(b-a))/2 ∈ bad at this
  rwa [show (a+b-(b-a))/2 = a by omega] at this

private theorem filter_partition (l bad : List Nat) :
    (l.filter fun x => x ∈ bad).length + (l.filter fun x => x ∉ bad).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a ∈ bad <;> simp [h] at ih ⊢ <;> omega

/-- Deleting at most 6 n³ endpoints in [64 n⁵,64 n⁵ + 8 n³] suffices. -/
theorem cubeSidon_window (n : Nat) (hn : 0 < n) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 64*n^5 ≤ a ∧ a ≤ 64*n^5 + 8*n^3) ∧
      IsCubeSidon A ∧ 2*n^3 + 1 ≤ A.length := by
  obtain ⟨bad, hlen, hbad⟩ := Counting.cover hn
  let l := List.range' (64*n^5) (8*n^3+1)
  let A := l.filter fun x => x ∉ bad
  have hd : l.Nodup := List.nodup_range'
  have hb (a : Nat) (ha : a ∈ A) : 64*n^5 ≤ a ∧ a ≤ 64*n^5 + 8*n^3 := by
    have := List.mem_range'_1.mp (List.mem_filter.mp ha).1
    omega
  have hg (a : Nat) (ha : a ∈ A) : a ∉ bad := of_decide_eq_true (List.mem_filter.mp ha).2
  refine ⟨A, hd.sublist List.filter_sublist, hb, ?_, ?_⟩
  · intro a ha b hb' c hc d hd' hab hcd he
    rcases Nat.lt_trichotomy (a+b) (c+d) with h | h | h
    · exact False.elim (hg a ha (mem_cover hbad (hb a ha).1 (hb b hb').2 (hb c hc).1
        (hb d hd').2 hab hcd h he))
    · exact cube_pair_unique_of_sum_eq hab hcd h he
    · exact False.elim (hg c hc (mem_cover hbad (hb c hc).1 (hb d hd').2 (hb a ha).1
        (hb b hb').2 hcd hab h he.symm))
  · have hs : (l.filter fun x => x ∈ bad) ⊆ bad := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have hcut := (hd.sublist List.filter_sublist).length_le_of_subset hs
    have hpart := filter_partition l bad
    have hl : l.length = 8*n^3+1 := List.length_range'
    unfold A
    omega

private theorem fifth_bracket (N : Nat) :
    ∃ n : Nat, 72*n^5 ≤ N ∧ N < 72*(n+1)^5 := by
  induction N with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ N ih =>
    obtain ⟨n, hl, hh⟩ := ih
    by_cases h : N+1 < 72*(n+1)^5
    · exact ⟨n, by omega, h⟩
    · have := Nat.pow_lt_pow_left (show n+1 < n+1+1 by omega) (by decide : 5 ≠ 0)
      exact ⟨n+1, by omega, by omega⟩

/-- Uniform cardinality bound of order N^(3/5). -/
theorem cubeSidon_three_fifths (N : Nat) (hN : 1 ≤ N) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      N^3 ≤ 382205952 * A.length^5 := by
  obtain ⟨n, hl, hh⟩ := fifth_bracket N
  by_cases hn : n = 0
  · subst n
    refine ⟨[1], by decide, by simp [hN], cubeSidon_1_to_11.subset ?_, ?_⟩
    · intro a ha
      simp at ha
      subst a
      decide
    · have := Nat.pow_le_pow_left (show N ≤ 72 by omega) 3
      simp
      omega
  have hn' : 0 < n := by omega
  obtain ⟨A, hd, hb, h, hlen⟩ := cubeSidon_window n hn'
  refine ⟨A, hd, ?_, h, ?_⟩
  · intro a ha
    have := hb a ha
    have := Nat.pow_le_pow_right hn' (show 3 ≤ 5 by decide)
    have := Nat.pow_pos (n := 5) hn'
    omega
  · have h1 := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 5
    have h2 := Nat.pow_le_pow_left (show N ≤ 72*(2*n)^5 by omega) 3
    have h3 := Nat.pow_le_pow_left (show 2*n^3 ≤ A.length by omega) 5
    grind

/-! ## Uniform lower bounds from divisor and conic counts -/

theorem sum_dvd_cube_sum (a b : Nat) : a+b ∣ a^3+b^3 := by
  apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (a+b) (a*b))).mpr
  exact ⟨a^2+b^2, by grind⟩

open Collisions

def QuadInside (V : List Nat) (q : Quad) : Prop :=
  q.a ∈ V ∧ q.b ∈ V ∧ q.c ∈ V ∧ q.d ∈ V

private theorem IsCubeSidon.hits {A V : List Nat} (h : IsCubeSidon A) (E : List Quad)
    (he : ∀ q ∈ E, Good q.b q ∧ QuadInside V q) :
    ∀ q ∈ E, Moment.Hits (V.filter (fun v => v ∉ A)) q := by
  intro q hq
  obtain ⟨⟨_,hac,hcd,hdb,_,eq⟩,a,b,c,d⟩ := he q hq
  simp only [Moment.Hits,List.mem_filter,decide_eq_true_eq,a,b,c,d,true_and]
  by_cases ha : q.a ∈ A
  · by_cases hb : q.b ∈ A
    · by_cases hc : q.c ∈ A
      · exact Or.inr (Or.inr (Or.inr (fun hd =>
          h.no_crossing ha hb hc hd (by omega) hac (by omega) eq)))
      · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inl hb)
  · exact Or.inl ha

/-- Omission inequality using the four same-position second moments.
Repeated copies of a collision encode positive integer weights. -/
theorem IsCubeSidon.moment {A V : List Nat} (h : IsCubeSidon A) (E : List Quad)
    (he : ∀ q ∈ E, Good q.b q ∧ QuadInside V q) :
    E.length^2 ≤ 4*(V.filter (fun v => v ∉ A)).length * Moment.total V E := by
  exact Moment.cover V E _ (h.hits E he)

/-- If the sum of the four same-position second moments exceeds
its minimum by a relative C/(4B) at most, the positive shortfall
from omitting a quarter of V is controlled by its square root. -/
theorem IsCubeSidon.of_flat_moments {A V : List Nat} (h : IsCubeSidon A)
    (hv : V.Nodup) (E : List Quad) (pos : 0 < E.length)
    (he : ∀ q ∈ E, Good q.b q ∧ QuadInside V q)
    {B C : Nat} (flat : B*V.length*Moment.total V E ≤ (4*B+C)*E.length^2) :
    B*(V.length-4*(V.filter (fun v => v ∉ A)).length)^2 ≤ C*V.length^2 :=
  Moment.deviation V E _ hv (fun q hq => (he q hq).2) (h.hits E he) pos flat

/-- Test the four vertices with any scores w/K in [0,1]. For nearly
flat endpoint moments, the fourfold test average is bounded by four
times the mean score missed by A, up to 2√(C/B). -/
theorem IsCubeSidon.soft_cover {A V : List Nat} (h : IsCubeSidon A)
    (hv : V.Nodup) (E : List Quad) (he : ∀ q ∈ E, Good q.b q ∧ QuadInside V q)
    {B C K : Nat} (flat : B*V.length*Moment.total V E ≤ (4*B+C)*E.length^2)
    (w : Nat → Nat) (hw : ∀ v, w v ≤ K) :
    B*(V.length*Moment.test E w -
      4*K^3*E.length*(V.map (Moment.missed A w)).sum)^2 ≤
      4*C*K^8*V.length^2*E.length^2 := by
  let g := Moment.missed A w
  have hg (v : Nat) : g v ≤ K := by
    unfold g Moment.missed
    split
    · exact Nat.zero_le _
    · exact hw v
  have H := Moment.incidence_bound V E g hg hv (fun q hq => (he q hq).2) flat
  have h1 := Nat.mul_le_mul_left V.length (Moment.test_le A V E w hw (h.hits E he))
  have h2 : V.length*Moment.test E w - 4*K^3*E.length*(V.map g).sum ≤
      K^3*(V.length*Moment.incidence E g-4*E.length*(V.map g).sum) := by
    rw [Nat.mul_sub,show 4*K^3*E.length*(V.map g).sum =
        K^3*(4*E.length*(V.map g).sum) by grind]
    exact Nat.sub_le_sub_right (by unfold g; grind) _
  refine Nat.le_trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h2 2)) ?_
  have := Nat.mul_le_mul_left (K^6) H
  grind

/-- Three disjoint pairs have the same cube difference 3367 t³.
At most one of the pairs can be wholly retained. -/
theorem IsCubeSidon.omit_3367 {A : List Nat} (h : IsCubeSidon A) {t : Nat}
    (ht : 0 < t) : 2 ≤ ((triple3367 t).filter fun v => v ∉ A).length := by
  have one : ¬ (2*t ∈ A ∧ 15*t ∈ A ∧ 9*t ∈ A ∧ 16*t ∈ A) := by
    rintro ⟨a,b,c,d⟩
    exact h.no_crossing a d b c (by omega) (by omega) (by omega) (by grind)
  have two : ¬ (2*t ∈ A ∧ 15*t ∈ A ∧ 33*t ∈ A ∧ 34*t ∈ A) := by
    rintro ⟨a,b,c,d⟩
    exact h.no_crossing a d b c (by omega) (by omega) (by omega) (by grind)
  have three : ¬ (9*t ∈ A ∧ 16*t ∈ A ∧ 33*t ∈ A ∧ 34*t ∈ A) := by
    rintro ⟨a,b,c,d⟩
    exact h.no_crossing a d b c (by omega) (by omega) (by omega) (by grind)
  have step (x : Nat) (l : List Nat) :
      ((x::l).filter fun v => v ∉ A).length =
      (if x ∈ A then 0 else 1) + (l.filter fun v => v ∉ A).length := by
    by_cases hx : x ∈ A <;> simp [hx,Nat.add_comm]
  simp only [triple3367,step,List.filter_nil,List.length_nil]
  clear h ht
  grind

/-- Pack triples and use endpoint moments on a disjoint remainder. -/
theorem cubeSidon_triples_moment {A V T : List Nat} {N : Nat} (h : IsCubeSidon A)
    (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (ht : ∀ t ∈ T, 0 < t) (hn : (T.flatMap triple3367 ++ V).Nodup)
    (hv : ∀ v ∈ T.flatMap triple3367 ++ V, 1 ≤ v ∧ v ≤ N)
    (partition : 6*T.length + V.length = N)
    (E : List Quad) (pos : 0 < E.length) (he : ∀ q ∈ E, Good q.b q ∧ QuadInside V q)
    {B C : Nat} (flat : B*V.length*Moment.total V E ≤ (4*B+C)*E.length^2) :
    B*(4*A.length+2*T.length-3*N)^2 ≤ C*V.length^2 := by
  let p := fun x => decide (x ∉ A)
  have low : 2*T.length ≤ ((T.flatMap triple3367).filter p).length := by
    clear hn hv partition
    induction T with
    | nil => simp
    | cons t T ih =>
      rw [List.length_cons,Nat.mul_succ,List.flatMap_cons,List.filter_append,List.length_append]
      have h₁ : 2 ≤ ((triple3367 t).filter p).length := h.omit_3367 (ht t (.head _))
      have h₂ := ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
      omega
  let U := T.flatMap triple3367 ++ V
  have dis : (A ++ U.filter p).Nodup := by
    refine List.nodup_append.mpr ⟨hd,List.Nodup.sublist List.filter_sublist hn,?_⟩
    rintro x hx _ hy rfl
    exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
  have sub : A ++ U.filter p ⊆ List.range' 1 N := by
    intro x hx
    apply List.mem_range'_1.mpr
    rcases List.mem_append.mp hx with e|e
    · have := ha x e; omega
    · have := hv x (List.mem_filter.mp e).1; omega
  have l := dis.length_le_of_subset sub
  simp only [U,List.length_append,List.filter_append,List.length_range'] at l
  have b : 4*A.length+2*T.length-3*N ≤ V.length-4*(V.filter p).length := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left b 2))
    (h.of_flat_moments (List.nodup_append.mp hn).2.1 E pos he flat)

open Families in
private theorem IsCubeSidon.incompatible {A : List Nat} (h : IsCubeSidon A)
    {p q : Pair} (hp : p.1 < p.2) (hq : q.1 < q.2) (hn : p.1 ≠ q.1)
    (e : Compatible p q) (ap : p.1 ∈ A ∧ p.2 ∈ A) (aq : q.1 ∈ A ∧ q.2 ∈ A) : False := by
  rcases e with e|e
  · exact hn (h _ ap.1 _ ap.2 _ aq.1 _ aq.2 (by omega) (by omega) e).1
  · rcases Nat.lt_or_gt_of_ne hn with lt|gt
    · exact h.no_crossing ap.1 aq.2 ap.2 aq.1 (by omega) hp lt (by omega)
    · exact h.no_crossing aq.1 ap.2 aq.2 ap.1 (by omega) hq gt (by omega)

section FamilyBounds
open Families

/-- At least k-1 omissions from k disjoint pairs, including common
differences or common sums. -/
theorem IsCubeSidon.omit_family {A : List Nat} (h : IsCubeSidon A) {l : Family}
    (hd : (bases l).Nodup) (hv : Valid l) :
    l.length - 1 ≤ ((bases l).filter fun v => v ∉ A).length := by
  let miss := fun v => decide (v ∉ A)
  let full := fun p : Pair => p.1 ∈ A ∧ p.2 ∈ A
  have one (p : Pair) (hp : ¬full p) : 1 ≤ ((ends p).filter miss).length := by
    by_cases h₁ : p.1 ∈ A
    · have h₂ : p.2 ∉ A := fun h₂ => hp ⟨h₁,h₂⟩
      simp [ends,miss,h₁,h₂]
    · by_cases h₂ : p.2 ∈ A <;> simp [ends,miss,h₁,h₂]
  have all (s : Family) (hs : ∀ p ∈ s, ¬full p) :
      s.length ≤ ((bases s).filter miss).length := by
    induction s with
    | nil => simp
    | cons p s ih =>
      have := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      have := one p (hs p (.head _))
      change (p::s).length ≤ ((ends p ++ bases s).filter miss).length
      rw [List.filter_append,List.length_append,List.length_cons]
      omega
  obtain ⟨minSize,lt,eq⟩ := hv
  clear minSize
  change _ ≤ ((bases l).filter miss).length
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨_,hd,dis⟩ := List.nodup_append.mp
      (show (ends p ++ bases l).Nodup from hd)
    change (p::l).length - 1 ≤ ((ends p ++ bases l).filter miss).length
    rw [List.filter_append,List.length_append,List.length_cons]
    by_cases hp : full p
    · have hal : ∀ q ∈ l, ¬full q := by
        intro q hq hfull
        have hq' := List.mem_cons_of_mem p hq
        have hn := dis p.1 (by simp [ends]) q.1
          (List.mem_flatMap.mpr ⟨q,hq,by simp [ends]⟩)
        exact h.incompatible (lt _ (.head _)) (lt _ hq') hn (eq p (.head _) q hq') hp hfull
      have := all l hal
      omega
    · have := ih hd (fun q hq => lt q (List.mem_cons_of_mem _ hq))
        (fun q hq r hr => eq q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))
      have := one p hp
      omega

/-- Four equal differences of odd cubes. Every positive dilation forces
at least three omissions among the eight distinct bases. -/
theorem IsCubeSidon.omit_paired_four {A : List Nat} (h : IsCubeSidon A) {t : Nat}
    (ht : 0 < t) :
    3 ≤ ((bases (scale t Paired.four)).filter fun v => v ∉ A).length := by
  have hd : (bases (scale t Paired.four)).Nodup := by
    simp [Paired.four,bases,ends,scale]
    omega
  have b := h.omit_family hd (scale_valid ht Paired.four_valid.1)
  simpa [scale,Paired.four] using b

theorem IsCubeSidon.omit_families {A : List Nat} (h : IsCubeSidon A) {L : List Family}
    (hd : (support L).Nodup) (hv : ∀ l ∈ L, Valid l) :
    cost L ≤ ((support L).filter fun v => v ∉ A).length := by
  induction L with
  | nil => simp [cost]
  | cons l L ih =>
    change (bases l ++ support L).Nodup at hd
    obtain ⟨hl,hd,_⟩ := List.nodup_append.mp hd
    change l.length-1 + cost L ≤ ((bases l ++ support L).filter fun v => v ∉ A).length
    rw [List.filter_append,List.length_append]
    exact Nat.add_le_add (h.omit_family hl (hv l (.head _)))
      (ih hd (fun t ht => hv t (List.mem_cons_of_mem _ ht)))

/-! ### Overlapping families and the six-marginal averaging step (Round 20) -/

theorem filter_length_support (L : List Family) (p : Nat → Bool) :
    ((support L).filter p).length = (L.map fun l => ((bases l).filter p).length).sum := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    change ((bases l ++ support L).filter p).length = _
    rw [List.filter_append, List.length_append, ih]
    simp

/-- Overlapping version of `omit_families`: no disjointness of the families is
required; omitted bases are counted with multiplicity. -/
theorem IsCubeSidon.omit_overlap {A : List Nat} (h : IsCubeSidon A) {L : List Family}
    (hv : ∀ l ∈ L, Valid l ∧ (bases l).Nodup) :
    cost L ≤ ((support L).filter fun v => v ∉ A).length := by
  rw [filter_length_support]
  induction L with
  | nil => simp [cost]
  | cons l L ih =>
    have h1 := h.omit_family (hv l (.head _)).2 (hv l (.head _)).1
    have h2 := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
    simp only [cost, List.map_cons, List.sum_cons] at h2 ⊢
    omega

private theorem ov_ite_zero (X : List Nat) (s : Nat) (hs : s ∉ X) (p : Nat → Bool) :
    (X.map fun v => if p v = true then (if s = v then 1 else 0) else 0).sum = 0 := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    have hx : s ≠ x := fun e => hs (e ▸ .head _)
    have := ih (fun m => hs (List.mem_cons_of_mem _ m))
    simp only [List.map_cons, List.sum_cons]
    simp [hx] at this ⊢
    simpa using this

private theorem ov_ite_one (X : List Nat) (hX : X.Nodup) (s : Nat) (hs : s ∈ X) (p : Nat → Bool) :
    (X.map fun v => if p v = true then (if s = v then 1 else 0) else 0).sum =
      if p s = true then 1 else 0 := by
  induction X with
  | nil => simp at hs
  | cons x X ih =>
    obtain ⟨hxX, hX'⟩ := List.nodup_cons.mp hX
    simp only [List.map_cons, List.sum_cons]
    by_cases e : s = x
    · subst e
      rw [ov_ite_zero X s hxX p]
      simp
    · have hs' : s ∈ X := by
        rcases List.mem_cons.mp hs with h | h
        · exact absurd h e
        · exact h
      rw [ih hX' hs']
      simp [e]

private theorem ov_sum_zero (X : List Nat) : (X.map fun _ => (0:Nat)).sum = 0 := by
  induction X with
  | nil => rfl
  | cons x X ih => simp only [List.map_cons, List.sum_cons, ih]

private theorem ov_sum_map_add (X : List Nat) (f g : Nat → Nat) :
    (X.map fun v => f v + g v).sum = (X.map f).sum + (X.map g).sum := by
  induction X with
  | nil => rfl
  | cons x X ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Counting with multiplicity over a duplicate-free window containing the list. -/
theorem filter_length_eq_count_sum (S X : List Nat) (hX : X.Nodup) (hS : ∀ v ∈ S, v ∈ X)
    (p : Nat → Bool) :
    (S.filter p).length = (X.map fun v => if p v then S.count v else 0).sum := by
  induction S with
  | nil =>
    have : (fun v => if p v = true then ([] : List Nat).count v else 0) = fun _ => 0 := by
      funext v; simp
    rw [this, ov_sum_zero]; rfl
  | cons s S ih =>
    have ih' := ih (fun v hv => hS v (List.mem_cons_of_mem _ hv))
    have one := ov_ite_one X hX s (hS s (.head _)) p
    have pt : (fun v => if p v = true then (s :: S).count v else 0) =
        fun v => (if p v = true then S.count v else 0) +
          (if p v = true then (if s = v then 1 else 0) else 0) := by
      funext v
      rw [List.count_cons]
      by_cases hp : p v = true <;> by_cases e : s = v <;> simp [hp, e]
    rw [pt, ov_sum_map_add, one, ← ih']
    by_cases hp : p s = true <;> simp [hp]

private theorem ov_sum_le_sum_add {X : List Nat} {f g k : Nat → Nat}
    (h : ∀ v ∈ X, f v ≤ g v + k v) :
    (X.map f).sum ≤ (X.map g).sum + (X.map k).sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have := h x (.head _)
    have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Robust averaging bound (finite form of the marginal step (20)).
Families may overlap.  `c v` is a target multiplicity for each base `v` of
the window `X`; the second sum is the total excess of the actual
multiplicities over the targets (a total-variation error term). -/
theorem IsCubeSidon.omit_weighted {A : List Nat} (h : IsCubeSidon A) {L : List Family}
    (hv : ∀ l ∈ L, Valid l ∧ (bases l).Nodup) {X : List Nat} (hX : X.Nodup)
    (hs : ∀ v ∈ support L, v ∈ X) (c : Nat → Nat) :
    cost L ≤ (X.map fun v => if v ∈ A then 0 else c v).sum +
      (X.map fun v => (support L).count v - c v).sum := by
  refine Nat.le_trans (h.omit_overlap hv) ?_
  rw [filter_length_eq_count_sum _ X hX hs]
  apply ov_sum_le_sum_add
  intro v _
  by_cases hA : v ∈ A <;> simp [hA] <;> omega

private theorem ov_sum_congr {X : List Nat} {f g : Nat → Nat} (h : ∀ v ∈ X, f v = g v) :
    (X.map f).sum = (X.map g).sum := by
  rw [List.map_congr_left h]

private theorem ov_sum_const_out (A X : List Nat) (c : Nat) :
    (X.map fun v => if v ∈ A then 0 else c).sum + c * (X.filter fun v => v ∈ A).length =
      c * X.length := by
  induction X with
  | nil => simp
  | cons x X ih =>
    by_cases hx : x ∈ A
    · simp only [List.map_cons, List.sum_cons, hx, ite_true, List.filter_cons, decide_true,
        List.length_cons, Nat.mul_succ]
      omega
    · simp only [List.map_cons, List.sum_cons, hx, ite_false, List.filter_cons, decide_false,
        List.length_cons, Nat.mul_succ]
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- Uniform domination: if every base of the window occurs at most `c` times
in the (possibly overlapping) families, then
`cost L + c·|A ∩ X| ≤ c·|X|`. -/
theorem IsCubeSidon.omit_uniform {A : List Nat} (h : IsCubeSidon A) {L : List Family}
    (hv : ∀ l ∈ L, Valid l ∧ (bases l).Nodup) {X : List Nat} (hX : X.Nodup)
    (hs : ∀ v ∈ support L, v ∈ X) {c : Nat} (hc : ∀ v ∈ X, (support L).count v ≤ c) :
    cost L + c * (X.filter fun v => v ∈ A).length ≤ c * X.length := by
  have w := h.omit_weighted hv hX hs (fun _ => c)
  have z : (X.map fun v => (support L).count v - c).sum = (X.map fun _ => 0).sum :=
    ov_sum_congr (fun v hv => by have := hc v hv; omega)
  rw [z, ov_sum_zero] at w
  have := ov_sum_const_out A X c
  omega

/-- Finite two-window inequality allowing a different excess on each
window. The two excesses are computable without knowing A. -/
theorem IsCubeSidon.omit_two_windows_excess {A : List Nat} (h : IsCubeSidon A) {L : List Family}
    (hv : ∀ l ∈ L, Valid l ∧ (bases l).Nodup) {X₀ X₁ : List Nat} (hX : (X₀ ++ X₁).Nodup)
    (hs : ∀ v ∈ support L, v ∈ X₀ ++ X₁) (c₀ c₁ : Nat) :
    cost L + c₀ * (X₀.filter fun v => v ∈ A).length + c₁ * (X₁.filter fun v => v ∈ A).length ≤
      c₀ * X₀.length + c₁ * X₁.length +
        (X₀.map fun v => (support L).count v - c₀).sum +
        (X₁.map fun v => (support L).count v - c₁).sum := by
  obtain ⟨_, _, dis⟩ := List.nodup_append.mp hX
  let c : Nat → Nat := fun v => if v ∈ X₀ then c₀ else c₁
  have w := h.omit_weighted hv hX hs c
  simp only [List.map_append, List.sum_append] at w
  have e0 : (X₀.map fun v => if v ∈ A then 0 else c v).sum =
      (X₀.map fun v => if v ∈ A then 0 else c₀).sum :=
    ov_sum_congr (fun v hv => by simp [c, hv])
  have e1 : (X₁.map fun v => if v ∈ A then 0 else c v).sum =
      (X₁.map fun v => if v ∈ A then 0 else c₁).sum :=
    ov_sum_congr (fun v hv => by
      have : v ∉ X₀ := fun h0 => dis v h0 v hv rfl
      simp [c, this])
  have z0 : (X₀.map fun v => (support L).count v - c v).sum =
      (X₀.map fun v => (support L).count v - c₀).sum :=
    ov_sum_congr (fun v hv => by simp [c, hv])
  have z1 : (X₁.map fun v => (support L).count v - c v).sum =
      (X₁.map fun v => (support L).count v - c₁).sum :=
    ov_sum_congr (fun v hv => by
      have hn : v ∉ X₀ := fun h0 => dis v h0 v hv rfl
      simp [c, hn])
  rw [e0, e1, z0, z1] at w
  have := ov_sum_const_out A X₀ c₀
  have := ov_sum_const_out A X₁ c₁
  omega

/-- Two windows with different multiplicity caps, as in the paired-interval
inequality (20): `cost L + c₀|A∩X₀| + c₁|A∩X₁| ≤ c₀|X₀| + c₁|X₁|`. -/
theorem IsCubeSidon.omit_two_windows {A : List Nat} (h : IsCubeSidon A) {L : List Family}
    (hv : ∀ l ∈ L, Valid l ∧ (bases l).Nodup) {X₀ X₁ : List Nat} (hX : (X₀ ++ X₁).Nodup)
    (hs : ∀ v ∈ support L, v ∈ X₀ ++ X₁) {c₀ c₁ : Nat}
    (hc₀ : ∀ v ∈ X₀, (support L).count v ≤ c₀) (hc₁ : ∀ v ∈ X₁, (support L).count v ≤ c₁) :
    cost L + c₀ * (X₀.filter fun v => v ∈ A).length + c₁ * (X₁.filter fun v => v ∈ A).length ≤
      c₀ * X₀.length + c₁ * X₁.length := by
  have w := h.omit_two_windows_excess hv hX hs c₀ c₁
  have zero (X : List Nat) (k : Nat) (hk : ∀ v ∈ X, (support L).count v ≤ k) :
      (X.map fun v => (support L).count v - k).sum = 0 :=
    (ov_sum_congr (g := fun _ => 0) fun v hv => Nat.sub_eq_zero_of_le (hk v hv)).trans
      (ov_sum_zero _)
  simpa only [zero _ _ hc₀,zero _ _ hc₁,Nat.add_zero] using w

open Collinear in
/-- Upper and lower windows at N = 6594. The caps (2,1) absorb the repeated
2508. With unit caps the excess is exactly one, so at most eight of
the eleven distinct bases can survive. -/
theorem IsCubeSidon.omit_collinear {A : List Nat} (h : IsCubeSidon A) :
    let l := (low.filter fun v => v ∈ A).length
    let u := (high.filter fun v => v ∈ A).length
    2*l + u ≤ 10 ∧ l + u ≤ 8 := by
  obtain ⟨hd,hs,h0,h1,_,hc⟩ := sample_counts
  have t := h.omit_two_windows sample_valid hd hs (c₀ := 2) (c₁ := 1)
    (fun v hv => (h0 v hv).1) (fun v hv => (h1 v hv).1)
  have w := h.omit_two_windows_excess sample_valid hd hs 1 1
  have e0 : (low.map fun v => (support sample).count v - 1).sum = 1 := by decide +kernel
  have e1 : (high.map fun v => (support sample).count v - 1).sum = 0 := by decide +kernel
  rw [e0,e1] at w
  have hl : low.length = 3 := rfl
  have hu : high.length = 8 := rfl
  dsimp only
  omega

/-- Overlap is genuinely allowed: `1729 = 1³+12³ = 9³+10³` and
`4104 = 2³+16³ = 9³+15³` share the base 9, so `omit_families` does not
apply, while `omit_overlap` counts the omission of 9 twice. -/
def taxiOverlap : List Family := [[(1,12),(9,10)],[(2,16),(9,15)]]

theorem taxiOverlap_valid : ∀ l ∈ taxiOverlap, Valid l ∧ (bases l).Nodup := by
  unfold taxiOverlap Valid Compatible
  decide

theorem IsCubeSidon.omit_taxiOverlap {A : List Nat} (h : IsCubeSidon A) :
    2 ≤ ((support taxiOverlap).filter fun v => v ∉ A).length :=
  h.omit_overlap taxiOverlap_valid

private theorem omitted_length {A X : List Nat} {N : Nat}
    (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hn : X.Nodup) (hx : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N) :
    A.length + (X.filter fun v => v ∉ A).length ≤ N := by
  let p := fun x => decide (x ∉ A)
  have dis : (A ++ X.filter p).Nodup := by
    refine List.nodup_append.mpr ⟨hd,List.Nodup.sublist List.filter_sublist hn,?_⟩
    rintro x h _ hy rfl
    exact of_decide_eq_true (List.mem_filter.mp hy).2 h
  have sub : A ++ X.filter p ⊆ List.range' 1 N := by
    intro x h
    apply List.mem_range'_1.mpr
    rcases List.mem_append.mp h with e|e
    · have := ha x e; omega
    · have := hx x (List.mem_filter.mp e).1; omega
  simpa only [List.length_append,List.length_range'] using dis.length_le_of_subset sub

/-- Unconditional upper bound from any disjoint packing of families. -/
theorem cubeSidon_gadgets {A : List Nat} {L : List Family} {N : Nat} (h : IsCubeSidon A)
    (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hf : ∀ l ∈ L, Valid l) (hn : (support L).Nodup)
    (hv : ∀ v ∈ support L, 1 ≤ v ∧ v ≤ N) :
    A.length + cost L ≤ N :=
  Nat.le_trans (Nat.add_le_add_left (h.omit_families hn hf) _) (omitted_length hd ha hn hv)

/-- A family with k pairs saves (k-2)/2 over a three-quarters bound.
Use the finite second moment estimate only on the remaining vertices. -/
theorem cubeSidon_gadgets_moment {A V : List Nat} {L : List Family} {N : Nat} (h : IsCubeSidon A)
    (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hf : ∀ l ∈ L, Valid l) (hn : (support L ++ V).Nodup)
    (hv : ∀ v ∈ support L ++ V, 1 ≤ v ∧ v ≤ N)
    (partition : (support L).length + V.length = N)
    (E : List Quad) (pos : 0 < E.length) (he : ∀ q ∈ E, Good q.b q ∧ QuadInside V q)
    {B C : Nat} (flat : B*V.length*Moment.total V E ≤ (4*B+C)*E.length^2) :
    B*(4*A.length+2*bonus L-3*N)^2 ≤ C*V.length^2 := by
  have bound := omitted_length hd ha hn hv
  rw [List.filter_append,List.length_append] at bound
  obtain ⟨hl,hdv,_⟩ := List.nodup_append.mp hn
  have := h.omit_families hl hf
  have := balance L hf
  have b : 4*A.length+2*bonus L-3*N ≤ V.length-4*(V.filter fun v => v ∉ A).length := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left b 2))
    (h.of_flat_moments hdv E pos he flat)

/-- A finite certificate for the unconditional cofactor bound. The list F r
is a packing for cutoff N/r. Only its cost has to follow the given steps. -/
theorem cubeSidon_cofactor_bound {A R : List Nat} {P N : Nat}
    (h : IsCubeSidon A) (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (F : Nat → List Family) (steps : List (Nat × Nat))
    (hr : R.Nodup) (hc : ∀ r ∈ R, 0 < r ∧ Nat.Coprime r P)
    (hf : ∀ r ∈ R, ∀ l ∈ F r, Valid l)
    (cert : ∀ r ∈ R, (support (F r)).Nodup ∧ ∀ x ∈ support (F r), 0 < x ∧ x ∣ P ∧ x*r ≤ N)
    (hs : ∀ r ∈ R, cost (F r) = score N steps r) :
    A.length + (steps.map fun z => z.2 * (R.filter fun r => z.1*r ≤ N).length).sum ≤ N := by
  have hn := Families.disjoint hr hc (F := F)
    (fun r h => ⟨(cert r h).1,fun x hx => ⟨((cert r h).2 x hx).1,((cert r h).2 x hx).2.1⟩⟩)
  have valid := copies_valid (F := F) (R := R) (fun r h => ⟨(hc r h).1,hf r h⟩)
  have hv : ∀ v ∈ support (copies F R), 1 ≤ v ∧ v ≤ N := by
    intro v hv
    obtain ⟨l,hl,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨r,hr,hl⟩ := List.mem_flatMap.mp hl
    have hm : v ∈ support ((F r).map (scale r)) := List.mem_flatMap.mpr ⟨l,hl,hv⟩
    rw [scale_support] at hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    obtain ⟨xp,_,le⟩ := (cert r hr).2 x hx
    exact ⟨Nat.mul_pos xp (hc r hr).1,le⟩
  have b := cubeSidon_gadgets h hd ha valid hn hv
  rw [cost_copies,List.map_congr_left hs,sum_scores] at b
  exact b

end FamilyBounds

/-! ## Explicit cofactor counts (Round 18) -/
namespace Cofactors
open Families

theorem sum_map_le {α : Type} (L : List α) (f g : α → Nat) (h : ∀ z ∈ L, f z ≤ g z) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h z (.head _)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Cofactor bound with the canonical cofactor list and an explicit count.
`Q` controls which cofactors are used, `P` is a common multiple of all
packing entries, and every integer coprime to `Q` must be coprime to `P`
(e.g. `Q` the product of the primes of `P`). -/
theorem cubeSidon_cofactor_explicit {A : List Nat} {P Q N : Nat}
    (h : IsCubeSidon A) (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hQP : ∀ r, Nat.Coprime r Q → Nat.Coprime r P)
    (F : Nat → List Family) (steps : List (Nat × Nat)) (hpos : ∀ z ∈ steps, 0 < z.1)
    (hf : ∀ r ∈ cofactors Q N, ∀ l ∈ F r, Valid l)
    (cert : ∀ r ∈ cofactors Q N, (support (F r)).Nodup ∧
      ∀ x ∈ support (F r), 0 < x ∧ x ∣ P ∧ x*r ≤ N)
    (hs : ∀ r ∈ cofactors Q N, cost (F r) = score N steps r) :
    A.length + (steps.map fun z => z.2 * count Q (N / z.1)).sum ≤ N := by
  have b := cubeSidon_cofactor_bound (R := cofactors Q N) h hd ha F steps (cofactors_nodup Q N)
    (fun r hr => ⟨(mem_cofactors hr).1, hQP r (mem_cofactors hr).2.2⟩) hf cert hs
  have e : (steps.map fun z => z.2 * ((cofactors Q N).filter fun r => decide (z.1*r ≤ N)).length)
      = (steps.map fun z => z.2 * count Q (N / z.1)) := by
    apply List.map_congr_left
    intro z hz
    rw [cofactors_height Q N z.1 (hpos z hz)]
  rw [e] at b
  exact b

/-- The same bound with the periodic lower estimate substituted. -/
theorem cubeSidon_cofactor_periodic {A : List Nat} {P Q N : Nat}
    (h : IsCubeSidon A) (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hQP : ∀ r, Nat.Coprime r Q → Nat.Coprime r P)
    (F : Nat → List Family) (steps : List (Nat × Nat)) (hpos : ∀ z ∈ steps, 0 < z.1)
    (hf : ∀ r ∈ cofactors Q N, ∀ l ∈ F r, Valid l)
    (cert : ∀ r ∈ cofactors Q N, (support (F r)).Nodup ∧
      ∀ x ∈ support (F r), 0 < x ∧ x ∣ P ∧ x*r ≤ N)
    (hs : ∀ r ∈ cofactors Q N, cost (F r) = score N steps r) :
    A.length + (steps.map fun z => z.2 * (N / z.1 / Q * count Q Q)).sum ≤ N := by
  have b := cubeSidon_cofactor_explicit h hd ha hQP F steps hpos hf cert hs
  have le := sum_map_le steps (fun z => z.2 * (N / z.1 / Q * count Q Q))
    (fun z => z.2 * count Q (N / z.1)) (fun z _ => Nat.mul_le_mul_left _ (count_lower Q _))
  omega

/-! ## A concrete two-stage (non-constant) packing

Row `(1,12),(9,10)` (common sum 1729).  For cofactors with `24 r ≤ N` we
also use its double `(2,24),(18,20)`.  All entries divide `360`, and an
integer coprime to `30` is coprime to `360`. -/

def row : Family := [(1,12),(9,10)]
def row2 : Family := [(2,24),(18,20)]

def stage (N r : Nat) : List Family :=
  if 24*r ≤ N then [row, row2] else if 12*r ≤ N then [row] else []

def stageSteps : List (Nat × Nat) := [(12,1),(24,1)]

theorem count_30 : count 30 30 = 8 := by decide

theorem coprime_30_360 (r : Nat) (h : Nat.Coprime r 30) : Nat.Coprime r 360 := by
  have h2 : Nat.Coprime r 2 := Nat.Coprime.coprime_dvd_right (by decide) h
  have h3 : Nat.Coprime r 3 := Nat.Coprime.coprime_dvd_right (by decide) h
  have h5 : Nat.Coprime r 5 := Nat.Coprime.coprime_dvd_right (by decide) h
  have : (360 : Nat) = 2^3 * 3^2 * 5 := by decide
  rw [this]
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (h2.pow_right 3) (h3.pow_right 2)) h5

theorem row_valid : Valid row ∧ Valid row2 := by
  unfold Valid Compatible row row2
  decide

/-- An explicit instance: `|A| + count(N/12) + count(N/24) ≤ N` with the
cofactors counted among integers coprime to 30; asymptotically this gives
retained density at most `1 - (8/30)(1/12+1/24) = 29/30`.  Its purpose is to
exercise a packing that changes with the cofactor, not to compete with
`cubeSidon_upper_bound_explicit`. -/
theorem cubeSidon_1729_two_stage {A : List Nat} {N : Nat}
    (h : IsCubeSidon A) (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    A.length + count 30 (N / 12) + count 30 (N / 24) ≤ N := by
  have b := cubeSidon_cofactor_explicit (P := 360) (Q := 30) h hd ha coprime_30_360
    (stage N) stageSteps (by decide)
    (by
      intro r _ l hl
      unfold stage at hl
      split at hl
      · simp at hl; rcases hl with rfl | rfl
        · exact row_valid.1
        · exact row_valid.2
      · split at hl
        · simp at hl; subst hl; exact row_valid.1
        · simp at hl)
    (by
      intro r _
      unfold stage
      split
      · refine ⟨by decide, ?_⟩
        intro x hx
        simp [support, bases, ends, row, row2] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by decide, by decide, by omega⟩
      · split
        · refine ⟨by decide, ?_⟩
          intro x hx
          simp [support, bases, ends, row] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, by omega⟩
        · simp [support])
    (by
      intro r _
      unfold stage score stageSteps
      split
      · rename_i h24
        have : 12*r ≤ N := by omega
        simp [cost, row, row2, h24, this]
      · rename_i h24
        split
        · rename_i h12
          simp [cost, row, h24, h12]
        · rename_i h12
          have : ¬ 24*r ≤ N := h24
          simp [cost, h12, h24])
  simp [stageSteps] at b
  omega

/-- The same instance in closed form with the periodic error. -/
theorem cubeSidon_1729_two_stage_closed {A : List Nat} {N : Nat}
    (h : IsCubeSidon A) (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    A.length + 8 * (N / 12 / 30) + 8 * (N / 24 / 30) ≤ N := by
  have b := cubeSidon_1729_two_stage h hd ha
  have l1 := count_lower 30 (N / 12)
  have l2 := count_lower 30 (N / 24)
  rw [count_30] at l1 l2
  omega

/-- Activate each row as soon as its height times the cofactor fits. -/
theorem cubeSidon_nested {A : List Nat} {N Q k : Nat} {L : Rows}
    (h : IsCubeSidon A) (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hc : Certified (Q^k) L) (hn : (support (L.map Prod.snd)).Nodup) :
    A.length + ((steps L).map fun z => z.2 * count Q (N/z.1)).sum ≤ N :=
  cubeSidon_cofactor_explicit (P := Q^k) (Q := Q) h hd ha
    (fun _ hr => hr.pow_right k) (active L N) (steps L) (positive_steps hc)
    (fun r _ => active_valid hc N r) (fun r _ => active_cert hc hn N r)
    (fun r _ => active_cost L N r)

/-- Linear bound with a fixed integer error from inclusion-exclusion. -/
theorem cubeSidon_nested_linear {A : List Nat} {N k : Nat} {L : Rows} {ps : List Nat}
    (h : IsCubeSidon A) (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (hp : goodPrimes ps) (hc : Certified (ps.prod^k) L)
    (hn : (support (L.map Prod.snd)).Nodup) (B : Nat) :
    B*A.length + gain B ps.prod (phi ps) (steps L)*N ≤
      B*(N + 2^ps.length * ((steps L).map Prod.snd).sum) := by
  have b := cubeSidon_nested h hd ha hc hn
  have t := (estimate_primes ps hp).total B N (steps L) (positive_steps hc)
  refine Nat.le_trans (Nat.add_le_add_left t _) ?_
  rw [← Nat.mul_add,← Nat.add_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right b _)

open Certificate in
/-- A fixed set of twelve primes and 256 disjoint rows give the upper
bound |A| ≤ 0.924575667 N + 1048576. -/
theorem cubeSidon_upper_bound_256 {A : List Nat} {N : Nat}
    (h : IsCubeSidon A) (hd : A.Nodup) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    1000000000 * A.length ≤ 924575667 * N + 1048576000000000 := by
  have b := cubeSidon_nested_linear h hd ha primes_ok table_ok table_nodup 1000000000
  rw [table_gain,table_error] at b
  omega

end Cofactors

/-- Uniform loss in any fixed residue class of every sufficiently large
window (N,N+N/R]. Even with a local colouring, keeping each colour class
cube-Sidon requires linearly many omissions. -/
theorem cubeSidon_window_omissions (D R s : Nat) (hd : 0 < D) (hr : 0 < R) :
    ∃ C, 0 < C ∧ ∀ (N : Nat) (A : List Nat) (g : Nat → Nat), Local.Invariant D g →
      (∀ j, IsCubeSidon (A.filter fun x => g x = j)) →
      N/C ≤ 4*(Density.points (fun x =>
        N < x ∧ R*x ≤ (R+1)*N ∧ x%D = s%D ∧ x ∉ A) ((R+1)*N)).length := by
  obtain ⟨C,hC,v,⟨va,vac,vcd,vdb,_,_⟩,many⟩ := Narrow.many D R s hd
  refine ⟨C,hC,fun N A g hg hs => ?_⟩
  let L := Density.points (fun x =>
    N < x ∧ R*x ≤ (R+1)*N ∧ x%D = s%D ∧ x ∉ A) ((R+1)*N)
  let recover (w : Nat) := L.map fun x => Narrow.dil (x/w) v
  apply (many N (N/C) (Nat.mul_div_le N C) g hg).le_count
  refine ⟨(recover v.a ++ recover v.b) ++ (recover v.c ++ recover v.d),?_,?_⟩
  · change _ ≤ 4*L.length
    simp only [recover,List.length_append,List.length_map]
    omega
  rintro q ⟨⟨ha,hac,hcd,hdb,_,he⟩,hlo,hhi,⟨ra,rb,rc,rd⟩,ca,cc,cd,t,ht⟩
  have one (w x : Nat) (hw : 0 < w) (h1 : q.a ≤ x) (h2 : x ≤ q.b) (h3 : x%D = s%D)
      (h4 : x = t*w) (h5 : g x = g q.b) :
      q ∈ recover w ∨ x ∈ A.filter (fun y => g y = g q.b) := by
    by_cases h : x ∈ A
    · exact Or.inr (List.mem_filter.mpr ⟨h,decide_eq_true h5⟩)
    have h6 := Nat.le_trans (Nat.mul_le_mul_left R h2) hhi
    have h7 := Nat.le_trans (Nat.le_mul_of_pos_left x hr) h6
    have hx : x ∈ L := Density.mem.mpr ⟨by omega,h7,by omega,h6,h3,h⟩
    exact Or.inl (List.mem_map.mpr ⟨x,hx,by rw [h4,Nat.mul_div_cancel _ hw,← ht]⟩)
  rcases one v.a q.a va (by omega) (by omega) ra (by rw [ht]; rfl) ca with a|a
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl a)))
  rcases one v.b q.b (by omega) (by omega) (by omega) rb (by rw [ht]; rfl) rfl with b|b
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr b)))
  rcases one v.c q.c (by omega) (by omega) (by omega) rc (by rw [ht]; rfl) cc with c|c
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl c)))
  rcases one v.d q.d (by omega) (by omega) (by omega) rd (by rw [ht]; rfl) cd with d|d
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr d)))
  exact False.elim ((hs (g q.b)).no_crossing a b c d (by omega) hac (by omega) he)

private theorem cube_lt {a b : Nat} (h : a < b) : a^3 < b^3 :=
  Nat.pow_lt_pow_left h (by decide)

/-- Test just the ordered nontrivial collisions in the ambient prefix. -/
theorem cubeSidon_of_avoids_collisions {N : Nat} {A : List Nat} (hv : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N)
    (avoid : ∀ q, Good N q → ¬ QuadInside A q) : IsCubeSidon A := by
  intro a ha b hb c hc d hd hab hcd he
  rcases Nat.lt_trichotomy a c with h | h | h
  · have hdb : d < b := by
      apply Nat.lt_of_not_ge
      intro hbd
      have := cube_lt h
      have := Nat.pow_le_pow_left hbd 3
      omega
    exact False.elim (avoid ⟨a,b,c,d⟩ ⟨(hv _ ha).1,h,hcd,hdb,(hv _ hb).2,he⟩
      ⟨ha,hb,hc,hd⟩)
  · exact ⟨h, (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by rw [h] at he; omega)⟩
  · have hbd : b < d := by
      apply Nat.lt_of_not_ge
      intro hdb
      have := cube_lt h
      have := Nat.pow_le_pow_left hdb 3
      omega
    exact False.elim (avoid ⟨c,d,a,b⟩ ⟨(hv _ hc).1,h,hab,hbd,(hv _ hd).2,he.symm⟩
      ⟨hc,hd,ha,hb⟩)

namespace Induced.Blocks
variable {N : Nat} (M : Blocks N) {A : List Nat}

theorem sidon_iff (sub : A ⊆ M.ids) (clean : M.Clean A) {S : List Nat}
    (inside : S ⊆ M.union A) :
    IsCubeSidon S ↔ ∀ i ∈ A, ¬ points (M.row i) ⊆ S := by
  constructor
  · intro h i hi all
    obtain ⟨_,ac,cd,db,_,eq⟩ := M.valid i (sub hi)
    simp only [points,List.cons_subset] at all
    exact h.no_crossing all.1 all.2.2.2.1 all.2.1 all.2.2.1 (by omega) ac (by omega) eq
  · intro avoid
    apply cubeSidon_of_avoids_collisions (N := N)
    · intro x hx
      obtain ⟨i,hi,v⟩ := List.mem_flatMap.mp (inside hx)
      have := M.valid i (sub hi)
      simp [points] at v
      unfold Good at this
      omega
    · rintro q g ⟨a,b,c,d⟩
      have s : points q ⊆ S := by simp [points,List.cons_subset,a,b,c,d]
      obtain ⟨i,hi,rfl⟩ := clean q g (fun _ hx => inside (s hx))
      exact avoid i hi s

theorem size (nd : A.Nodup) (sub : A ⊆ M.ids) :
    (M.union A).Nodup ∧ (M.union A).length = 4*A.length := by
  induction A with
  | nil => simp [union]
  | cons i A ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨hi,hs⟩ := List.cons_subset.mp sub
    obtain ⟨d,l⟩ := ih nd hs
    change (points (M.row i) ++ M.union A).Nodup ∧
      (points (M.row i) ++ M.union A).length = _
    have g := M.valid i hi
    have := g.strict
    unfold Good at g
    refine ⟨List.nodup_append.mpr ⟨by simp [points]; omega,d,?_⟩,?_⟩
    · rintro x hx _ hy rfl
      exact ne (M.recover i hi x hx ▸ (M.locate hs hy).1)
    · simp [l,points]; omega

/-- Every deletion that leaves a Sidon sublist costs at least one per
block. This direction requires no condition on the other collisions. -/
theorem cap (nd : A.Nodup) (sub : A ⊆ M.ids) {S : List Nat}
    (sd : S.Nodup) (inside : S ⊆ M.union A) (sid : IsCubeSidon S) :
    S.length ≤ 3*A.length := by
  let D := (M.union A).filter fun x => decide (x ∉ S)
  have covers : A ⊆ D.map M.owner := by
    intro i hi
    have omission : ∃ x ∈ points (M.row i), x ∉ S := by
      apply Classical.byContradiction
      intro none
      have all : points (M.row i) ⊆ S := fun x hx =>
        Classical.byContradiction fun ne => none ⟨x,hx,ne⟩
      obtain ⟨_,ac,cd,db,_,eq⟩ := M.valid i (sub hi)
      simp only [points,List.cons_subset] at all
      exact sid.no_crossing all.1 all.2.2.2.1 all.2.1 all.2.2.1 (by omega) ac (by omega) eq
    obtain ⟨x,hx,ne⟩ := omission
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨i,hi,hx⟩,by simp [ne]⟩,M.recover i (sub hi) x hx⟩
  have a := nd.length_le_of_subset covers
  rw [List.length_map] at a
  obtain ⟨u,l⟩ := M.size nd sub
  have hd : (S ++ D).Nodup := List.nodup_append.mpr ⟨sd,u.sublist List.filter_sublist,by
    rintro x hx _ h rfl
    exact (of_decide_eq_true (List.mem_filter.mp h).2) hx⟩
  have c := hd.length_le_of_subset (show S ++ D ⊆ M.union A by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => inside h) (fun h => (List.mem_filter.mp h).1))
  rw [List.length_append,l] at c
  omega

/-- Designate one new vertex per block, leaving three old ones.
Each side is Sidon and single-outside admissibility is exact. -/
theorem single_tests (sub : A ⊆ M.ids) (clean : M.Clean A) {O W : List Nat}
    (cover : ∀ x, x ∈ M.union A ↔ x ∈ O ∨ x ∈ W)
    (dis : ∀ x ∈ O, x ∉ W)
    (one : ∀ i ∈ A, ∃ w ∈ W, w ∈ points (M.row i) ∧
      ∀ x ∈ points (M.row i), x ≠ w → x ∈ O) :
    IsCubeSidon O ∧ IsCubeSidon W ∧
    ∀ T U : List Nat, T ⊆ O → U ⊆ W →
      (IsCubeSidon (T ++ U) ↔ ∀ w ∈ U, IsCubeSidon (w::T)) := by
  have o : O ⊆ M.union A := fun x hx => (cover x).mpr (.inl hx)
  have w : W ⊆ M.union A := fun x hx => (cover x).mpr (.inr hx)
  refine ⟨(M.sidon_iff sub clean o).mpr ?_,(M.sidon_iff sub clean w).mpr ?_,?_⟩
  · intro i hi all
    obtain ⟨y,hy,h,_⟩ := one i hi
    exact dis y (all h) hy
  · intro i hi all
    obtain ⟨y,_,_,old⟩ := one i hi
    have g := (M.valid i (sub hi)).2.1
    have a : (M.row i).a ∈ points (M.row i) := by simp [points]
    have c : (M.row i).c ∈ points (M.row i) := by simp [points]
    by_cases h : (M.row i).a = y
    · exact dis _ (old _ c (by omega)) (all c)
    · exact dis _ (old _ a h) (all a)
  · intro T U t u
    have ins : T ++ U ⊆ M.union A := fun _ h => (List.mem_append.mp h).elim
      (fun z => o (t z)) (fun z => w (u z))
    constructor
    · intro sid y hy
      apply sid.subset
      intro x hx
      rcases List.mem_cons.mp hx with rfl|e
      · exact List.mem_append_right _ hy
      · exact List.mem_append_left _ e
    · intro tests
      apply (M.sidon_iff sub clean ins).mpr
      intro i hi all
      obtain ⟨y,hy,mem,old⟩ := one i hi
      have uy := (List.mem_append.mp (all mem)).resolve_left (fun h => dis _ (t h) hy)
      apply (M.sidon_iff sub clean (show y::T ⊆ M.union A from
        List.cons_subset.mpr ⟨w hy,fun _ h => o (t h)⟩)).mp (tests y uy) i hi
      intro x hx
      by_cases e : x = y
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons.mpr (.inr ((List.mem_append.mp (all hx)).resolve_right
          (fun h => dis _ (old x hx e) (u h))))

end Induced.Blocks

/-! ## Spacing within one residue class -/

private theorem class_diff {m a b : Nat} (h : a%m = b%m) (hab : a ≤ b) :
    ∃ x, b = a + m*x := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right (c := m) hab)
  have he := Nat.mod_add_div b m
  rw [← h,hx,Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div] at he
  exact ⟨x,he.symm⟩

/-- Sharp spacing inequality for a collision in one reduced residue class. -/
private theorem reduced_data {a b c d m : Nat}
    (hm : 0 < m) (ha : m.Coprime a) (hb : a%m = b%m) (hc : a%m = c%m)
    (hd : a%m = d%m) (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (he : a^3+b^3 = c^3+d^3) :
    9*m^2*(a+b)+14*m^4 ≤ 3*(b-a)^2 ∧
      (0 < a → ¬ 3 ∣ m → 8*m^2*b+36*m^4 < b^2) ∧
      ∃ l j, 0 < l ∧ 0 < j ∧ ProgressionCount.Label m l j ⟨a,b,c,d⟩ := by
  have hs := Collisions.gap hac hcd hdb he
  have hid := cube_pair_identity (show a ≤ b by omega)
  rw [he,cube_pair_identity hcd] at hid
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hs)
  rw [hk] at hid
  have hk6 := congrArg (· % 6) he
  rw [Nat.add_mod, Nat.add_mod (c^3), cube_mod_six, cube_mod_six,
    cube_mod_six, cube_mod_six, ← Nat.add_mod, ← Nat.add_mod] at hk6
  obtain ⟨r,hr,hx,hf⟩ := collision_parameters (show 0 < k by omega) hid.symm
  obtain ⟨x,rfl⟩ := class_diff hb (by omega)
  obtain ⟨u,rfl⟩ := class_diff hc (by omega)
  obtain ⟨y,rfl⟩ := class_diff (hc.symm.trans hd) hcd
  have hw : a+m*u + m*y = a+m*(u+y) := by grind
  rw [hw] at hk he
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hx
  rw [Nat.add_sub_cancel_left] at hf ⊢
  obtain ⟨n,J,hn,hj,ht,hl,_,e,f⟩ :=
    ProgressionGap.parameters hm ha hk he (by omega) (by omega) rfl rfl hr hx hf
  refine ⟨ProgressionGap.normalized_bound hn hj e f,fun hp h3 =>
    ProgressionGap.unit_bound hp ha rfl rfl hm h3 hn hj ht e f,n,J,hn,hj,?_⟩
  rw [hl,← hw] at hk
  exact ProgressionCount.label_of_parameters (Nat.add_sub_cancel_left _ _)
    (Nat.add_sub_cancel_left _ _) hk e f

/-- Sharp spacing inequality for a collision in one reduced residue class. -/
theorem cube_collision_progression_gap {a b c d m : Nat}
    (hm : 0 < m) (ha : m.Coprime a) (hb : a%m = b%m) (hc : a%m = c%m)
    (hd : a%m = d%m) (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (he : a^3+b^3 = c^3+d^3) :
    9*m^2*(a+b)+14*m^4 ≤ 3*(b-a)^2 :=
  (reduced_data hm ha hb hc hd hac hcd hdb he).1

private theorem extract_reduced (N : Nat) : ProgressionAverage.Extract N := by
  rintro m hm ⟨a,b,c,d⟩ ⟨_,hac,hcd,hdb,_,he⟩ ⟨ha,hb,hc,hd⟩
  exact (reduced_data hm ha hb hc hd hac hcd hdb he).2.2

/-- Uniform in A rational directions for the second root divided by the gap.
Taking K ≍ √A gives O(A+√N A^(1/4)) before divisor losses. -/
theorem primitive_direction_count {N T K A V : Nat} {S : Nat × Nat → Prop}
    (hN : 0 < N) (ht : FewDivisors (ProgressionAverage.limit N) T)
    (hT : 0 < T) (ha : 0 < A) (hk : A ≤ K^2)
    (hv : 1536*N*K ≤ V^2) (hv' : V ≤ ProgressionAverage.limit N) (test : Count S A) :
    Count (fun w => Good N w ∧ Rotation.gcd w = 1 ∧ ProgressionDirections.Hit S w)
      ((2*A+V)*T^5 + V*T^8) :=
  ProgressionDirections.count (extract_reduced N) hN ht hT ha hk hv hv' test

/-- Exclude all multiples of primitive heights with q+h ≤ b^(1/2−1/(3t)),
where q/h is the reduced second root divided by the gap. -/
theorem dense_avoiding_low_directions {t : Nat} (ht : 3 ≤ t) :
    Density.Dense (Density.Free (fun b =>
      ∃ w, Good b w ∧ w.b = b ∧ ProgressionDirections.Low t w)) :=
  ProgressionTail.dense_of_summable (ProgressionMaximal.summable ht
    (ProgressionDirections.sparse extract_reduced (ProgressionDirections.low_few ht)))

/-- Count all reduced step-edge incidences with step at least M.
One edge can have several such steps. -/
theorem reduced_collision_tail {N M H W T : Nat}
    (hm : 0 < M) (hn : N ≤ M^2*H) (hw : N < M*(W+1))
    (ht : FewDivisors (ProgressionAverage.budget H W) T) (hT : 0 < T) :
    Count (fun i : ProgressionRays.Entry =>
      M ≤ i.1 ∧ Good N i.2 ∧ ProgressionCount.Reduced i.1 i.2)
      (H^3*T^4 + 10*W*T^8) :=
  ProgressionAverage.incidences (extract_reduced N) hm hn hw ht hT

/-- Use a cover of the admissible Eisenstein tests for the first term.
The height varies with the step and includes all reduced classes. -/
theorem reduced_collision_filtered {H B A T : Nat}
    (ht : FewDivisors (ProgressionAverage.budget H (B*H)) T) (hT : 0 < T)
    (test : Count (ProgressionRegion.Viable H (B*H)) A) :
    Count (fun i : ProgressionRays.Entry =>
      0 < i.1 ∧ i.1 ≤ B ∧ Good (i.1^2*H) i.2 ∧ ProgressionCount.Reduced i.1 i.2)
      (A*T^4 + 10*(B*H)*T^8) :=
  ProgressionRegion.filtered (extract_reduced _) ht hT test

/-- For every positive N there is a whole reduced residue class through
N of length ≫ₜ N^((5t−288)/(8t)) whose cubes form a Sidon set. -/
theorem cubeSidon_progression_five_eighths_sub (t : Nat) (ht : 58 ≤ t)
    (N : Nat) (hn : 1 ≤ N) :
    ∃ r m h, 0 < r ∧ r < m ∧ m.Coprime r ∧
      (∀ a, a ∈ List.range' r h m ↔ 1 ≤ a ∧ a ≤ N ∧ a%m = r) ∧
      IsCubeSidon (List.range' r h m) ∧
      N^(5*t-288) ≤ ProgressionAverage.constant t*h^(8*t) := by
  obtain ⟨r,m,h,hr,hm,hc,he,hv,hsize⟩ :=
    ProgressionAverage.five_eighths (extract_reduced N) hn t ht
  refine ⟨r,m,h,hr,hm,hc,hv,?_,hsize⟩
  have mem := fun a ha => (hv a).mp ha
  apply cubeSidon_of_avoids_collisions (N := N) (fun a ha => ⟨(mem a ha).1,(mem a ha).2.1⟩)
  rintro q hg ⟨aa,ab,ac,ad⟩
  have ra := (mem q.a aa).2.2
  have cop : m.Coprime q.a := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,ra,Nat.gcd_comm]
    exact hc
  exact he ⟨q,hg,⟨cop,ra.trans (mem q.b ab).2.2.symm,
    ra.trans (mem q.c ac).2.2.symm,ra.trans (mem q.d ad).2.2.symm⟩,ra⟩

/-- Total collisions in all unit classes of a single step, including
imprimitive collisions. T is a divisor bound up to (3 H² N)². -/
theorem reduced_collision_count {m H N T : Nat} (hm : 0 < m) (hn : N ≤ m^2*H)
    (ht : FewDivisors ((3*H^2*N)^2) T) :
    Count (fun q => Good N q ∧ ProgressionCount.Reduced m q) (H/2*(H^2/2*T^3)) := by
  rw [show H/2*(H^2/2*T^3) = H/2*(H^2/2*(T*(T*T))) by grind]
  exact ProgressionCount.count ht hm hn (extract_reduced N m hm)

/-- Outside at most ⌊H/2⌋ ⌊H²/2⌋ T³ residues, the entire reduced class up to N
is cube-Sidon. The same exceptional list works for all subsets. -/
theorem cubeSidon_except_classes {m H N T : Nat} (hm : 0 < m) (hn : N ≤ m^2*H)
    (ht : FewDivisors ((3*H^2*N)^2) T) :
    ∃ bad : List Nat, bad.length ≤ H/2*(H^2/2*T^3) ∧ ∀ r, m.Coprime r → r%m ∉ bad →
      ∀ A : List Nat, (∀ a ∈ A, 1 ≤ a ∧ a ≤ N ∧ a%m = r%m) → IsCubeSidon A := by
  obtain ⟨rows,hlen,mem⟩ := reduced_collision_count hm hn ht
  refine ⟨rows.map (fun q => q.a%m),by simpa,?_⟩
  intro r hr hr' A hA
  apply cubeSidon_of_avoids_collisions (N := N) (fun a h => ⟨(hA a h).1,(hA a h).2.1⟩)
  intro q hq h
  obtain ⟨aa,ab,ac,ad⟩ := h
  have ra := (hA q.a aa).2.2
  have cop : m.Coprime q.a := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,ra,← Nat.gcd_rec]
    exact hr
  apply hr'
  exact List.mem_map.mpr ⟨q,mem q ⟨hq,cop,ra.trans (hA q.b ab).2.2.symm,
    ra.trans (hA q.c ac).2.2.symm,ra.trans (hA q.d ad).2.2.symm⟩,ra⟩

/-- With a power-of-two step there are m/2 unit classes to choose from.
The indicated progression contains all mH possible terms, without deletions. -/
theorem cubeSidon_dyadic_progression {i H T : Nat} (m : Nat) (he : m = 2^(i+1))
    (ht : FewDivisors ((3*H^2*(m^2*H))^2) T) (hb : H/2*(H^2/2*T^3) < 2^i) :
    ∃ r, 0 < r ∧ r < m ∧ m.Coprime r ∧
      (∀ a ∈ List.range' r (m*H) m, 1 ≤ a ∧ a ≤ m^2*H) ∧
      IsCubeSidon (List.range' r (m*H) m) := by
  have hm : 0 < m := he ▸ Nat.pow_pos (by decide)
  obtain ⟨bad,hlen,h⟩ := cubeSidon_except_classes hm (Nat.le_refl (m^2*H)) ht
  have hns : ¬ List.range' 1 (2^i) 2 ⊆ bad := by
    intro hs
    have := (List.nodup_range' 2 (by decide)).length_le_of_subset hs
    rw [List.length_range'] at this
    omega
  unfold List.Subset at hns
  obtain ⟨r,hr⟩ := Classical.not_forall.mp hns
  obtain ⟨hr,hn⟩ := Classical.not_imp.mp hr
  obtain ⟨u,hu,hr⟩ := List.mem_range'.mp hr
  have hrm : r < m := by rw [he,Nat.pow_succ]; omega
  have hc : m.Coprime r := by
    rw [he]
    apply Nat.Coprime.pow_left
    apply Nat.gcd_eq_one_iff.mpr
    intro d hd hdr
    have dd := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by decide)
    by_cases h2 : d = 2
    · subst d
      omega
    omega
  have mem (a) (ha : a ∈ List.range' r (m*H) m) :
      1 ≤ a ∧ a ≤ m^2*H ∧ a%m = r%m := by
    obtain ⟨v,hv,rfl⟩ := List.mem_range'.mp ha
    have := Nat.mul_le_mul_left m (show v+1 ≤ m*H by omega)
    rw [Nat.mul_succ,← Nat.mul_assoc,← Nat.pow_two] at this
    exact ⟨by omega,by omega,Nat.add_mul_mod_self_left _ _ _⟩
  refine ⟨r,by omega,hrm,hc,fun a ha => ⟨(mem a ha).1,(mem a ha).2.1⟩,
    h r hc ?_ _ mem⟩
  rwa [Nat.mod_eq_of_lt hrm]

/-- One complete unit class up to N is cube-Sidon for
N/m² ≤ (9+√249)/6. -/
theorem cubeSidon_reduced_class {A : List Nat} {m r N : Nat}
    (hm : 0 < m) (hr : m.Coprime r) (ht : 3*N^2 ≤ 9*m^2*N+14*m^4)
    (hv : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N ∧ a%m = r%m) : IsCubeSidon A := by
  apply cubeSidon_of_avoids_collisions (N := N) (fun a h => ⟨(hv a h).1,(hv a h).2.1⟩)
  rintro ⟨a,b,c,d⟩ ⟨ha,hac,hcd,hdb,hb,he⟩ ⟨aa,ab,ac,ad⟩
  have ra := (hv a aa).2.2
  have cop : m.Coprime a := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,ra,← Nat.gcd_rec]
    exact hr
  have hg := cube_collision_progression_gap hm cop (ra.trans (hv b ab).2.2.symm)
    (ra.trans (hv c ac).2.2.symm) (ra.trans (hv d ad).2.2.symm) hac hcd hdb he
  change b ≤ N at hb
  change 0 < a at ha
  have hb' : a < b := Nat.lt_trans (Nat.lt_of_lt_of_le hac hcd) hdb
  have h1 := Nat.pow_lt_pow_left (show b-a < b by omega) (by decide : 2 ≠ 0)
  have hh : 9*m^2*b + 14*m^4 < 3*b^2 := by grind
  have hbm : 3*m^2 ≤ b := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_le_mul_right b (Nat.le_of_lt h)
    grind
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb
  have := Nat.mul_le_mul_right j hbm
  rw [hj] at ht
  grind

/-- One complete unit class up to N is cube-Sidon for
3 ∤ m and N/m² ≤ 4+√52. -/
theorem cubeSidon_reduced_class_unit_three {A : List Nat} {m r N : Nat}
    (hm : 0 < m) (hr : m.Coprime r) (h3 : ¬ 3 ∣ m)
    (ht : N^2 ≤ 8*m^2*N+36*m^4)
    (hv : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N ∧ a%m = r%m) : IsCubeSidon A := by
  apply cubeSidon_of_avoids_collisions (N := N) (fun a h => ⟨(hv a h).1,(hv a h).2.1⟩)
  rintro ⟨a,b,c,d⟩ ⟨ha,hac,hcd,hdb,hb,he⟩ ⟨aa,ab,ac,ad⟩
  have ra := (hv a aa).2.2
  have cop : m.Coprime a := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,ra,← Nat.gcd_rec]
    exact hr
  have hh := (reduced_data hm cop (ra.trans (hv b ab).2.2.symm)
    (ra.trans (hv c ac).2.2.symm) (ra.trans (hv d ad).2.2.symm) hac hcd hdb he).2.1 ha h3
  have hbm : 8*m^2 ≤ b := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_le_mul_right b (Nat.le_of_lt h)
    grind
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show b ≤ N from hb)
  have := Nat.mul_le_mul_right j hbm
  rw [hj] at ht
  grind

/-- For steps prime to 3 the threshold 4+√52 is within 10⁻¹³ of
a collision. See scripts/r43_unit.py for the rational family. -/
theorem reduced_class_unit_three_near_sharp :
    ∃ m a b c d : Nat, 0 < m ∧ ¬ 3 ∣ m ∧ 0 < a ∧ m.Coprime a ∧
      a%m = b%m ∧ a%m = c%m ∧ a%m = d%m ∧ a < c ∧ c < d ∧ d < b ∧
      a^3+b^3 = c^3+d^3 ∧ 8*m^2*(a+b)+36*m^4 = (b-a)^2 ∧
      8*m^2*b+36*m^4 < b^2 ∧
      (let t := 10^13
       (t*b-m^2)^2 < 8*(t*m^2)*(t*b-m^2)+36*(t*m^2)^2) := by
  refine ⟨192861965193172269376872116125696,
    188956402891863992179667632574903766130457210839649,
    417005228894740676305815028191543008069423465309839188483637568097,
    260049508775021210460938508309616867115420569333649314225716519521,
    380130145828754006491567148119702399643497248649004550722760794721,?_⟩
  decide +kernel

/-- Choose the step just above the seventh root of 2 N³ T³. -/
theorem cubeSidon_progression_of_divisors {N T : Nat} (hN : 0 < N) (hT : 0 < T)
    (ht : FewDivisors ((3*N^3)^2) T) :
    ∃ r m n : Nat, 0 < r ∧ 0 < m ∧ m.Coprime r ∧
      (∀ a ∈ List.range' r n m, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon (List.range' r n m) ∧
      N^4 ≤ 32768*T^3*n^7 := by
  let B := 2*N^3*T^3
  have hp : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hN)) (Nat.pow_pos hT)
  obtain ⟨u,hu,hu'⟩ := Alteration.floor_root 7 (by decide) B
  have up : u ≠ 0 := by intro e; rw [e] at hu'; simp at hu'; omega
  let m := 2^(u.log2+1)
  have hm : 0 < m := Nat.pow_pos (by decide)
  have hlow : B < m^7 := Nat.lt_of_lt_of_le hu' (Nat.pow_le_pow_left Nat.lt_log2_self _)
  have hhigh : m^7 ≤ 128*B := by
    have h : m ≤ 2*u := by
      unfold m
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.log2_self_le up)
    have h' := Nat.pow_le_pow_left h 7
    rw [Nat.mul_pow] at h'
    exact Nat.le_trans h' (Nat.mul_le_mul_left _ hu)
  have size (n : Nat) (hn : N ≤ 2*m*n) : N^4 ≤ 32768*T^3*n^7 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3) hN)
    have h1 := Nat.pow_le_pow_left hn 7
    rw [Nat.mul_pow,Nat.mul_pow] at h1
    have h2 := Nat.mul_le_mul_right (n^7) (Nat.mul_le_mul_left (2^7) hhigh)
    unfold B at h2
    grind
  by_cases h : m^2 ≤ N
  · let H := N/m^2
    have h2 : 0 < m^2 := Nat.pow_pos hm
    have hH : 1 ≤ H := (Nat.le_div_iff_mul_le h2).mpr (by simpa)
    have hn : m^2*H ≤ N := Nat.mul_div_le _ _
    have hb : H/2*(H^2/2*T^3) < 2^u.log2 := by
      have h1 := Nat.mul_le_mul_right (T^3) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 3))
      have hsmall : H/2*(H^2/2*T^3) ≤ H^3*T^3 := by
        have h := Nat.mul_le_mul (Nat.div_le_self H 2) (Nat.div_le_self (H^2) 2)
        have := Nat.mul_le_mul_right (T^3) h
        grind
      have hbig := Nat.mul_le_mul_left (2*m^6) hsmall
      have h2 : 2*m^6*(H/2*(H^2/2*T^3)) < m^7 := by unfold B at hlow; grind
      apply Nat.lt_of_mul_lt_mul_left (a := 2*m^6)
      rw [show 2*m^6*2^u.log2 = m^7 by unfold m; rw [Nat.pow_succ 2]; grind]
      exact h2
    have ht' : FewDivisors ((3*H^2*(m^2*H))^2) T := by
      have hh := Nat.div_le_self N (m^2)
      have hh' := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hh 2)) hn
      rw [Nat.mul_assoc 3 (N^2),← Nat.pow_succ] at hh'
      exact fun _ a b => ht _ a (Nat.le_trans b (Nat.pow_le_pow_left hh' 2))
    obtain ⟨r,hr,_,hc,hv,hs⟩ := cubeSidon_dyadic_progression (i := u.log2) m rfl ht' hb
    refine ⟨r,m,m*H,hr,hm,hc,fun a ha => ⟨(hv a ha).1,Nat.le_trans (hv a ha).2 hn⟩,
      hs,size _ ?_⟩
    have hu : N < m^2*(H+1) := Nat.lt_mul_div_succ N h2
    have hh := Nat.mul_le_mul_left (m^2) (show H+1 ≤ 2*H by omega)
    grind
  · let n := N.sqrt
    have hn : n*n ≤ N := Nat.sqrt_le N
    have hu : N < (n+1)*(n+1) := Nat.lt_succ_sqrt N
    have hpos : 0 < n := by
      by_cases hz : n = 0
      · rw [hz] at hu; omega
      omega
    have hnm : n+1 ≤ m := by
      apply Nat.le_of_not_gt
      intro hi
      have := Nat.pow_le_pow_left (show m ≤ n by omega) 2
      rw [Nat.pow_two n] at this
      omega
    have mem (a) (ha : a ∈ List.range' 1 n n) : 1 ≤ a ∧ a ≤ n*n ∧ a%n = 1%n := by
      obtain ⟨v,hv,rfl⟩ := List.mem_range'.mp ha
      have := Nat.mul_le_mul_left n (show v+1 ≤ n by omega)
      rw [Nat.mul_succ] at this
      exact ⟨by omega,by omega,Nat.add_mul_mod_self_left _ _ _⟩
    refine ⟨1,n,n,by decide,hpos,Nat.coprime_one_right _,
      fun a ha => ⟨(mem a ha).1,Nat.le_trans (mem a ha).2.1 hn⟩,
      cubeSidon_reduced_class hpos (Nat.coprime_one_right _) (by grind) mem,size _ ?_⟩
    have := Nat.mul_le_mul hnm (show n+1 ≤ 2*n by omega)
    grind

def progressionConstant (t : Nat) := 32768^t * ((t^t)^(2^t-2)*3^2)^3

/-- For every positive N there is an entire arithmetic progression of
cube-Sidon bases of length ≫ₜ N^((4t−18)/(7t)). -/
theorem cubeSidon_progression_four_sevenths_sub (t : Nat) (ht : 5 ≤ t)
    (N : Nat) (hn : 1 ≤ N) :
    ∃ r m n : Nat, 0 < r ∧ 0 < m ∧ m.Coprime r ∧
      (∀ a ∈ List.range' r n m, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon (List.range' r n m) ∧
      N^(4*t-18) ≤ progressionConstant t * n^(7*t) := by
  obtain ⟨T,hT,hsize,hcov⟩ := Alteration.uniform t (by omega) ((3*N^3)^2)
    (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hn)))
  obtain ⟨r,m,n,hr,hm,hc,hv,hs,hcnt⟩ := cubeSidon_progression_of_divisors hn hT hcov
  refine ⟨r,m,n,hr,hm,hc,hv,hs,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 18) hn)⟩
  rw [← Nat.pow_add, show 18+(4*t-18) = 4*t by omega]
  have h2 := Nat.pow_le_pow_left hcnt t
  rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul T, Nat.mul_comm 3 t,
      Nat.pow_mul T, ← Nat.pow_mul n] at h2
  rw [Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_mul N] at hsize
  have h3 := Nat.pow_le_pow_left hsize 3
  rw [Nat.mul_pow, ← Nat.pow_mul N] at h3
  have h4 := Nat.mul_le_mul_right (n^(7*t)) (Nat.mul_le_mul_left (32768^t) h3)
  unfold progressionConstant
  exact Nat.le_trans h2 (Nat.le_trans h4 (by grind))

/-- A missing element in every block of a progression bounded by
two successive values r(1+mj)³ and r(1+m(j+5))³. -/
theorem IsCubeSidon.omit_cubic_block {A : List Nat} (h : IsCubeSidon A)
    (r m j : Nat) (hr : 0 < r) (hm : 0 < m) :
    ∃ x, r*(1+m*j)^3 < x ∧ x < r*(1+m*(j+5))^3 ∧ x%m = r%m ∧ x ∉ A := by
  obtain ⟨q,⟨_,hac,hcd,hdb,_,he⟩,ha,hb,ra,rb,rc,rd⟩ := CubicSeed.block r m j hr hm
  by_cases aa : q.a ∈ A
  · by_cases ab : q.b ∈ A
    · by_cases ac : q.c ∈ A
      · by_cases ad : q.d ∈ A
        · exact False.elim (h.no_crossing aa ab ac ad (by omega) hac (by omega) he)
        · exact ⟨_,by omega,by omega,rd,ad⟩
      · exact ⟨_,by omega,by omega,rc,ac⟩
    · exact ⟨_,by omega,hb,rb,ab⟩
  · exact ⟨_,ha,by omega,ra,aa⟩

/-- An explicit bound on the number of terms in a cube-Sidon
progression, valid for every starting value and step. -/
theorem cubeSidon_progression_length {r m n : Nat} (hr : 0 < r) (hm : 0 < m)
    (h : IsCubeSidon (List.range' r n m)) : n < r*(15+75*m+125*m^2) := by
  obtain ⟨a,ha,hb,hc,hd⟩ := h.omit_cubic_block r m 0 hr hm
  simp only [Nat.mul_zero,Nat.add_zero,Nat.one_pow,Nat.mul_one,Nat.zero_add] at ha hb
  obtain ⟨i,hi⟩ := class_diff hc.symm (Nat.le_of_lt ha)
  have hle : n ≤ i := Nat.le_of_not_gt fun hlt =>
    hd (List.mem_range'.mpr ⟨i,hlt,by rw [hi,Nat.mul_comm]⟩)
  have : m*i < m*(r*(15+75*m+125*m^2)) := by grind
  exact Nat.lt_of_le_of_lt hle (Nat.lt_of_mul_lt_mul_left this)

/-- The gap inequality can be an equality, and the threshold for N/m²
cannot be increased by even 10⁻¹². Here t clears the error denominator. -/
theorem reduced_class_near_sharp :
    ∃ m a b c d : Nat, 0 < m ∧ 0 < a ∧ m.Coprime a ∧
      a%m = b%m ∧ a%m = c%m ∧ a%m = d%m ∧ a < c ∧ c < d ∧ d < b ∧
      a^3+b^3 = c^3+d^3 ∧ 9*m^2*(a+b)+14*m^4 = 3*(b-a)^2 ∧
      9*m^2*b+14*m^4 < 3*b^2 ∧
      (let t := 10^12
       3*(t*b-m^2)^2 < 9*(t*m^2)*(t*b-m^2)+14*(t*m^2)^2) := by
  refine ⟨12361930336605963273808906840611,
    25598087396526229461570468540465256927124738790152,
    631128759376761009972752554586779779525164831870010972303194357,
    340602697881064649253258967830272291343739798426830135628507826,
    596160704789919607707625294924167625757213082772894500931183325,?_⟩
  decide +kernel


/-- For any list V, a largest Sidon sublist exists. -/
theorem cubeSidon_maximum (V : List Nat) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ IsCubeSidon A ∧
      ∀ B : List Nat, B.Nodup → B ⊆ V → IsCubeSidon B → B.length ≤ A.length := by
  let P (n : Nat) := ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ IsCubeSidon A ∧ V.length-A.length = n
  obtain ⟨_,⟨A,ha,hs,h,e⟩,le⟩ := Divisors.least (P := P)
    ⟨_,[],by simp,by simp,by simp [IsCubeSidon],rfl⟩
  refine ⟨A,ha,hs,h,?_⟩
  intro B hd hb hi
  have := le _ ⟨B,hd,hb,hi,rfl⟩
  have := List.Nodup.length_le_of_subset hd hb
  omega

/-- Rational probabilities at each vertex of V, paying the product
once per collision. E must cover all collisions on V and may have
repetitions. The descent proves that each row has four distinct bases. -/
theorem cubeSidon_weighted_selection {N m : Nat} {V : List Nat} (hv : V.Nodup)
    (bounds : ∀ a ∈ V, 1 ≤ a ∧ a ≤ N) (E : List Quad)
    (valid : ∀ q ∈ E, Good N q)
    (complete : ∀ q, Good N q → QuadInside V q → q ∈ E)
    (hm : 0 < m) (w : Nat → Nat) (hw : ∀ i ∈ V, w i ≤ m) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ IsCubeSidon A ∧
      m^3 * (V.map w).sum ≤ m^4*A.length + Moment.test E w := by
  let row (q : Quad) := [q.a,q.b,q.c,q.d]
  have hits : Selection.Valid (E.map row) := by
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact ⟨(valid q hq).nodup,by simp [row],by simp [row]⟩
  obtain ⟨A,hd,hs,hh,hc⟩ := Selection.select_weighted m hm V hv _ hits w hw
  refine ⟨A,hd,hs,cubeSidon_of_avoids_collisions (N := N) (fun a ha => bounds a (hs ha)) ?_,?_⟩
  · rintro q hq ⟨a,b,c,d⟩
    have mem := complete q hq ⟨hs a,hs b,hs c,hs d⟩
    exact hh (row q) (List.mem_map.mpr ⟨q,mem,rfl⟩) (by simp [row,List.cons_subset,a,b,c,d])
  · simpa [Selection.cost,Selection.weight,Moment.test,row,List.map_map,Function.comp_def,
      Nat.mul_assoc] using hc

/-- A profile with mass S/m above 4/3 times the independence number K
must have weighted collision mass at least 27 S⁴/(256 m⁴ K³).
Test the scaled profile at probability 4K w(i)/(3S). -/
theorem cubeSidon_supersaturation {N m K : Nat} {V : List Nat} (hv : V.Nodup)
    (bounds : ∀ a ∈ V, 1 ≤ a ∧ a ≤ N) (E : List Quad)
    (valid : ∀ q ∈ E, Good N q)
    (complete : ∀ q, Good N q → QuadInside V q → q ∈ E)
    (cap : ∀ A : List Nat, A.Nodup → A ⊆ V → IsCubeSidon A → A.length ≤ K)
    (hk : 0 < K) (w : Nat → Nat) (hw : ∀ i ∈ V, w i ≤ m)
    (mass : 4*K*m ≤ 3*(V.map w).sum) :
    27*(V.map w).sum^4 ≤ 256*K^3*Moment.test E w := by
  let S := (V.map w).sum
  by_cases h : S = 0
  · change 27*S^4 ≤ _
    simp [h]
  let g (i : Nat) := 4*K*w i
  have he (E : List Quad) : Moment.test E g = (4*K)^4*Moment.test E w := by
    induction E with
    | nil => simp [Moment.test]
    | cons q E ih =>
      simp only [Moment.test,List.map_cons,List.sum_cons,g] at ih ⊢
      grind
  have hs (L : List Nat) : (L.map g).sum = 4*K*(L.map w).sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons,List.sum_cons,ih,g]; grind
  obtain ⟨A,ha,sub,hi,le⟩ := cubeSidon_weighted_selection hv bounds E valid complete
    (m := 3*S) (by omega) g (fun i h => Nat.le_trans (Nat.mul_le_mul_left _ (hw i h)) mass)
  rw [he,hs] at le
  have t := Nat.mul_le_mul_left ((3*S)^4) (cap A ha sub hi)
  apply Nat.le_of_mul_le_mul_left _ hk
  unfold S at *
  grind

/-- Sharp optimization of the uniform fourth-power alteration estimate.
There is no divisor bound or separate term for repeated summands. -/
theorem cubeSidon_of_collision_count {N B : Nat} (hn : 0 < N) (count : Count (Good N) B) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      N ≤ A.length+B ∧ (3*N ≤ 4*A.length ∨ 27*N^4 ≤ 256*A.length^3*B) := by
  classical
  let V := List.range' 1 N
  have hv : V.Nodup := List.nodup_range'
  have bv (a : Nat) (ha : a ∈ V) : 1 ≤ a ∧ a ≤ N := by
    have := List.mem_range'_1.mp ha
    omega
  obtain ⟨A,ha,hs,h,cap⟩ := cubeSidon_maximum V
  obtain ⟨L,hl,hc⟩ := count
  let E := L.filter fun q => decide (Good N q)
  have he : E.length ≤ B := Nat.le_trans (List.length_filter_le _ _) hl
  have valid (q : Quad) (hq : q ∈ E) : Good N q := of_decide_eq_true (List.mem_filter.mp hq).2
  have complete (q : Quad) (g : Good N q) (_ : QuadInside V q) : q ∈ E :=
    List.mem_filter.mpr ⟨hc q g,decide_eq_true g⟩
  let w (_ : Nat) := 1
  have sw : (V.map w).sum = N := by
    have aux (l : List Nat) : (l.map w).sum = l.length := by
      induction l <;> simp [w] at * <;> omega
    rw [aux]; exact List.length_range'
  have se (l : List Quad) : Moment.test l w = l.length := by
    induction l <;> simp [Moment.test,w] at * <;> omega
  obtain ⟨U,hu,hv',hh,le⟩ := cubeSidon_weighted_selection hv bv E valid complete
    (m := 1) (by decide) w (fun _ _ => Nat.le_refl _)
  rw [sw,se] at le
  have := cap U hu hv' hh
  refine ⟨A,ha,fun i hi => bv i (hs hi),h,by omega,?_⟩
  by_cases h1 : 3*N ≤ 4*A.length
  · exact Or.inl h1
  have kp : 0 < A.length := cap [1] (by simp) (by simp [List.cons_subset,V,List.mem_range'_1,hn])
    (cubeSidon_1_to_4.subset (by simp [List.cons_subset]))
  have t := cubeSidon_supersaturation hv bv E valid complete cap kp w
    (m := 1) (fun _ _ => Nat.le_refl _) (by rw [sw]; omega)
  rw [sw,se] at t
  exact Or.inr (Nat.le_trans t (Nat.mul_le_mul_left _ he))

/-- Almost linear size against just the collisions whose conics have
small squarefree part. Other collisions in A are allowed. -/
theorem avoid_small_part {N T D : Nat} (hn : 0 < N) (hd : 0 < D) (ht : 0 < T)
    (divs : FewDivisors ((3*N^2*N)^2) T) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ List.range' 1 N ∧
      (∀ q, Good N q → QuadInside A q → ∀ n J, 0 < n → 0 < J →
        ProgressionCount.Label 1 n J q → ¬ ProgressionCount.SmallPart D n J) ∧
      N^3 ≤ 64*(D*T^6)*A.length^3 := by
  classical
  obtain ⟨L,hl,hc⟩ := ProgressionCount.small_count (D := D) divs
    (m := 1) (by decide) hn (by simp)
  let row (q : Quad) := [q.a,q.b,q.c,q.d]
  let E := (L.filter fun q => decide (Good N q)).map row
  have he : E.length ≤ N/2*(D*T^6) := by
    unfold E
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) hl
  have valid : ∀ e ∈ E, e.Nodup ∧ e.length = 4 := by
    intro e hh
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
    have hg : Good N q := of_decide_eq_true (List.mem_filter.mp hq).2
    exact ⟨hg.nodup,rfl⟩
  obtain ⟨r,hr,hu⟩ := Alteration.floor_root 3 (by decide) (D*T^6)
  let m := r+1
  have hm : 0 < m := Nat.succ_pos _
  have hb : m^3 ≤ 8*(D*T^6) := by
    have hp := Nat.mul_pos hd (Nat.pow_pos (n := 6) ht)
    have hpos : 0 < r := by
      apply Nat.lt_of_not_ge
      intro h
      rw [show r = 0 by omega] at hu
      omega
    have hh := Nat.pow_le_pow_left (show m ≤ 2*r by unfold m; omega) 3
    rw [Nat.mul_pow] at hh
    exact Nat.le_trans hh (Nat.mul_le_mul_left 8 hr)
  obtain ⟨A,ha,hs,h,le⟩ := Selection.four_uniform m 1 (by decide) hm
    (List.range' 1 N) List.nodup_range' E valid
  refine ⟨A,ha,hs,?_,?_⟩
  · rintro q hq ⟨a,b,c,d⟩ n J hn' hj lab hpart
    apply h (row q) _ (by simp [row,List.cons_subset,a,b,c,d])
    exact List.mem_map.mpr ⟨q,List.mem_filter.mpr
      ⟨hc q ⟨hq,n,J,hn',hj,lab,hpart⟩,decide_eq_true hq⟩,rfl⟩
  simp only [Nat.mul_one,Nat.one_pow,Nat.one_mul,List.length_range'] at le
  have hcost : 2*E.length ≤ N*m^3 := by
    have h1 := Nat.mul_le_mul (show 2*(N/2) ≤ N by omega) (Nat.le_of_lt hu)
    rw [Nat.mul_assoc] at h1
    exact Nat.le_trans (Nat.mul_le_mul_left _ he) h1
  have hsize : N ≤ 2*m*A.length := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3) hm)
    grind
  have h3 := Nat.pow_le_pow_left hsize 3
  rw [Nat.mul_pow,Nat.mul_pow] at h3
  exact Nat.le_trans h3 (Nat.mul_le_mul_right _ (by
    change 8*m^3 ≤ 64*(D*T^6)
    omega))

namespace Alteration
open Selection

-- Fix the inner pair c,d. Each possible outer sum a+b gives at most one edge.
private def Exclude (c d s : Nat) (A : List Nat) : Prop :=
  ∀ a b, a < c → d < b → a+b = s → a^3+b^3 = c^3+d^3 →
    a ∈ A → b ∈ A → c ∈ A → d ∈ A → False

private theorem fixed_sum (m c d s : Nat) (hcd : c ≤ d) :
    Enforce m (if c = d then m else 1) (Exclude c d s) := by
  by_cases h : ∃ a b, a < c ∧ d < b ∧ a+b = s ∧ a^3+b^3 = c^3+d^3
  · obtain ⟨a,b,hac,hdb,hs,he⟩ := h
    have hu (A : List Nat) (ha : ¬ (a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A)) :
        Exclude c d s A := by
      intro u v huc hdv hs' he' hu hv hc hd
      obtain ⟨rfl,rfl⟩ := cube_pair_unique_of_sum_eq (show a ≤ b by omega)
        (show u ≤ v by omega) (hs.trans hs'.symm) (he.trans he'.symm)
      exact ha ⟨hu,hv,hc,hd⟩
    by_cases h : c = d
    · subst d
      have hd : [a,b,c].Nodup := by simp; omega
      apply (Enforce.edge (m := m) [a,b,c] hd (by simp) (by simp)).mono (by simp)
      intro A h
      exact hu A fun ⟨ha,hb,hc,_⟩ => h (by simp [List.cons_subset, ha,hb,hc])
    · have hd : [a,b,c,d].Nodup := by simp; omega
      apply (Enforce.edge (m := m) [a,b,c,d] hd (by simp) (by simp)).mono (by simp [h])
      intro A h
      exact hu A fun ⟨ha,hb,hc,hd⟩ => h (by simp [List.cons_subset, ha,hb,hc,hd])
  · apply Enforce.empty
    intro A a b hac hdb hs he
    exact False.elim (h ⟨a,b,hac,hdb,hs,he⟩)

private def Clean (c d : Nat) (A : List Nat) := ∀ s, Exclude c d s A

private theorem inner {N D : Nat} (h : Covers N D) (m c d : Nat)
    (hc : 1 ≤ c) (hcd : c ≤ d) (hd : d ≤ N) :
    Enforce m (D*(if c = d then m else 1)) (Clean c d) := by
  have hp := Nat.pow_pos (n := 3) (show 0 < c by omega)
  have hc' := Nat.pow_le_pow_left (show c ≤ N by omega) 3
  have hd' := Nat.pow_le_pow_left hd 3
  obtain ⟨l,hl,hdiv⟩ := h (c^3+d^3) (by omega) (by omega)
  apply (Enforce.forall_mem l (Exclude c d) (fun s _ => fixed_sum m c d s hcd)).mono
    (Nat.mul_le_mul_right _ hl)
  intro A hA s a b hac hdb hs he
  have hs' : s ∣ c^3+d^3 := by rw [← hs, ← he]; exact sum_dvd_cube_sum a b
  exact hA s (hdiv s hs') a b hac hdb hs he

private def Prefix (N : Nat) (A : List Nat) := A ⊆ List.range' 1 N → IsCubeSidon A

private def Four (N : Nat) (A : List Nat) :=
  ∀ q, Good N q → q.c < q.d → q.a ∈ A → q.b ∈ A → q.c ∈ A → q.d ∈ A → False

private theorem from_count {N B : Nat} (hc : Count (Good N) B) (m : Nat) :
    Enforce m B (Four N) := by
  obtain ⟨l,hl,hc⟩ := hc
  let R (q : Quad) (A : List Nat) := Good N q → q.c < q.d →
    q.a ∈ A → q.b ∈ A → q.c ∈ A → q.d ∈ A → False
  have hh (q : Quad) (_ : q ∈ l) : Enforce m 1 (R q) := by
    by_cases h : Good N q ∧ q.c < q.d
    · have hq : [q.a,q.b,q.c,q.d].Nodup := by simp [Good] at h; simp; omega
      apply (Enforce.edge (m := m) [q.a,q.b,q.c,q.d] hq (by simp) (by simp)).mono (by simp)
      intro A he _ _ ha hb hc hd
      exact he (by simp [List.cons_subset,ha,hb,hc,hd])
    · exact Enforce.empty fun _ hg hcd => False.elim (h ⟨hg,hcd⟩)
  apply (Enforce.forall_mem l R hh).mono (by simpa)
  exact fun _ ha q hg => ha q (hc q hg) hg

private theorem add_diagonal {N D B m : Nat} (h : Covers N D) (h4 : Enforce m B (Four N)) :
    Enforce m (B + N*(D*m)) (Prefix N) := by
  let V := List.range' 1 N
  have h3 : Enforce m (N*(D*m)) (fun A => ∀ c ∈ V, Clean c c A) := by
    have hv : V.length = N := List.length_range'
    rw [← hv]
    apply Enforce.forall_mem V (fun c => Clean c c)
    intro c hc
    have hc' := List.mem_range'_1.mp hc
    simpa using inner h m c c hc'.1 (Nat.le_refl _) (by omega)
  apply (h4.both h3).mono (Nat.le_refl _)
  intro A hA hs
  apply cubeSidon_of_avoids_collisions (N := N)
  · intro x hx
    have := List.mem_range'_1.mp (hs hx)
    omega
  · rintro q hq ⟨ha,hb,hc,hd⟩
    rcases Nat.eq_or_lt_of_le hq.2.2.1 with he | hlt
    · have hdb := hq.2.2.2.1
      have heq := hq.2.2.2.2.2
      rw [← he] at hdb heq
      exact hA.2 q.c (hs hc) (q.a+q.b) q.a q.b hq.2.1 hdb rfl heq ha hb hc hc
    · exact hA.1 q hq hlt ha hb hc hd

private theorem forbid {N D : Nat} (h : Covers N D) (m : Nat) :
    Enforce m (N*(N*D) + N*(D*m)) (Prefix N) := by
  let V := List.range' 1 N
  have h4 : Enforce m (N*(N*D)) (fun A => ∀ c ∈ V, ∀ d ∈ V, c < d → Clean c d A) := by
    have hv : V.length = N := List.length_range'
    rw [← hv] -- only the budget contains N
    apply Enforce.forall_mem V (fun c A => ∀ d ∈ V, c < d → Clean c d A)
    intro c hc
    apply Enforce.forall_mem V (fun d A => c < d → Clean c d A)
    intro d hd
    by_cases hcd : c < d
    · have hc' := List.mem_range'_1.mp hc
      have hd' := List.mem_range'_1.mp hd
      exact (inner h m c d hc'.1 (Nat.le_of_lt hcd) (by omega)).mono
        (by simp [Nat.ne_of_lt hcd]) (fun _ ha _ => ha)
    · exact Enforce.empty (fun _ h => False.elim (hcd h))
  apply add_diagonal h
  apply h4.mono (Nat.le_refl _)
  intro A hA q hq hcd ha hb hc hd
  obtain ⟨ha',hac,hcd',hdb,hb',he⟩ := hq
  have hq := List.mem_range'_1.mpr (show 1 ≤ q.c ∧ q.c < 1+N by omega)
  have hr := List.mem_range'_1.mpr (show 1 ≤ q.d ∧ q.d < 1+N by omega)
  exact hA q.c hq q.d hr hcd (q.a+q.b) q.a q.b hac hdb rfl he ha hb hc hd

private theorem singleton (N : Nat) : Prefix N [1] := by
  intro _
  exact cubeSidon_1_to_4.subset (by simp [List.cons_subset])

/-- An explicit finite estimate in terms of a divisor bound. -/
theorem of_divisor_bound (N D : Nat) (hn : 0 < N) (hd : 0 < D) (h : Covers N D) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      N^2 ≤ 256*D*A.length^3 := by
  obtain ⟨A,ha,hb,hp,hsize⟩ := optimize N D hn hd (Prefix N) (singleton N) (fun m _ => forbid h m)
  exact ⟨A, ha, hb, hp (fun a h => List.mem_range'_1.mpr (by have := hb a h; omega)), hsize⟩

private theorem conics {N D : Nat} (hN : 0 < N) (ht : FewDivisors (576*N^4) D)
    (R : Nat) (hr : (2*N)^2 ≤ R^3) (m : Nat) :
    Enforce m (6*N*R*D^4 + N*(D*m)) (Prefix N) := by
  have h : Covers N D := by
    intro s hs hs'
    have := Nat.pow_le_pow_right hN (show 3 ≤ 4 by decide)
    exact ht s hs (by omega)
  exact add_diagonal h (from_count (Collisions.count ht hr) m)

/-- The finite version uses the maximum divisor count up to 576N⁴. -/
theorem of_conic_bound (N D : Nat) (hn : 0 < N) (hd : 0 < D) (h : FewDivisors (576*N^4) D) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      N^7 ≤ scale*D^12*A.length^9 := by
  obtain ⟨A,ha,hb,hp,hsize⟩ := conic_optimize N D hn hd (Prefix N) (singleton N)
    (fun R hr m _ => conics hn h R hr m)
  exact ⟨A, ha, hb, hp (fun a h => List.mem_range'_1.mpr (by have := hb a h; omega)), hsize⟩

private theorem slopes {N D : Nat} (hN : 0 < N) (ht : FewDivisors ((4*N)^12) D)
    (R : Nat) (hr : 16*N ≤ R^3) (m : Nat) :
    Enforce m (6912*N*R*D^6 + N*(D*m)) (Prefix N) := by
  have h : Covers N D := by
    intro s hs hs'
    have h1 := Nat.pow_le_pow_right hN (show 3 ≤ 12 by decide)
    apply ht s hs
    rw [Nat.mul_pow]
    omega
  rw [show 4*N = 2*(2*N) by omega] at ht
  exact add_diagonal h (from_count (Slopes.count hN ht hr) m)

/-- Explicit finite bound using the largest divisor count up to (4N)^12. -/
theorem of_slope_bound (N D : Nat) (hn : 0 < N) (hd : 0 < D) (h : FewDivisors ((4*N)^12) D) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      N^8 ≤ slopeScale*D^18*A.length^9 := by
  obtain ⟨A,ha,hb,hp,hsize⟩ := slope_optimize N D hn hd (Prefix N) (singleton N)
    (fun R hr m _ => slopes hn h R hr m)
  exact ⟨A,ha,hb,hp (fun a h => List.mem_range'_1.mpr (by have := hb a h; omega)),hsize⟩

end Alteration

/-- For every integer t ≥ 27, a uniform lower bound of exponent 8/9 − 24/t.
The collision bound counts every dilation and allows repeated middle bases. -/
theorem cubeSidon_eight_ninths_sub (t : Nat) (ht : 27 ≤ t) (N : Nat) (hN : 1 ≤ N) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      N^(8*t-216) ≤ Alteration.slopeConstant t * A.length^(9*t) := by
  obtain ⟨A,ha,hb,hp,hsize⟩ := Alteration.slope_bound t ht N hN (Alteration.Prefix N)
    (Alteration.singleton N) (fun _ h R hr m _ => Alteration.slopes hN h R hr m)
  exact ⟨A,ha,hb,hp (fun a h => List.mem_range'_1.mpr (by have := hb a h; omega)),hsize⟩

/-- Uniform exponent 7/9 − 16/(3t), obtained using all three conics. -/
theorem cubeSidon_seven_ninths_sub (t : Nat) (ht : 7 ≤ t) (N : Nat) (hN : 1 ≤ N) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      N^(7*t-48) ≤ Alteration.conicConstant t * A.length^(9*t) := by
  obtain ⟨A,ha,hb,hp,hsize⟩ := Alteration.conic_bound t ht N hN (Alteration.Prefix N)
    (Alteration.singleton N) (fun _ h R hr m _ => Alteration.conics hN h R hr m)
  exact ⟨A, ha, hb, hp (fun a h => List.mem_range'_1.mpr (by have := hb a h; omega)), hsize⟩

/-- For every integer t ≥ 2 the exponent 2/3 − 1/t holds for all positive N. -/
theorem cubeSidon_two_thirds_sub (t : Nat) (ht : 2 ≤ t) (N : Nat) (hN : 1 ≤ N) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
      N^(2*t-3) ≤ Alteration.constant t * A.length^(3*t) := by
  obtain ⟨A,ha,hb,hp,hsize⟩ := Alteration.bound t ht N hN (Alteration.Prefix N)
    (Alteration.singleton N) (fun _ h m _ => Alteration.forbid h m)
  exact ⟨A, ha, hb, hp (fun a h => List.mem_range'_1.mpr (by have := hb a h; omega)), hsize⟩

/-! ## Reduction to colourings with cube-Sidon colour classes -/

private def classSum (g : Nat → Nat) (l : List Nat) : Nat → Nat
  | 0 => 0
  | t+1 => classSum g l t + (l.filter fun x => g x = t).length

private theorem filter_lt_succ (g : Nat → Nat) (l : List Nat) (t : Nat) :
    (l.filter fun x => g x < t+1).length =
      (l.filter fun x => g x < t).length + (l.filter fun x => g x = t).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h1 : g a < t <;> by_cases h2 : g a = t <;> by_cases h3 : g a < t+1 <;>
      simp [h1, h2, h3] at ih ⊢ <;> omega

private theorem classSum_eq (g : Nat → Nat) (l : List Nat) (t : Nat) :
    classSum g l t = (l.filter fun x => g x < t).length := by
  induction t with
  | zero =>
    simp only [classSum]
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa [List.filter] using ih
  | succ t ih => rw [classSum, ih, filter_lt_succ]

private theorem classSum_bound (g : Nat → Nat) (l : List Nat) (m L : Nat) :
    ∀ t, (∀ j, j < t → (l.filter fun x => g x = j).length * m < L) →
      classSum g l t * m + t ≤ t * L := by
  intro t
  induction t with
  | zero => intro _; simp [classSum]
  | succ t ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h t (by omega)
    rw [classSum, Nat.add_mul, Nat.succ_mul]
    omega

/-- Pigeonhole: some colour class has at least a `1/m` share. -/
theorem pigeonhole_class (g : Nat → Nat) (l : List Nat) (m : Nat) (hm : 0 < m)
    (hg : ∀ x ∈ l, g x < m) :
    ∃ j, j < m ∧ l.length ≤ (l.filter fun x => g x = j).length * m := by
  have htot : classSum g l m = l.length := by
    rw [classSum_eq, List.filter_eq_self.mpr (by simpa using hg)]
  apply Classical.byContradiction
  intro hcon
  have hb := classSum_bound g l m l.length m
    (fun j hj => Nat.lt_of_not_le (fun h => hcon ⟨j, hj, h⟩))
  rw [htot, Nat.mul_comm] at hb
  omega

/-- If for some fixed `m` every `[1,N]` splits into `m` cube-Sidon colour classes,
then the Erdős #1206 statement holds with constant `m`. -/
theorem erdos_1206_of_colourings (m : Nat) (hm : 1 ≤ m)
    (h : ∀ N : Nat, N ≥ 1 → ∃ g : Nat → Nat, (∀ x, g x < m) ∧
      ∀ j, IsCubeSidon ((List.range' 1 N).filter fun x => g x = j)) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat,
        A.Nodup ∧
        (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧
        A.length * k ≥ N := by
  refine ⟨m, hm, fun N hN => ?_⟩
  obtain ⟨g, hgm, hs⟩ := h N hN
  obtain ⟨j, _, hj⟩ := pigeonhole_class g (List.range' 1 N) m (by omega) (fun x _ => hgm x)
  refine ⟨_, List.Nodup.sublist List.filter_sublist List.nodup_range', ?_, hs j, ?_⟩
  · intro a ha
    have := List.mem_range'_1.mp (List.mem_filter.mp ha).1
    omega
  · rw [List.length_range'] at hj
    exact hj

/-! ## A linear number of residual collisions suffices -/

/-- Count a collision with a repeated summand at the same worst-case cost
as any other edge. Each one still uses at least three distinct vertices. -/
private theorem sparse_forbid {N B : Nat} {V : List Nat} (r : Nat) (hr : 0 < r)
    (hv : ∀ a ∈ V, 1 ≤ a ∧ a ≤ N)
    (h : Count (fun q => Good N q ∧ QuadInside V q) B) :
    Selection.Enforce r (B*r) (fun A => A ⊆ V → IsCubeSidon A) := by
  obtain ⟨l,hl,hcov⟩ := h
  let R (q : Quad) (A : List Nat) :=
    Good N q → QuadInside V q → ¬ QuadInside A q
  have hedge (q : Quad) (_ : q ∈ l) : Selection.Enforce r r (R q) := by
    by_cases hq : Good N q
    · obtain ⟨_,hac,hcd,hdb,_,_⟩ := hq
      apply (Alteration.fixed_sum r q.c q.d (q.a+q.b) hcd).mono
        (by split <;> omega)
      intro A hf hgood _ hi
      exact hf q.a q.b hac hdb rfl hgood.2.2.2.2.2 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    · exact Selection.Enforce.empty fun _ hg => False.elim (hq hg)
  apply (Selection.Enforce.forall_mem l R hedge).mono (Nat.mul_le_mul_right _ hl)
  intro A hA hs
  apply cubeSidon_of_avoids_collisions (N := N) (fun x hx => hv x (hs hx))
  intro q hg hi
  have hi' : QuadInside V q := ⟨hs hi.1, hs hi.2.1, hs hi.2.2.1, hs hi.2.2.2⟩
  exact hA q (hcov q ⟨hg,hi'⟩) hg hi' hi

/-- An arbitrary vertex list with B collisions retains a 1/(2r) share
as soon as 2B ≤ r² |V|. The condition includes the diagonal. -/
theorem cubeSidon_of_few_collisions {N B : Nat} {V : List Nat} (r : Nat) (hr : 0 < r)
    (hd : V.Nodup) (hv : ∀ a ∈ V, 1 ≤ a ∧ a ≤ N)
    (h : Count (fun q => Good N q ∧ QuadInside V q) B)
    (hb : 2*B ≤ r^2*V.length) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ IsCubeSidon A ∧ V.length ≤ A.length * (2*r) := by
  obtain ⟨A,ha,hs,hp,hsize⟩ := (sparse_forbid r hr hv h).select hr V hd
  refine ⟨A,ha,hs,hp hs,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 3) hr)⟩
  have := Nat.mul_le_mul_left r hb
  grind

def Monochromatic (g : Nat → Nat) (q : Quad) :=
  g q.a = g q.b ∧ g q.c = g q.b ∧ g q.d = g q.b

/-- It suffices to leave O(N) monochromatic collisions in all classes
combined. For additive colourings a monochromatic primitive edge of maximum
b contributes exactly floor(N/b) such edges through its dilates. -/
theorem erdos_1206_of_few_monochromatic (m C : Nat) (hm : 1 ≤ m)
    (h : ∀ N : Nat, N ≥ 1 → ∃ g : Nat → Nat, (∀ x, g x < m) ∧
      Count (fun q => Good N q ∧ Monochromatic g q) (C*N)) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat,
        A.Nodup ∧
        (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧
        A.length * k ≥ N := by
  let r := Nat.sqrt (2*C*m) + 1
  have hr : 0 < r := Nat.succ_pos _
  refine ⟨2*r*m, Nat.mul_pos (Nat.mul_pos (by decide) hr) hm, fun N hN => ?_⟩
  obtain ⟨g,hg,hcnt⟩ := h N hN
  obtain ⟨j,_,hj⟩ := pigeonhole_class g (List.range' 1 N) m hm (fun x _ => hg x)
  rw [List.length_range'] at hj
  let V := (List.range' 1 N).filter fun x => g x = j
  have hv (x : Nat) (hx : x ∈ V) : 1 ≤ x ∧ x ≤ N := by
    have := List.mem_range'_1.mp (List.mem_filter.mp hx).1
    omega
  have col (x : Nat) (hx : x ∈ V) : g x = j := of_decide_eq_true (List.mem_filter.mp hx).2
  have hcnt' : Count (fun q => Good N q ∧ QuadInside V q) (C*N) := by
    apply hcnt.mono
    rintro q ⟨hq,ha,hb,hc,hd⟩
    exact ⟨hq,by unfold Monochromatic; rw [col _ ha,col _ hb,col _ hc,col _ hd]; simp⟩
  have hb : 2*(C*N) ≤ r^2*V.length := by
    have h1 : 2*C*m ≤ r^2 := by rw [Nat.pow_two]; exact Nat.le_of_lt (Nat.lt_succ_sqrt _)
    have h2 := Nat.mul_le_mul_right V.length h1
    have h3 := Nat.mul_le_mul_left (2*C) (show N ≤ V.length*m from hj)
    grind
  obtain ⟨A,ha,hs,hp,hsize⟩ := cubeSidon_of_few_collisions r hr
    (List.Nodup.sublist List.filter_sublist List.nodup_range') hv hcnt' hb
  refine ⟨A,ha,fun x hx => hv x (hs hx),hp,?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.le_trans hj (Nat.mul_le_mul_right _ hsize)

/-! ## Completely additive colourings -/

private theorem mod_cancel {c a b d : Nat} (h : (c+a)%d = (c+b)%d) : a%d = b%d := by
  have h' : ((c:Int) + a) % d = ((c:Int) + b) % d := by exact_mod_cast h
  exact_mod_cast (Int.emod_add_cancel_left.mp h')

def PrimitiveQuad (q : Quad) := Nat.gcd (Nat.gcd q.a q.b) (Nat.gcd q.c q.d) = 1

def dilate (g : Nat) (q : Quad) : Quad := ⟨g*q.a, g*q.b, g*q.c, g*q.d⟩

/-- A reduced step of size at least b^((t+1)/(3t)) suffices for the
lcm condition, which can also hold at smaller steps. -/
theorem short_label_of_large_step {t : Nat} {q : Quad} (ht : 3 ≤ t)
    (hq : Good q.b q) (h : ProgressionTail.Large t q) : ProgressionTail.Short t q :=
  ProgressionTail.large_step (extract_reduced q.b) ht hq h

/-- Positive lower density on every prefix after excluding every multiple
of every collision height with lcm(n,J) ≤ b^(1−4/(3t)). -/
theorem dense_avoiding_short_labels {t : Nat} (ht : 3 ≤ t) :
    Density.Dense (Density.Free (fun b =>
      ∃ q, Good b q ∧ q.b = b ∧ ProgressionTail.Short t q)) :=
  ProgressionTail.dense ht

/-- Exclude all multiples of the primitive maxima with
max(n, lcm(n, |J−f(n)|)) ≤ b^(1−2/(3t)), at the gcd of base differences. -/
theorem dense_avoiding_shifted_labels (f : Nat → Nat) {t : Nat} (ht : 3 ≤ t) :
    Density.Dense (Density.Free (fun b =>
      ∃ w, Good b w ∧ w.b = b ∧ ProgressionMaximal.Shifted f t w)) :=
  ProgressionMaximal.dense f ht

private theorem dilations_of_sum {P : Quad → Prop} {t : Nat}
    (hsum : ∃ C : Nat, ∀ U N : Nat, 0 < U → ∃ l : List Quad,
      (∀ w, Good N w → U^(3*t) ≤ w.b → P w → w ∈ l) ∧ U*ProgressionTail.weight N l ≤ C*N) :
    ∃ C : Nat, ∀ U N : Nat, 0 < U →
      Count (fun q => ∃ p g, Good N p ∧ U^(3*t) ≤ p.b ∧ P p ∧
        0 < g ∧ g ≤ N/p.b ∧ dilate g p = q) (C*N/U) := by
  obtain ⟨C,hC⟩ := hsum
  refine ⟨C,fun U N hu => ?_⟩
  obtain ⟨l,hl,hw⟩ := hC U N hu
  refine ⟨l.flatMap (fun p => (List.range' 1 (N/p.b)).map (fun i => dilate i p)),?_,?_⟩
  · rw [Nat.le_div_iff_mul_le hu,Nat.mul_comm]
    simpa only [List.length_flatMap,List.length_map,List.length_range',ProgressionTail.weight] using hw
  rintro q ⟨p,g,hp,hb,hs,hg,hd,rfl⟩
  exact List.mem_flatMap.mpr ⟨p,hl p hp hb hs,
    List.mem_map.mpr ⟨g,List.mem_range'_1.mpr ⟨hg,by omega⟩,rfl⟩⟩

/-- All dilates of the collisions with a short label together cost Oₜ(N).
The extra factor U measures the saving for heights at least U^(3t). -/
theorem short_label_dilations {t : Nat} (ht : 3 ≤ t) :
    ∃ C : Nat, ∀ U N : Nat, 0 < U →
      Count (fun q => ∃ p g, Good N p ∧ U^(3*t) ≤ p.b ∧ ProgressionTail.Short t p ∧
        0 < g ∧ g ≤ N/p.b ∧ dilate g p = q) (C*N/U) :=
  dilations_of_sum (ProgressionTail.summable ht)

private theorem linear_of_sum {P : Quad → Prop} {t k C : Nat}
    (hsum : ∃ C : Nat, ∀ U N : Nat, 0 < U → ∃ l : List Quad,
      (∀ w, Good N w → U^(3*t) ≤ w.b → P w → w ∈ l) ∧ U*ProgressionTail.weight N l ≤ C*N) (hk : 0 < k)
    (h : ∀ N, 0 < N → ∃ V : List Nat, V.Nodup ∧ (∀ a ∈ V, 1 ≤ a ∧ a ≤ N) ∧
      N ≤ V.length*k ∧ Count (fun q => Good N q ∧ QuadInside V q ∧
        ¬ P (Dilation.divide (Rotation.gcd q) q)) (C*N)) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧ A.length*k ≥ N := by
  obtain ⟨D,hD⟩ := dilations_of_sum hsum
  let r := Nat.sqrt (2*(C+D)*k)+1
  have hr : 0 < r := Nat.succ_pos _
  refine ⟨2*r*k,Nat.mul_pos (Nat.mul_pos (by decide) hr) hk,fun N hn => ?_⟩
  obtain ⟨V,hv,bv,ms,cs⟩ := h N hn
  have c := hD 1 N Nat.zero_lt_one
  rw [Nat.div_one] at c
  have count : Count (fun q => Good N q ∧ QuadInside V q) (C*N+D*N) := by
    apply (cs.union c).mono
    rintro q ⟨hq,hv⟩
    let d := Rotation.gcd q
    let p := Dilation.divide d q
    by_cases h : P p
    case neg => exact Or.inl ⟨hq,hv,h⟩
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hq.1)
    have he : Narrow.dil d p = q := Dilation.restore rfl
    have hl := (Dilation.dilate_iff hd N p).mp (by rw [he]; exact ⟨hq,rfl⟩)
    obtain ⟨ha,hc,hle,he',hb,eq⟩ := hl.1
    have hp : 0 < p.b := by omega
    have hd' := (Nat.le_div_iff_mul_le hd).mp hb
    exact Or.inr ⟨p,d,⟨ha,hc,hle,he',Nat.le_trans hb (Nat.div_le_self N d),eq⟩,
      by rw [Nat.one_pow]; exact hp,h,hd,(Nat.le_div_iff_mul_le hp).mpr
        (by rwa [Nat.mul_comm]),he⟩
  have room : 2*(C*N+D*N) ≤ r^2*V.length := by
    have h1 : 2*(C+D)*k ≤ r^2 := by rw [Nat.pow_two]; exact Nat.le_of_lt (Nat.lt_succ_sqrt _)
    have := Nat.mul_le_mul_right V.length h1
    have := Nat.mul_le_mul_left (2*(C+D)) ms
    grind
  obtain ⟨A,ha,hs,hh,le⟩ := cubeSidon_of_few_collisions r hr hv bv count room
  exact ⟨A,ha,fun a h => bv a (hs h),hh,Nat.le_trans ms
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right k le)⟩

/-- It suffices to find dense sets with O(N) collisions after ignoring
all dilates of primitive rows with a short label. -/
theorem erdos_1206_of_long_labels {t k C : Nat} (ht : 3 ≤ t) (hk : 0 < k)
    (h : ∀ N, 0 < N → ∃ V : List Nat, V.Nodup ∧ (∀ a ∈ V, 1 ≤ a ∧ a ≤ N) ∧
      N ≤ V.length*k ∧ Count (fun q => Good N q ∧ QuadInside V q ∧
        ¬ ProgressionTail.Short t (Dilation.divide (Rotation.gcd q) q)) (C*N)) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧ A.length*k ≥ N :=
  linear_of_sum (ProgressionTail.summable ht) hk h

/-- It suffices to retain O(N) collisions after discarding all dilates
of any primitive family with a power saving in its maximal-step label count.
The label sets may change from one height interval to the next. -/
theorem erdos_1206_of_sparse_labels {P : Quad → Prop} {t B k C : Nat}
    (ht : 3 ≤ t) (hs : ProgressionMaximal.Sparse t B P) (hk : 0 < k)
    (h : ∀ N, 0 < N → ∃ V : List Nat, V.Nodup ∧ (∀ a ∈ V, 1 ≤ a ∧ a ≤ N) ∧
      N ≤ V.length*k ∧ Count (fun q => Good N q ∧ QuadInside V q ∧
        ¬ P (Dilation.divide (Rotation.gcd q) q)) (C*N)) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧ A.length*k ≥ N :=
  linear_of_sum (ProgressionMaximal.summable ht hs) hk h

/-- Each discarded primitive collision needs a label in the sparse
cover at just one reduced step, which can vary with the collision. -/
theorem erdos_1206_of_sparse_steps {P : Quad → Prop} {t B k C : Nat}
    (ht : 3 ≤ t) (hs : ProgressionSparse.Sparse t B P) (hk : 0 < k)
    (h : ∀ N, 0 < N → ∃ V : List Nat, V.Nodup ∧ (∀ a ∈ V, 1 ≤ a ∧ a ≤ N) ∧
      N ≤ V.length*k ∧ Count (fun q => Good N q ∧ QuadInside V q ∧
        ¬ P (Dilation.divide (Rotation.gcd q) q)) (C*N)) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧ A.length*k ≥ N :=
  linear_of_sum (ProgressionSparse.summable ht hs) hk h

/-- A collision with a < c reduces to a primitive one with the same pattern of
colours, once the common factor is cancelled. -/
theorem primitive_dilate (f : Nat → Nat) (m : Nat)
    (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
    (B : Nat)
    {a b c d : Nat} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (hbB : b ≤ B)
    (he : a^3+b^3 = c^3+d^3)
    (hcol : f a % m = f b % m ∧ f c % m = f b % m ∧ f d % m = f b % m) :
    ∃ q g, Good B q ∧ PrimitiveQuad q ∧ Monochromatic (fun x => f x % m) q ∧
      0 < g ∧ g ≤ B/q.b ∧ dilate g q = ⟨a,b,c,d⟩ := by
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd (Nat.gcd a b) (Nat.gcd c d) := ⟨_, rfl⟩
  have hg : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := hgdef ▸ Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := hgdef ▸ Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgc : g ∣ c := hgdef ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgd : g ∣ d := hgdef ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨a', rfl⟩ := hga
  obtain ⟨b', rfl⟩ := hgb
  obtain ⟨c', rfl⟩ := hgc
  obtain ⟨d', rfl⟩ := hgd
  have ha' : 0 < a' := Nat.pos_of_mul_pos_left ha
  have hb' : 0 < b' := by have := Nat.lt_of_mul_lt_mul_left (Nat.lt_trans hac (Nat.lt_of_le_of_lt hcd hdb)); omega
  have hac' : a' < c' := Nat.lt_of_mul_lt_mul_left hac
  have hcd' : c' ≤ d' := Nat.le_of_mul_le_mul_left hcd hg
  have hdb' : d' < b' := Nat.lt_of_mul_lt_mul_left hdb
  have he' : a'^3+b'^3 = c'^3+d'^3 := by
    simp only [Nat.mul_pow, ← Nat.mul_add] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg) he
  have hgcd : Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1 := by
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left] at hgdef
    exact (Nat.eq_of_mul_eq_mul_left hg (by rw [Nat.mul_one]; exact hgdef)).symm
  have hc' : 0 < c' := by omega
  have hd' : 0 < d' := by omega
  rw [hf g a' hg ha', hf g b' hg hb', hf g c' hg hc', hf g d' hg hd'] at hcol
  have hbB' : b' ≤ B := Nat.le_trans (Nat.le_mul_of_pos_left b' hg) hbB
  exact ⟨⟨a',b',c',d'⟩,g,⟨ha',hac',hcd',hdb',hbB',he'⟩,hgcd,
    ⟨mod_cancel hcol.1,mod_cancel hcol.2.1,mod_cancel hcol.2.2⟩,hg,
    (Nat.le_div_iff_mul_le hb').mpr hbB,rfl⟩

private theorem primitive_reduction (f : Nat → Nat) (m : Nat)
    (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
    (B : Nat) (hprim : ∀ a b c d, 0 < a → a < c → c ≤ d → d < b → b ≤ B →
      a^3+b^3 = c^3+d^3 → Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
      ¬ (f a % m = f b % m ∧ f c % m = f b % m ∧ f d % m = f b % m))
    {a b c d : Nat} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (hbB : b ≤ B)
    (he : a^3+b^3 = c^3+d^3)
    (hcol : f a % m = f b % m ∧ f c % m = f b % m ∧ f d % m = f b % m) : False := by
  obtain ⟨q,_,⟨ha',hac',hcd',hdb',hbB',he'⟩,hp,hc,_⟩ :=
    primitive_dilate f m hf B ha hac hcd hdb hbB he hcol
  exact hprim q.a q.b q.c q.d ha' hac' hcd' hdb' hbB' he' hp hc

private theorem floor_rescale (M N b : Nat) (hn : N ≤ M) :
    M*(N/b) ≤ 2*N*(M/b) := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases h : M < b
  · rw [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hn h),Nat.mul_zero]
    omega
  have hl : 1 ≤ M/b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have he : M ≤ b*(2*(M/b)) := by
    have := Nat.mul_le_mul_left b (show M/b+1 ≤ 2*(M/b) by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    have := Nat.div_add_mod M b
    have := Nat.mod_lt M (show 0 < b by omega)
    omega
  have h1 := Nat.mul_le_mul_right (N/b) he
  have h2 := Nat.mul_le_mul_left (2*(M/b)) (Nat.mul_div_le N b)
  grind

private theorem sum_rescale (M N : Nat) (hn : N ≤ M) (l : List Quad) :
    M*(l.map fun q => N/q.b).sum ≤ 2*N*(l.map fun q => M/q.b).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (floor_rescale _ _ _ hn) ih

/-- Uniform weighted certificates on finite prefixes yield a single
colouring, additive modulo m, satisfying the same bound up to a factor 2.
In particular its exceptional primitive maxima have summable reciprocals. -/
theorem weighted_compactness (m C : Nat) (hm : 1 ≤ m)
    (h : ∀ N : Nat, N ≥ 1 → ∃ (f : Nat → Nat) (bad : List Quad),
      (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) ∧
      (∀ q, Good N q → PrimitiveQuad q → Monochromatic (fun x => f x % m) q → q ∈ bad) ∧
      (bad.map fun q => N/q.b).sum ≤ C*N) :
    ∃ g : Nat → Nat, (∀ x, g x < m) ∧
      (∀ x y, 0 < x → 0 < y → g (x*y) = (g x + g y) % m) ∧
      ∀ N : Nat, 1 ≤ N → ∃ bad : List Quad,
        (∀ q, Good N q → PrimitiveQuad q → Monochromatic g q → q ∈ bad) ∧
        (bad.map fun q => N/q.b).sum ≤ 2*C*N := by
  let f (n : Nat) := Classical.choose (h (n+1) (by omega))
  obtain ⟨g,hg,hmatch⟩ := Compact.diagonal m (fun n x => f n x % m)
    (fun n x => Nat.mod_lt _ hm)
  refine ⟨g,hg,?_,?_⟩
  · intro x y hx hy
    obtain ⟨n,_,he⟩ := hmatch (x+y+x*y) 0
    obtain ⟨_,hf,_,_⟩ := Classical.choose_spec (h (n+1) (by omega))
    rw [he x (by omega),he y (by omega),he (x*y) (by omega)]
    unfold f
    rw [hf x y hx hy]
    exact Nat.add_mod _ _ _
  · intro N hN
    obtain ⟨n,hn,he⟩ := hmatch N N
    obtain ⟨l,_,hl,hsize⟩ := Classical.choose_spec (h (n+1) (by omega))
    refine ⟨l,?_,?_⟩
    · intro q hq hp hc
      obtain ⟨ha,hac,hcd,hdb,hb,hcube⟩ := hq
      apply hl q ⟨ha,hac,hcd,hdb,by omega,hcube⟩ hp
      unfold Monochromatic at hc
      rw [he q.a (by omega),he q.b hb,he q.c (by omega),he q.d (by omega)] at hc
      exact hc
    · have h1 := sum_rescale (n+1) N (by omega) l
      have h2 := Nat.mul_le_mul_left (2*N) hsize
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
      exact Nat.le_trans h1 (Nat.le_trans h2 (by grind))

theorem count_of_weighted_cover (f : Nat → Nat) (m N : Nat)
    (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) (bad : List Quad)
    (hcover : ∀ q, Good N q → PrimitiveQuad q → Monochromatic (fun x => f x % m) q → q ∈ bad) :
    Count (fun q => Good N q ∧ Monochromatic (fun x => f x % m) q)
      (bad.map fun q => N/q.b).sum := by
  let l := bad.flatMap fun q => (List.range' 1 (N/q.b)).map (fun i => dilate i q)
  refine ⟨l, ?_, ?_⟩
  · simpa only [l,List.length_flatMap,List.length_map,List.length_range'] using (Nat.le_refl (bad.map fun q => N/q.b).sum)
  · rintro ⟨a,b,c,d⟩ ⟨⟨ha,hac,hcd,hdb,hb,he⟩,hcol⟩
    obtain ⟨q,g,hq,hp,hc,hg,hg',heq⟩ := primitive_dilate f m hf N ha hac hcd hdb hb he hcol
    exact List.mem_flatMap.mpr ⟨q,hcover q hq hp hc,
      List.mem_map.mpr ⟨g,List.mem_range'_1.mpr ⟨hg,by omega⟩,heq⟩⟩

/-- The same N works simultaneously for every colouring invariant under
multiplication by positive numbers congruent to 1 modulo D. The proof
gives k*16^k monochromatic collisions at N = constant(D)*16^(k+1). -/
theorem local_monochromatic_obstruction (D C : Nat) (hd : 0 < D) :
    ∃ N, 0 < N ∧ ∀ g, Local.Invariant D g →
      ¬ Count (fun q => Good N q ∧ Monochromatic g q) (C*N) := by
  let k := 16*C*Local.constant D+1
  refine ⟨Local.constant D * 16^(k+1),Nat.mul_pos (Local.constant_pos D) (Nat.pow_pos (by decide)),
    fun g hg hc => ?_⟩
  have he := (Local.lower hd hg k).le_count hc
  rw [Nat.pow_succ _ k] at he
  have : k ≤ 16*C*Local.constant D :=
    Nat.le_of_mul_le_mul_right (by grind) (Nat.pow_pos (n := k) (by decide : 0 < 16))
  unfold k at this
  omega

/-- In particular, even allowing f and the colour modulus to vary with
the prefix cannot work if they satisfy a common local invariance. -/
theorem local_weighted_obstruction (D C : Nat) (hd : 0 < D) :
    ∃ N, 0 < N ∧ ∀ (f : Nat → Nat) (m : Nat) (bad : List Quad),
      (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) →
      Local.Invariant D (fun x => f x % m) →
      (∀ q, Good N q → PrimitiveQuad q → Monochromatic (fun x => f x % m) q → q ∈ bad) →
      C*N < (bad.map fun q => N/q.b).sum := by
  obtain ⟨N,hN,hn⟩ := local_monochromatic_obstruction D C hd
  refine ⟨N,hN,fun f m bad hf hg hc => Nat.lt_of_not_ge fun h => ?_⟩
  exact hn _ hg ((count_of_weighted_cover f m N hf bad hc).le h)

/-- For an additive colouring, allow a list of exceptional primitive
collisions. Weight each by the number of its possible dilations. -/
theorem erdos_1206_of_weighted_exceptions (m C : Nat) (hm : 1 ≤ m)
    (h : ∀ N : Nat, N ≥ 1 → ∃ (f : Nat → Nat) (bad : List Quad),
      (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) ∧
      (∀ q, Good N q → PrimitiveQuad q → Monochromatic (fun x => f x % m) q → q ∈ bad) ∧
      (bad.map fun q => N/q.b).sum ≤ C*N) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat,
        A.Nodup ∧
        (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧
        A.length * k ≥ N := by
  apply erdos_1206_of_few_monochromatic m C hm
  intro N hn
  obtain ⟨f,bad,hf,hcover,hsize⟩ := h N hn
  exact ⟨fun x => f x % m,fun x => Nat.mod_lt _ hm,
    (count_of_weighted_cover f m N hf bad hcover).le hsize⟩

/-- For a completely additive `f`, each residue class of `f` mod `m` is cube-Sidon
on `[1,N]` as soon as no primitive collision up to `N` is monochromatic.
Dilations `i*(a,c,d,b)` shift all four colours by `f i`, so they need no
separate treatment. -/
theorem cubeSidon_class_of_additive (f : Nat → Nat) (m j N : Nat)
    (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hprim : ∀ a b c d, 0 < a → a < c → c ≤ d → d < b → b ≤ N →
      a^3+b^3 = c^3+d^3 → Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
      ¬ (f a % m = f b % m ∧ f c % m = f b % m ∧ f d % m = f b % m)) :
    IsCubeSidon ((List.range' 1 N).filter fun x => f x % m = j) := by
  have mem : ∀ x, x ∈ (List.range' 1 N).filter (fun x => f x % m = j) →
      1 ≤ x ∧ x ≤ N ∧ f x % m = j := by
    intro x hx
    have h1 := List.mem_range'_1.mp (List.mem_filter.mp hx).1
    have h2 := of_decide_eq_true (List.mem_filter.mp hx).2
    exact ⟨h1.1, by omega, h2⟩
  apply cubeSidon_of_avoids_collisions (N := N) (fun x hx => ⟨(mem x hx).1,(mem x hx).2.1⟩)
  rintro q ⟨ha,hac,hcd,hdb,hb,he⟩ ⟨ha',hb',hc',hd'⟩
  apply primitive_reduction f m hf N hprim ha hac hcd hdb hb he
  exact ⟨(mem _ ha').2.2.trans (mem _ hb').2.2.symm,
         (mem _ hc').2.2.trans (mem _ hb').2.2.symm,
         (mem _ hd').2.2.trans (mem _ hb').2.2.symm⟩

/-- Sufficient condition for Erdős #1206: a fixed modulus `m` and, for each `N`,
a completely additive `f` (determined by its values on primes) with no
`f`-monochromatic primitive collision `a^3+b^3=c^3+d^3` up to `N`. -/
theorem erdos_1206_of_additive_colourings (m : Nat) (hm : 1 ≤ m)
    (h : ∀ N : Nat, N ≥ 1 → ∃ f : Nat → Nat, (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) ∧
      ∀ a b c d, 0 < a → a < c → c ≤ d → d < b → b ≤ N →
        a^3+b^3 = c^3+d^3 → Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
        ¬ (f a % m = f b % m ∧ f c % m = f b % m ∧ f d % m = f b % m)) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat,
        A.Nodup ∧
        (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧
        A.length * k ≥ N := by
  apply erdos_1206_of_colourings m hm
  intro N hN
  obtain ⟨f, hf, hp⟩ := h N hN
  exact ⟨fun x => f x % m, fun x => Nat.mod_lt _ (by omega),
    fun j => cubeSidon_class_of_additive f m j N hf hp⟩

/-- The zero-exception additive hypothesis at modulus `m` passes to every multiple
`m'` of `m` (a collision monochromatic mod `m'` is monochromatic mod `m`) and to
every smaller height. So exact feasibility cutoffs are monotone under divisibility:
the mod-3 failure at 6735 also kills moduli dividing 3, and any success mod `m`
up to `N` is a success mod `k*m`. -/
theorem additive_hyp_of_dvd (f : Nat → Nat) {m m' N N' : Nat} (hdvd : m ∣ m') (hN : N' ≤ N)
    (h : ∀ a b c d, 0 < a → a < c → c ≤ d → d < b → b ≤ N →
      a^3+b^3 = c^3+d^3 → Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
      ¬ (f a % m = f b % m ∧ f c % m = f b % m ∧ f d % m = f b % m)) :
    ∀ a b c d, 0 < a → a < c → c ≤ d → d < b → b ≤ N' →
      a^3+b^3 = c^3+d^3 → Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
      ¬ (f a % m' = f b % m' ∧ f c % m' = f b % m' ∧ f d % m' = f b % m') := by
  intro a b c d ha hac hcd hdb hb he hg ⟨h1,h2,h3⟩
  have r (x y : Nat) (hxy : x % m' = y % m') : x % m = y % m := by
    rw [← Nat.mod_mod_of_dvd x hdvd, ← Nat.mod_mod_of_dvd y hdvd, hxy]
  exact h a b c d ha hac hcd hdb (by omega) he hg ⟨r _ _ h1, r _ _ h2, r _ _ h3⟩

/-- Product of two additive colourings. If every primitive collision up to `N`
is non-monochromatic for `f₁` mod `m₁` or for `f₂` mod `m₂`, then every joint
class `{x : f₁ x ≡ j₁ (m₁), f₂ x ≡ j₂ (m₂)}` is cube-Sidon, giving `m₁*m₂`
classes. This is strictly weaker than asking either colouring alone to succeed
(e.g. mod 2 alone dies at 527 and mod 3 alone at 6735). -/
theorem cubeSidon_class_of_two_additive (f₁ f₂ : Nat → Nat) (m₁ m₂ j₁ j₂ N : Nat)
    (hf₁ : ∀ x y, 0 < x → 0 < y → f₁ (x*y) = f₁ x + f₁ y)
    (hf₂ : ∀ x y, 0 < x → 0 < y → f₂ (x*y) = f₂ x + f₂ y)
    (hprim : ∀ a b c d, 0 < a → a < c → c ≤ d → d < b → b ≤ N →
      a^3+b^3 = c^3+d^3 → Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
      ¬ ((f₁ a % m₁ = f₁ b % m₁ ∧ f₁ c % m₁ = f₁ b % m₁ ∧ f₁ d % m₁ = f₁ b % m₁) ∧
         (f₂ a % m₂ = f₂ b % m₂ ∧ f₂ c % m₂ = f₂ b % m₂ ∧ f₂ d % m₂ = f₂ b % m₂))) :
    IsCubeSidon ((List.range' 1 N).filter fun x => f₁ x % m₁ = j₁ ∧ f₂ x % m₂ = j₂) := by
  have mem : ∀ x, x ∈ (List.range' 1 N).filter (fun x => f₁ x % m₁ = j₁ ∧ f₂ x % m₂ = j₂) →
      1 ≤ x ∧ x ≤ N ∧ f₁ x % m₁ = j₁ ∧ f₂ x % m₂ = j₂ := by
    intro x hx
    have h1 := List.mem_range'_1.mp (List.mem_filter.mp hx).1
    have h2 := of_decide_eq_true (List.mem_filter.mp hx).2
    exact ⟨h1.1, by omega, h2⟩
  apply cubeSidon_of_avoids_collisions (N := N) (fun x hx => ⟨(mem x hx).1,(mem x hx).2.1⟩)
  rintro ⟨a,b,c,d⟩ ⟨ha,hac,hcd,hdb,hb,he⟩ ⟨ha',hb',hc',hd'⟩
  dsimp only at ha hac hcd hdb hb he ha' hb' hc' hd'
  have hA := mem _ ha'; have hB := mem _ hb'; have hC := mem _ hc'; have hD := mem _ hd'
  obtain ⟨q,g,⟨qa,qac,qcd,qdb,qb,qe⟩,hp,_,hg,_,hdil⟩ :=
    primitive_dilate f₁ m₁ hf₁ N ha hac hcd hdb hb he
      ⟨hA.2.2.1.trans hB.2.2.1.symm, hC.2.2.1.trans hB.2.2.1.symm,
        hD.2.2.1.trans hB.2.2.1.symm⟩
  simp only [dilate, Quad.mk.injEq] at hdil
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hdil
  have qc : 0 < q.c := by omega
  have qd : 0 < q.d := by omega
  have qbp : 0 < q.b := by omega
  rw [hf₁ g _ hg qa, hf₂ g _ hg qa] at hA
  rw [hf₁ g _ hg qbp, hf₂ g _ hg qbp] at hB
  rw [hf₁ g _ hg qc, hf₂ g _ hg qc] at hC
  rw [hf₁ g _ hg qd, hf₂ g _ hg qd] at hD
  exact hprim q.a q.b q.c q.d qa qac qcd qdb qb qe hp
    ⟨⟨mod_cancel (hA.2.2.1.trans hB.2.2.1.symm), mod_cancel (hC.2.2.1.trans hB.2.2.1.symm),
      mod_cancel (hD.2.2.1.trans hB.2.2.1.symm)⟩,
     ⟨mod_cancel (hA.2.2.2.trans hB.2.2.2.symm), mod_cancel (hC.2.2.2.trans hB.2.2.2.symm),
      mod_cancel (hD.2.2.2.trans hB.2.2.2.symm)⟩⟩

/-- Conditional form of Erdős #1206 from pairs of additive colourings with fixed
moduli: it suffices that for each `N` no primitive collision up to `N` is
monochromatic for both `f₁ mod m₁` and `f₂ mod m₂`. -/
theorem erdos_1206_of_two_additive (m₁ m₂ : Nat) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂)
    (h : ∀ N : Nat, N ≥ 1 → ∃ f₁ f₂ : Nat → Nat,
      (∀ x y, 0 < x → 0 < y → f₁ (x*y) = f₁ x + f₁ y) ∧
      (∀ x y, 0 < x → 0 < y → f₂ (x*y) = f₂ x + f₂ y) ∧
      ∀ a b c d, 0 < a → a < c → c ≤ d → d < b → b ≤ N →
        a^3+b^3 = c^3+d^3 → Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 →
        ¬ ((f₁ a % m₁ = f₁ b % m₁ ∧ f₁ c % m₁ = f₁ b % m₁ ∧ f₁ d % m₁ = f₁ b % m₁) ∧
           (f₂ a % m₂ = f₂ b % m₂ ∧ f₂ c % m₂ = f₂ b % m₂ ∧ f₂ d % m₂ = f₂ b % m₂))) :
    ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat,
        A.Nodup ∧
        (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧
        A.length * k ≥ N := by
  apply erdos_1206_of_colourings (m₁*m₂) (Nat.mul_le_mul h₁ h₂)
  intro N hN
  obtain ⟨f₁,f₂,hf₁,hf₂,hp⟩ := h N hN
  refine ⟨fun x => f₁ x % m₁ + m₁*(f₂ x % m₂), fun x => ?_, fun j => ?_⟩
  · show f₁ x % m₁ + m₁*(f₂ x % m₂) < m₁*m₂
    have := Nat.mod_lt (f₁ x) (show 0 < m₁ by omega)
    have := Nat.mod_lt (f₂ x) (show 0 < m₂ by omega)
    have hle : m₁*(f₂ x % m₂ + 1) ≤ m₁*m₂ := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  · apply (cubeSidon_class_of_two_additive f₁ f₂ m₁ m₂ (j % m₁) (j / m₁) N hf₁ hf₂ hp).subset
    intro x hx
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hx
    have hc : f₁ x % m₁ + m₁*(f₂ x % m₂) = j := of_decide_eq_true hc
    have hm : 0 < m₁ := by omega
    have hl := Nat.mod_lt (f₁ x) hm
    refine List.mem_filter.mpr ⟨hr, decide_eq_true ⟨?_, ?_⟩⟩
    · rw [← hc, Nat.add_mul_mod_self_left, Nat.mod_mod]
    · rw [← hc, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The additive reduction cannot work with two colours beyond N = 526. -/
theorem additive_two_obstruction (f : Nat → Nat)
    (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) (N : Nat) (hn : 527 ≤ N) :
    ∃ j, j < 2 ∧ ¬ IsCubeSidon ((List.range' 1 N).filter fun x => f x % 2 = j) := by
  obtain ⟨a,b,c,d,ha,hac,hcd,hdb,hb,he,_,h1,h2,h3⟩ := Parity.obstruction f hf
  let A := (List.range' 1 N).filter fun x => f x % 2 = f b % 2
  have mem (x : Nat) (hl : 1 ≤ x) (hu : x ≤ N) (hx : f x % 2 = f b % 2) : x ∈ A :=
    List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl,by omega⟩,decide_eq_true hx⟩
  refine ⟨f b % 2, Nat.mod_lt _ (by decide), ?_⟩
  intro h
  exact h.no_crossing (mem a ha (by omega) h1) (mem b (by omega) (by omega) rfl)
    (mem c (by omega) (by omega) h2) (mem d (by omega) (by omega) h3)
    (by omega) hac (by omega) he

/-- Dilating the monochromatic collision by its smallest base also obstructs
using just the even class. The dilation need not stay in [1,527]. -/
theorem additive_even_obstruction (f : Nat → Nat)
    (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) (N : Nat) (hn : 527^2 ≤ N) :
    ¬ IsCubeSidon ((List.range' 1 N).filter fun x => f x % 2 = 0) := by
  obtain ⟨a,b,c,d,ha,hac,hcd,hdb,hb,he,_,h1,h2,h3⟩ := Parity.obstruction f hf
  let A := (List.range' 1 N).filter fun x => f x % 2 = 0
  have mem (x : Nat) (hl : 0 < x) (hu : x ≤ 527) (hx : f x % 2 = f b % 2) : a*x ∈ A := by
    have := Nat.mul_le_mul (show a ≤ 527 by omega) hu
    refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨Nat.mul_pos ha hl,by omega⟩,?_⟩
    exact decide_eq_true (by rw [hf a x ha hl]; omega)
  intro h
  apply h.no_crossing (mem a ha (by omega) h1) (mem b (by omega) hb rfl)
    (mem c (by omega) (by omega) h2) (mem d (by omega) (by omega) h3)
    (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_left hac ha)
    (Nat.mul_lt_mul_of_pos_left (by omega) ha)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.mul_add, ← Nat.mul_add, he]

/-- Core of the conditional infinite deduction: for completely additive `f`, a
residue class restricted to integers divisible by no listed "bad maximum" is
cube-Sidon, provided every monochromatic primitive collision up to `N` has its
maximum in the list. A non-primitive collision `g*q` has maximum `g*q.b`,
which is divisible by `q.b`, so it is excluded by the freeness filter. -/
theorem cubeSidon_free_class (f : Nat → Nat) (m j N : Nat) (B : List Nat)
    (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hB : ∀ q, Good N q → PrimitiveQuad q → Monochromatic (fun x => f x % m) q → q.b ∈ B) :
    IsCubeSidon ((List.range' 1 N).filter fun x => f x % m = j ∧ ∀ b ∈ B, ¬ b ∣ x) := by
  have mem : ∀ x, x ∈ (List.range' 1 N).filter (fun x => f x % m = j ∧ ∀ b ∈ B, ¬ b ∣ x) →
      1 ≤ x ∧ x ≤ N ∧ f x % m = j ∧ ∀ b ∈ B, ¬ b ∣ x := by
    intro x hx
    have h1 := List.mem_range'_1.mp (List.mem_filter.mp hx).1
    have h2 := of_decide_eq_true (List.mem_filter.mp hx).2
    exact ⟨h1.1, by omega, h2⟩
  apply cubeSidon_of_avoids_collisions (N := N) (fun x hx => ⟨(mem x hx).1,(mem x hx).2.1⟩)
  rintro ⟨a,b,c,d⟩ ⟨ha,hac,hcd,hdb,hb,he⟩ ⟨ha',hb',hc',hd'⟩
  have hcol : f a % m = f b % m ∧ f c % m = f b % m ∧ f d % m = f b % m :=
    ⟨(mem _ ha').2.2.1.trans (mem _ hb').2.2.1.symm,
     (mem _ hc').2.2.1.trans (mem _ hb').2.2.1.symm,
     (mem _ hd').2.2.1.trans (mem _ hb').2.2.1.symm⟩
  obtain ⟨q,g,hq,hp,hc,_,_,heq⟩ := primitive_dilate f m hf N ha hac hcd hdb hb he hcol
  have hbq : b = g * q.b := by
    have := congrArg Quad.b heq
    simpa [dilate] using this.symm
  exact (mem _ hb').2.2.2 q.b (hB q hq hp hc) ⟨g, by rw [hbq, Nat.mul_comm]⟩

/-- Divisors of free integers are free. -/
theorem free_of_dvd {B : List Nat} {x y : Nat} (hy : ∀ b ∈ B, ¬ b ∣ y) (hxy : x ∣ y) :
    ∀ b ∈ B, ¬ b ∣ x :=
  fun b hb hbx => hy b hb (Nat.dvd_trans hbx hxy)

/-- Translation step of the conditional density argument. If the colour set of
the divisors of `L` is invariant under adding `f n` mod `m`, then some divisor
`d` of `L` puts `d*n` in the zero class. -/
theorem zero_class_shift (f : Nat → Nat) (m L n : Nat) (hm : 0 < m) (hL : 0 < L) (hn : 0 < n)
    (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hinv : ∀ d, d ∣ L → ∃ e, e ∣ L ∧ f e % m = (f d + f n) % m) :
    ∃ d, d ∣ L ∧ 0 < d ∧ f (d*n) % m = 0 := by
  have h1 : f 1 = 0 := by have := hf 1 1 (by decide) (by decide); simp at this; omega
  have step : ∀ k, ∃ d, d ∣ L ∧ f d % m = (k * f n) % m := by
    intro k
    induction k with
    | zero => exact ⟨1, Nat.one_dvd L, by simp [h1]⟩
    | succ k ih =>
      obtain ⟨d,hd,hk⟩ := ih
      obtain ⟨e,he,hfe⟩ := hinv d hd
      refine ⟨e, he, ?_⟩
      rw [hfe, Nat.succ_mul, Nat.add_mod, hk, ← Nat.add_mod]
  obtain ⟨d,hd,hk⟩ := step (m-1)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hL
  refine ⟨d, hd, hd0, ?_⟩
  rw [hf d n hd0 hn, Nat.add_mod, hk, ← Nat.add_mod, ← Nat.succ_mul,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hm, Nat.mul_mod_right]

/-! ## A single set of positive lower density under the weighted hypothesis -/

/-- It suffices that each monochromatic primitive edge has *some* endpoint
divisible by a member of B. The budget counts those forbidden divisors
once, even when they exclude many edges. -/
theorem cubeSidon_dense_of_blockers {m C : Nat} {g : Nat → Nat} {B : Nat → Prop}
    (hm : 0 < m) (hg : ∀ i, g i < m)
    (hadd : ∀ x y, 0 < x → 0 < y → g (x*y) = (g x + g y) % m)
    (hb : ∀ b, B b → 1 < b) (h : Density.Budget B C)
    (block : ∀ q, Good q.b q → PrimitiveQuad q → Monochromatic g q →
      Density.Free B q.a → Density.Free B q.b → Density.Free B q.c → Density.Free B q.d → False) :
    let P := fun x => Density.Free B x ∧ g x = 0
    Density.Dense P ∧ ∀ N, IsCubeSidon (Density.points P N) := by
  refine ⟨Density.zero_dense hm hg hadd hb h,fun N => ?_⟩
  apply cubeSidon_of_avoids_collisions (N := N)
    (fun _ hx => ⟨(Density.mem.mp hx).1,(Density.mem.mp hx).2.1⟩)
  rintro ⟨a,b,c,d⟩ ⟨ha,hac,hcd,hdb,hb,he⟩ ⟨ha',hb',hc',hd'⟩
  obtain ⟨q,t,⟨qa,qac,qcd,qdb,_,qe⟩,hp,_,ht,_,heq⟩ :=
    primitive_dilate (fun _ => 0) 1 (by simp) N ha hac hcd hdb hb he ⟨rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Quad.mk.inj heq
  have lift (x : Nat) (hx : 0 < x) (hi : Density.Free B (t*x) ∧ g (t*x) = 0) :
      Density.Free B x ∧ (g t + g x) % m = 0 :=
    ⟨Density.free_dvd hi.1 (Nat.dvd_mul_left x t),(hadd t x ht hx).symm.trans hi.2⟩
  obtain ⟨fa,ca⟩ := lift q.a qa (Density.mem.mp ha').2.2
  obtain ⟨fb,cb⟩ := lift q.b (by omega) (Density.mem.mp hb').2.2
  obtain ⟨fc,cc⟩ := lift q.c (by omega) (Density.mem.mp hc').2.2
  obtain ⟨fd,cd⟩ := lift q.d (by omega) (Density.mem.mp hd').2.2
  have same (x : Nat) (hx : (g t + g x) % m = 0) : g x = g q.b := by
    simpa only [Nat.mod_eq_of_lt (hg x),Nat.mod_eq_of_lt (hg q.b)] using
      mod_cancel (hx.trans cb.symm)
  exact block q ⟨qa,qac,qcd,qdb,Nat.le_refl _,qe⟩ hp
    ⟨same _ ca,same _ cc,same _ cd⟩ fa fb fc fd

/-- Under exactly the finite weighted hypothesis, one predicate on positive
integers works for all prefixes. Its lower density is strictly positive.
No convergence of its density is asserted. -/
theorem cubeSidon_infinite_of_weighted_exceptions (m C : Nat) (hm : 1 ≤ m)
    (h : ∀ N : Nat, N ≥ 1 → ∃ (f : Nat → Nat) (bad : List Quad),
      (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) ∧
      (∀ q, Good N q → PrimitiveQuad q → Monochromatic (fun x => f x % m) q → q ∈ bad) ∧
      (bad.map fun q => N/q.b).sum ≤ C*N) :
    ∃ P : Nat → Prop, Density.Dense P ∧ ∀ N, IsCubeSidon (Density.points P N) := by
  obtain ⟨g,hg,hadd,hg'⟩ := weighted_compactness m C hm h
  let B (b : Nat) := ∃ q, Good b q ∧ q.b = b ∧ PrimitiveQuad q ∧ Monochromatic g q
  have hb (b : Nat) (h : B b) : 1 < b := by
    obtain ⟨q,⟨ha,hac,hcd,hdb,hle,_⟩,_⟩ := h
    omega
  have hbudget : Density.Budget B (2*C) := by
    intro N hN
    obtain ⟨l,hl,hw⟩ := hg' N hN
    refine ⟨l.map Quad.b,?_,by simpa only [Density.weight,List.map_map,Function.comp_def] using hw⟩
    rintro b ⟨q,⟨ha,hac,hcd,hdb,_,he⟩,rfl,hp,hc⟩ hle
    exact List.mem_map.mpr ⟨q,hl q ⟨ha,hac,hcd,hdb,hle,he⟩ hp hc,rfl⟩
  exact ⟨_,cubeSidon_dense_of_blockers hm hg hadd hb hbudget
    (fun q hq hp hc _ hf _ _ => hf q.b ⟨q,hq,rfl,hp,hc⟩ (Nat.dvd_refl _))⟩

/-! ## Finite colourings on divisor-closed sets -/

/-- Equality of colours is preserved and reflected by common dilation
wherever both products lie in the prefix. This includes any finite
product of additive colourings, with no restriction on the number of
factors. Only the induced equivalence relation is used. -/
def CancelsOn (g : Nat → Nat) (N : Nat) :=
  ∀ t x y, 0 < t → 0 < x → 0 < y → t*x ≤ N → t*y ≤ N →
    (g (t*x) = g (t*y) ↔ g x = g y)

def NoPrimitive (g : Nat → Nat) (P : Nat → Prop) (N : Nat) :=
  ∀ q, Good N q → PrimitiveQuad q → Monochromatic g q →
    P q.a → P q.b → P q.c → P q.d → False

/-- Only the primitive collisions inside the allowed set need be tested. -/
theorem cubeSidon_divisor_class {N : Nat} {g : Nat → Nat} {P : Nat → Prop}
    (hc : CancelsOn g N) (hd : Representative.Closed P) (h : NoPrimitive g P N)
    (j : Nat) : IsCubeSidon (Density.points (fun x => P x ∧ g x = j) N) := by
  apply cubeSidon_of_avoids_collisions (N := N)
    (fun _ hx => ⟨(Density.mem.mp hx).1,(Density.mem.mp hx).2.1⟩)
  rintro ⟨a,b,c,d⟩ ⟨ha,hac,hcd,hdb,hb,he⟩ ⟨ha',hb',hc',hd'⟩
  obtain ⟨q,t,hq,hp,_,ht,_,heq⟩ :=
    primitive_dilate (fun _ => 0) 1 (by simp) N ha hac hcd hdb hb he ⟨rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Quad.mk.inj heq
  have lift (x : Nat) (hx : t*x ∈ Density.points (fun i => P i ∧ g i = j) N) :
      P x ∧ g x = g q.b := by
    obtain ⟨hpos,hle,hpx,hgx⟩ := Density.mem.mp hx
    obtain ⟨hpos',hle',_,hgb⟩ := Density.mem.mp hb'
    exact ⟨hd _ _ hpos hpx (Nat.dvd_mul_left _ _),
      (hc t x q.b ht (Nat.pos_of_mul_pos_left hpos) (Nat.pos_of_mul_pos_left hpos')
        hle hle').mp (hgx.trans hgb.symm)⟩
  exact h q hq hp ⟨(lift _ ha').2,(lift _ hc').2,(lift _ hd').2⟩
    (lift _ ha').1 (lift _ hb').1 (lift _ hc').1 (lift _ hd').1

/-- For the finite problem alone, a density guarantee at the terminal
height suffices, with a factor m for the number of colours. -/
theorem erdos_1206_of_divisor_colours (m k : Nat) (hm : 0 < m) (hk : 0 < k)
    (h : ∀ N, 0 < N → ∃ g P, (∀ i, g i < m) ∧ CancelsOn g N ∧ Representative.Closed P ∧
      N ≤ k*(Density.points P N).length ∧ NoPrimitive g P N) :
    ∃ K : Nat, K ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧ A.length * K ≥ N := by
  refine ⟨m*k,Nat.mul_pos hm hk,fun N hn => ?_⟩
  obtain ⟨g,P,hg,hc,hd,hsize,hp⟩ := h N hn
  obtain ⟨j,_,hj⟩ := pigeonhole_class g (Density.points P N) m hm (fun x _ => hg x)
  let A := (Density.points P N).filter fun x => g x = j
  have hs : A ⊆ Density.points (fun x => P x ∧ g x = j) N := by
    intro x hx
    obtain ⟨hx,he⟩ := List.mem_filter.mp hx
    obtain ⟨hx,hle,hpx⟩ := Density.mem.mp hx
    exact Density.mem.mpr ⟨hx,hle,hpx,of_decide_eq_true he⟩
  refine ⟨A,List.Nodup.sublist List.filter_sublist (Density.nodup _ _),?_,
    (cubeSidon_divisor_class hc hd hp j).subset hs,?_⟩
  · intro x hx
    exact ⟨(Density.mem.mp (hs hx)).1,(Density.mem.mp (hs hx)).2.1⟩
  · have h1 := Nat.le_trans hsize (Nat.mul_le_mul_left k hj)
    rw [Nat.mul_comm k,Nat.mul_assoc] at h1
    exact h1

/-- The survivor set must meet a density bound on each smaller prefix.
No restriction is placed on the reciprocal sum of the excluded divisors. -/
def DivisorCertificate (m k N : Nat) (g : Nat → Nat) (P : Nat → Prop) :=
  (∀ i, g i < m) ∧ CancelsOn g N ∧ Representative.Closed P ∧
  (∀ n ≤ N, n ≤ k*(Density.points P n).length) ∧ NoPrimitive g P N

-- Separate the compactness argument from the particular prefix condition.
private theorem divisor_limit (m : Nat) (D : Nat → (Nat → Prop) → Prop)
    (h : ∀ N, ∃ g P, (∀ i, g i < m) ∧ CancelsOn g N ∧ Representative.Closed P ∧
      D N P ∧ NoPrimitive g P N) :
    ∃ g P, (∀ i, g i < m) ∧ Representative.Cancels g ∧ Representative.Closed P ∧
      (∀ N, NoPrimitive g P N) ∧
      ∀ n, ∃ N S, n ≤ N ∧ Representative.Closed S ∧ D N S ∧ ∀ x ≤ n, P x ↔ S x := by
  open Classical in
    let F (N : Nat) := Classical.choose (h N)
    let S (N : Nat) := Classical.choose (Classical.choose_spec (h N))
    have valid (N : Nat) : (∀ i, F N i < m) ∧ CancelsOn (F N) N ∧
        Representative.Closed (S N) ∧ D N (S N) ∧ NoPrimitive (F N) (S N) N :=
      Classical.choose_spec (Classical.choose_spec (h N))
    let encode (N x : Nat) := if S N x then m+F N x else F N x
    have hbound (N x : Nat) : encode N x < 2*m := by
      have := (valid N).1 x
      unfold encode
      split <;> omega
    obtain ⟨u,hu,hu'⟩ := Compact.diagonal _ encode hbound
    let g (x : Nat) := u x % m
    let P (x : Nat) := m ≤ u x
    have hg (x : Nat) : g x < m := Nat.mod_lt _ (by have := hu x; omega)
    have agree (N : Nat) : ∃ M, N ≤ M ∧ ∀ x ≤ N, g x = F M x ∧ (P x ↔ S M x) := by
      obtain ⟨M,hle,he⟩ := hu' N N
      refine ⟨M,hle,fun x hx => ?_⟩
      have hlt := (valid M).1 x
      unfold g P
      rw [he x hx]
      by_cases hs : S M x
      · simp [encode,hs,Nat.add_mod_left,Nat.mod_eq_of_lt hlt]
      · simp [encode,hs,Nat.mod_eq_of_lt hlt,Nat.not_le_of_lt hlt]
    have hc : Representative.Cancels g := by
      intro t x y ht hx hy
      obtain ⟨M,hle,he⟩ := agree (x+y+t*x+t*y)
      rw [(he (t*x) (by omega)).1,(he (t*y) (by omega)).1,
        (he x (by omega)).1,(he y (by omega)).1]
      exact (valid M).2.1 _ _ _ ht hx hy (by omega) (by omega)
    have hd : Representative.Closed P := by
      intro n d hn hp hdiv
      obtain ⟨M,_,he⟩ := agree n
      exact (he d (Nat.le_of_dvd hn hdiv)).2.mpr ((valid M).2.2.1 n d hn
        ((he n (Nat.le_refl _)).2.mp hp) hdiv)
    refine ⟨g,P,hg,hc,hd,?_,fun n => ?_⟩
    · intro N
      rintro q ⟨ha,hac,hcd,hdb,hb,hcube⟩ hprim hmono h1 h2 h3 h4
      obtain ⟨M,hle,he⟩ := agree N
      apply (valid M).2.2.2.2 q ⟨ha,hac,hcd,hdb,by omega,hcube⟩ hprim _
        ((he _ (by omega)).2.mp h1) ((he _ hb).2.mp h2)
        ((he _ (by omega)).2.mp h3) ((he _ (by omega)).2.mp h4)
      unfold Monochromatic at hmono
      rw [(he q.a (by omega)).1,(he q.b hb).1,(he q.c (by omega)).1,(he q.d (by omega)).1] at hmono
      exact hmono
    · obtain ⟨M,hle,he⟩ := agree n
      exact ⟨M,S M,hle,(valid M).2.2.1,(valid M).2.2.2.1,fun x hx => (he x hx).2⟩

/-- A single infinite set of positive lower density follows from finite
certificates. Colourings and survivor sets may both vary with N. -/
theorem cubeSidon_infinite_of_divisor_colours (m k : Nat) (hk : 0 < k)
    (h : ∀ N, ∃ g P, DivisorCertificate m k N g P) :
    ∃ R : Nat → Prop, Density.Dense R ∧ ∀ N, IsCubeSidon (Density.points R N) := by
  obtain ⟨g,P,hg,hc,hd,hn,agree⟩ :=
    divisor_limit m (fun N S => ∀ n ≤ N, n ≤ k*(Density.points S n).length) h
  have hp : Density.Dense P := by
    refine ⟨k,hk,fun n => ?_⟩
    obtain ⟨M,S,hle,_,hs,he⟩ := agree n
    have hu : Density.points S n ⊆ Density.points P n := by
      intro x hx
      obtain ⟨hx,hb,hp⟩ := Density.mem.mp hx
      exact Density.mem.mpr ⟨hx,hb,(he _ hb).mpr hp⟩
    exact Nat.le_trans (hs n hle)
      (Nat.mul_le_mul_left _ ((Density.nodup _ _).length_le_of_subset hu))
  exact ⟨_,Representative.dense hg hc hp hd,fun N =>
    cubeSidon_divisor_class (fun _ _ _ ht hx hy _ _ => hc _ _ _ ht hx hy) hd (hn N) (g 1)⟩

-- Compactness with an auxiliary condition on the terminal sets.
private theorem terminal_limit (m k : Nat) (D : Nat → (Nat → Prop) → Prop)
    (h : ∀ N, ∃ g P, (∀ i, g i < m) ∧ CancelsOn g N ∧ Representative.Closed P ∧
      (N ≤ k*(Density.points P N).length ∧ D N P) ∧ NoPrimitive g P N) :
    ∃ g P, (∀ i, g i < m) ∧ Representative.Cancels g ∧ Representative.Closed P ∧
      (∀ N, NoPrimitive g P N) ∧
      (∀ r, Density.Budget (fun d => 1 < d ∧ Rough.LargeFactors r d ∧ ¬ P d)
        (Rough.cost (4*k) r)) ∧
      ∀ n, ∃ N S, n ≤ N ∧ D N S ∧ ∀ x ≤ n, P x ↔ S x := by
  obtain ⟨g,P,hg,hc,hd,hn,agree⟩ :=
    divisor_limit m (fun N S => N ≤ k*(Density.points S N).length ∧ D N S) h
  refine ⟨g,P,hg,hc,hd,hn,?_,fun n => ?_⟩
  · intro r X _
    let B (d : Nat) := 1 < d ∧ Rough.LargeFactors r d ∧ ¬ P d
    let l := Density.points B X
    have facts (d : Nat) (hd : d ∈ l) : d ≤ X ∧ B d := (Density.mem.mp hd).2
    have pos (i : Nat) : 0 < Group.fact i := by
      induction i with
      | zero => exact Nat.zero_lt_one
      | succ i ih => exact Nat.mul_pos (Nat.succ_pos _) ih
    obtain ⟨N,S,hle,hS,⟨hs,_⟩,he⟩ := agree (X+Group.fact X)
    refine ⟨l,fun d hb hle => Density.mem.mpr ⟨by have := hb.1; omega,hle,hb⟩,?_⟩
    refine Rough.terminal l (Density.nodup _ _) (fun d h =>
      ⟨(facts d h).2.1,(facts d h).2.2.1⟩) (pos X) (by omega)
      (fun d h => Group.dvd_factorial (by have := (facts d h).2.1; omega) (facts d h).1)
      ?_ hs X
    intro x hx _ hxS d hdl hdiv
    exact (facts d hdl).2.2.2 ((he d (by have := (facts d hdl).1; omega)).mpr
      (hS _ _ hx hxS hdiv))
  · obtain ⟨N,S,hle,_,⟨_,hs⟩,he⟩ := agree n
    exact ⟨N,S,hle,hs,he⟩

/-- A necessary condition even for the finite divisor-colour route with
only terminal densities. One limiting pair works for every fixed r.
The set P need not inherit a positive lower density from these hypotheses. -/
theorem terminal_divisor_budget (m k : Nat)
    (h : ∀ N, 0 < N → ∃ g P, (∀ i, g i < m) ∧ CancelsOn g N ∧ Representative.Closed P ∧
      N ≤ k*(Density.points P N).length ∧ NoPrimitive g P N) :
    ∃ g P, (∀ i, g i < m) ∧ Representative.Cancels g ∧ Representative.Closed P ∧
      (∀ N, NoPrimitive g P N) ∧
      ∀ r, Density.Budget (fun d => 1 < d ∧ Rough.LargeFactors r d ∧ ¬ P d)
        (Rough.cost (4*k) r) := by
  suffices hh : ∀ N, ∃ g P, (∀ i, g i < m) ∧ CancelsOn g N ∧ Representative.Closed P ∧
      (N ≤ k*(Density.points P N).length ∧ True) ∧ NoPrimitive g P N by
    obtain ⟨g,P,hg,hc,hd,hn,hb,_⟩ := terminal_limit m k (fun _ _ => True) hh
    exact ⟨g,P,hg,hc,hd,hn,hb⟩
  intro N
  by_cases hN : 0 < N
  · obtain ⟨g,P,hg,hc,hd,hs,hn⟩ := h N hN
    exact ⟨g,P,hg,hc,hd,⟨hs,trivial⟩,hn⟩
  obtain ⟨g,P,hg,hc,hd,_,hn⟩ := h 1 Nat.zero_lt_one
  refine ⟨g,P,hg,fun t x y ht hx hy h1 h2 => hc t x y ht hx hy (by omega) (by omega),
    hd,⟨by omega,trivial⟩,?_⟩
  rintro q ⟨ha,hac,hcd,hdb,hb,he⟩
  exact hn q ⟨ha,hac,hcd,hdb,by omega,he⟩

/-- Every deletion within the prefix is witnessed by a deleted divisor
with no prime factor smaller than its r-th root. -/
def RoughBlockers (r N : Nat) (P : Nat → Prop) :=
  ∀ x, 0 < x → x ≤ N → ¬ P x → ∃ d, 1 < d ∧ Rough.LargeFactors r d ∧ ¬ P d ∧ d ∣ x

/-- For exclusions generated by rough divisors (including arbitrary prime
exclusions), terminal densities suffice for one infinite set. The finite
certificates can change both the colouring and all exclusions with N. -/
theorem cubeSidon_infinite_of_rough_blockers (m k r : Nat)
    (h : ∀ N, ∃ g P, (∀ i, g i < m) ∧ CancelsOn g N ∧ Representative.Closed P ∧
      N ≤ k*(Density.points P N).length ∧ RoughBlockers r N P ∧ NoPrimitive g P N) :
    ∃ R : Nat → Prop, Density.Dense R ∧ ∀ N, IsCubeSidon (Density.points R N) := by
  obtain ⟨g,P,hg,hc,hd,hn,hb,agree⟩ := terminal_limit m k (RoughBlockers r) (by
    intro N
    obtain ⟨g,P,hg,hc,hd,hs,hr,hn⟩ := h N
    exact ⟨g,P,hg,hc,hd,⟨hs,hr⟩,hn⟩)
  let B (d : Nat) := 1 < d ∧ Rough.LargeFactors r d ∧ ¬ P d
  have free : Density.Free B 1 := fun d h hd => by
    have := Nat.le_of_dvd Nat.zero_lt_one hd
    have := h.1
    omega
  have hp : Density.Dense (Density.Free B) := by
    simpa only [Nat.one_mul] using Density.free_dense (hb r) Nat.zero_lt_one free
      (fun d h => by have := h.1; omega)
  have incl (x : Nat) (hx : 0 < x) (hf : Density.Free B x) : P x := by
    apply Classical.byContradiction
    intro hpx
    obtain ⟨N,S,hle,hs,he⟩ := agree x
    obtain ⟨d,h1,hr,hns,hdiv⟩ := hs x hx hle (fun hu => hpx ((he x (Nat.le_refl _)).mpr hu))
    exact hf d ⟨h1,hr,fun hu => hns ((he d (Nat.le_of_dvd hx hdiv)).mp hu)⟩ hdiv
  have hc' : Representative.Closed (Density.Free B) :=
    fun _ _ _ hf hdiv => Density.free_dvd hf hdiv
  refine ⟨_,Representative.dense hg hc hp hc',fun N =>
    cubeSidon_divisor_class (fun _ _ _ ht hx hy _ _ => hc _ _ _ ht hx hy) hc' ?_ (g 1)⟩
  intro q hq hprim hm ha hb hc hd
  apply hn N q hq hprim hm
  all_goals
    obtain ⟨h1,h2,h3,h4,_,_⟩ := hq
    apply incl _ (by omega)
    assumption

def Endpoint (q : Quad) (x : Nat) := x = q.a ∨ x = q.b ∨ x = q.c ∨ x = q.d

/-- For any fixed roughness r, arbitrarily late dyadic prefixes allow
deletion of fewer than 2^j/(s*j) vertices to destroy all monochromatic
primitive edges with endpoints > 1 having large prime factors. One global
cancelling colouring must work for all r and s. The edges may share
arbitrary prime factors. -/
theorem rough_dyadic_obstruction (m k : Nat)
    (h : ∀ N, 0 < N → ∃ g P, (∀ i, g i < m) ∧ CancelsOn g N ∧ Representative.Closed P ∧
      N ≤ k*(Density.points P N).length ∧ NoPrimitive g P N) :
    ∃ g, (∀ i, g i < m) ∧ Representative.Cancels g ∧
      ∀ r s J : Nat, ∃ j : Nat, J ≤ j ∧ ∃ bad : List Nat,
        s*j*bad.length < 2^j ∧
        ∀ q, Good (2^j) q → PrimitiveQuad q → Monochromatic g q →
          (∀ x, Endpoint q x → 1 < x ∧ Rough.LargeFactors r x) →
          ∃ x ∈ bad, Endpoint q x := by
  obtain ⟨g,P,hg,hc,_,hn,hb⟩ := terminal_divisor_budget m k h
  refine ⟨g,hg,hc,fun r s J => ?_⟩
  obtain ⟨j,hj,hthin⟩ := Dyadic.thin (hb r) s J
  refine ⟨j,hj,_,hthin,?_⟩
  intro q hq hp hm hr
  apply Classical.byContradiction
  intro hmiss
  have keep (x : Nat) (hx : Endpoint q x) : P x := by
    obtain ⟨h1,h2⟩ := hr x hx
    apply Classical.byContradiction
    intro he
    have hu : x ≤ 2^j := by
      obtain ⟨_,hac,hcd,hdb,hb,_⟩ := hq
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    exact hmiss ⟨x,Density.mem.mpr ⟨by omega,hu,h1,h2,he⟩,hx⟩
  exact hn _ q hq hp hm (keep _ (Or.inl rfl)) (keep _ (Or.inr (Or.inl rfl)))
    (keep _ (Or.inr (Or.inr (Or.inl rfl)))) (keep _ (Or.inr (Or.inr (Or.inr rfl))))

/-- Finite disjoint families on rough vertices. The same vertex
may occur twice within an edge. No primitivity assumption is needed. -/
def RoughMatching (r N : Nat) (g : Nat → Nat) (E : List Quad) : Prop :=
  E.Nodup ∧ (∀ q ∈ E, Good N q ∧ Monochromatic g q ∧
    ∀ x, Endpoint q x → 1 < x ∧ Rough.LargeFactors r x) ∧
  ∀ q ∈ E, ∀ q' ∈ E, ∀ x, Endpoint q x → Endpoint q' x → q = q'

/-- The matching forces at least its length in omitted rough vertices. -/
theorem RoughMatching.omissions {r N : Nat} {g : Nat → Nat} {E : List Quad}
    {A : List Nat} (hm : RoughMatching r N g E)
    (hs : ∀ i, IsCubeSidon (A.filter fun x => g x = i)) :
    E.length ≤ (Density.points (fun d => 1 < d ∧ Rough.LargeFactors r d ∧ d ∉ A) N).length := by
  classical
  let L := Density.points (fun d => 1 < d ∧ Rough.LargeFactors r d ∧ d ∉ A) N
  have one (q : Quad) (he : q ∈ E) : ∃ d ∈ L, Endpoint q d := by
    obtain ⟨⟨ha,hac,hcd,hdb,hb,hc⟩,⟨ca,cc,cd⟩,rough⟩ := hm.2.1 q he
    apply Classical.byContradiction
    intro hn
    have mem (x : Nat) (hx : Endpoint q x) (hg : g x = g q.b) :
        x ∈ A.filter (fun y => g y = g q.b) := by
      obtain ⟨hp,hr⟩ := rough x hx
      refine List.mem_filter.mpr ⟨?_,decide_eq_true hg⟩
      apply Classical.byContradiction
      intro hx'
      refine hn ⟨x,Density.mem.mpr ⟨by omega,?_,hp,hr,hx'⟩,hx⟩
      rcases hx with rfl|rfl|rfl|rfl <;> omega
    exact (hs (g q.b)).no_crossing (mem _ (.inl rfl) ca) (mem _ (.inr (.inl rfl)) rfl)
      (mem _ (.inr (.inr (.inl rfl))) cc) (mem _ (.inr (.inr (.inr rfl))) cd)
      (by omega) hac (by omega) hc
  let miss (q : Quad) := if he : q ∈ E then Classical.choose (one q he) else 0
  have spec (q : Quad) (he : q ∈ E) : miss q ∈ L ∧ Endpoint q (miss q) := by
    unfold miss
    rw [dite_eq_left he]
    exact Classical.choose_spec (one q he)
  have he : Blocks.Many (fun q => q ∈ E) E.length :=
    ⟨E,hm.1,Nat.le_refl _,fun _ h => h⟩
  have hl : Blocks.Many (fun x => x ∈ L) E.length :=
    he.map miss (fun q h => (spec q h).1) (fun q h q' h' e =>
      hm.2.2 q h q' h' _ (spec q h).2 (e ▸ (spec q' h').2))
  exact hl.le_count ⟨L,Nat.le_refl _,fun _ h => h⟩

/-- A finite implication from rough matchings to sublinear size on
divisor-closed sets. At density 1/k we need only the exponents from J
through z, independently of the terminal set or the colouring. -/
theorem divisor_closed_sparse_of_matchings {A : List Nat} {N r s J k : Nat}
    {g : Nat → Nat} (hd : A.Nodup) (hv : ∀ x ∈ A, 0 < x ∧ x ≤ N)
    (hc : Representative.Closed (fun x => x ∈ A))
    (hs : ∀ i, IsCubeSidon (A.filter fun x => g x = i))
    (hN : Group.fact (2^Dyadic.last (Rough.cost (4*k) r) s J) ≤ N)
    (hm : ∀ j, J ≤ j → j ≤ Dyadic.last (Rough.cost (4*k) r) s J →
      ∃ E, RoughMatching r (2^j) g E ∧ 2^j ≤ s*j*E.length) :
    k*A.length < N := by
  let C := Rough.cost (4*k) r
  let X := 2^Dyadic.last C s J
  let P := fun x => x ∈ A
  let B := fun d => 1 < d ∧ Rough.LargeFactors r d ∧ d ∉ A
  let l := Density.points B X
  have hq : ∀ n, 0 < Group.fact n := by
    intro n
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ i ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  apply Nat.lt_of_not_ge
  intro hn
  have den : N ≤ k*(Density.points P N).length := by
    apply Nat.le_trans hn
    apply Nat.mul_le_mul_left
    exact hd.length_le_of_subset (fun {x} hx =>
      Density.mem.mpr ⟨(hv x hx).1,(hv x hx).2,hx⟩)
  have bd (d : Nat) (h : d ∈ l) : d ≤ X ∧ B d := (Density.mem.mp h).2
  have hw : Density.weight X l ≤ C*X := by
    apply Rough.terminal (P := P) l (Density.nodup _ _) (fun d h =>
      ⟨(bd d h).2.1,(bd d h).2.2.1⟩) (hq X) hN (fun d h =>
        Group.dvd_factorial (by have := (bd d h).2.1; omega) (bd d h).1) _ den
    exact fun x hx _ hxA d h hdvd => (bd d h).2.2.2 (hc x d hx hxA hdvd)
  obtain ⟨j,hj,hz,hthin⟩ := Dyadic.thin_upto (C := C) (B := B) s J
    ⟨l,fun d h hb => Density.mem.mpr ⟨by have := h.1; omega,hb,h⟩,hw⟩
  obtain ⟨E,he,hsize⟩ := hm j hj hz
  exact Nat.not_lt_of_ge (Nat.le_trans hsize (Nat.mul_le_mul_left _ (he.omissions hs))) hthin

/-- Uncoloured specialization. A matching bound of order 2^j/j for
all sufficiently large j rules out every positive terminal proportion
for divisor-closed cube-Sidon lists. -/
theorem divisor_closed_zero_density_of_matchings {r s J : Nat}
    (hm : ∀ j, J ≤ j → ∃ E, RoughMatching r (2^j) (fun _ => 0) E ∧
      2^j ≤ s*j*E.length) (k : Nat) :
    ∃ B, ∀ N, B ≤ N → ∀ A : List Nat, A.Nodup → (∀ x ∈ A, 0 < x ∧ x ≤ N) →
      Representative.Closed (fun x => x ∈ A) → IsCubeSidon A → k*A.length < N := by
  refine ⟨Group.fact (2^Dyadic.last (Rough.cost (4*k) r) s J),
    fun N hN A hd hv hc hs => ?_⟩
  apply divisor_closed_sparse_of_matchings (g := fun _ => 0) (r := r) (s := s) (J := J)
    hd hv hc _ hN (fun j hj _ => hm j hj)
  exact fun _ => hs.subset List.filter_sublist.subset

/-- A necessary condition for the divisor-closed reduction. Across a
family of monochromatic primitive edges with disjoint prime supports,
the reciprocals of the maxima must be summable, even if the full set
of forbidden divisors has no finite budget. -/
theorem coprime_collision_budget {P : Nat → Prop} {g : Nat → Nat} {k M : Nat}
    (hM : 0 < M) (hd : Representative.Closed P)
    (hdens : ∀ N, N ≤ k*(Density.points P N).length)
    (h : ∀ N, NoPrimitive g P N)
    (l : List Quad) (hl : l.Nodup)
    (hv : ∀ q ∈ l, Good q.b q ∧ PrimitiveQuad q ∧ Monochromatic g q)
    (hc : ∀ q ∈ l, ∀ r ∈ l, q ≠ r →
      ∀ x y, Endpoint q x → Endpoint r y → Nat.gcd x y = 1) :
    (l.map fun q => M/q.b).sum < 2*(k+1)*M := by
  have hp1 : P 1 := by
    have hu := hdens 1
    have hpos : 0 < (Density.points P 1).length := by
      apply Nat.lt_of_not_ge
      intro he
      rw [show (Density.points P 1).length = 0 by omega,Nat.mul_zero] at hu
      omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hpos
    exact hd x 1 (Density.mem.mp hx).1 (Density.mem.mp hx).2.2 (Nat.one_dvd _)
  have pick (q : Quad) : ∃ x, q ∈ l → Endpoint q x ∧ ¬ P x ∧ 1 < x ∧ x ≤ q.b := by
    by_cases hq : q ∈ l
    · obtain ⟨hg,hpr,hm⟩ := hv q hq
      have avoid := h q.b q hg hpr hm
      obtain ⟨ha,hac,hcd,hdb,_,_⟩ := hg
      by_cases h1 : P q.a
      · by_cases h2 : P q.b
        · by_cases h3 : P q.c
          · exact ⟨q.d,fun _ => ⟨by unfold Endpoint; simp,avoid h1 h2 h3,by omega,by omega⟩⟩
          · exact ⟨q.c,fun _ => ⟨by unfold Endpoint; simp,h3,by omega,by omega⟩⟩
        · exact ⟨q.b,fun _ => ⟨by unfold Endpoint; simp,h2,by omega,by omega⟩⟩
      · have : q.a ≠ 1 := fun he => h1 (he ▸ hp1)
        exact ⟨q.a,fun _ => ⟨by unfold Endpoint; simp,h1,by omega,by omega⟩⟩
    · exact ⟨1,fun h => False.elim (hq h)⟩
  let f (q : Quad) := Classical.choose (pick q)
  have hf (q : Quad) (hq : q ∈ l) : Endpoint q (f q) ∧ ¬ P (f q) ∧ 1 < f q ∧ f q ≤ q.b :=
    Classical.choose_spec (pick q) hq
  have hfn (x : Nat) (hx : x ∈ l.map f) : ¬ P x ∧ 1 < x := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact ⟨(hf q hq).2.1,(hf q hq).2.2.1⟩
  have hn : (l.map f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    intro he
    have h1 := hf _ (List.getElem_mem hi)
    have h2 := hf _ (List.getElem_mem hj)
    have hg := hc _ (List.getElem_mem hi) _ (List.getElem_mem hj)
      (List.pairwise_iff_getElem.mp hl i j hi hj hij) _ _ h1.1 h2.1
    rw [he,Nat.gcd_self] at hg
    omega
  have hcop : ∀ x ∈ l.map f, ∀ y ∈ l.map f, x ≠ y → Nat.gcd x y = 1 := by
    intro x hx y hy hne
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    exact hc q hq r hr (fun e => hne (congrArg _ e)) _ _ (hf q hq).1 (hf r hr).1
  have ht := Sieve.forbidden_weight hM (l.map f) hn
    (fun x hx => by have := (hfn x hx).2; omega) hcop hdens
    (fun x hx hp p hpl hdiv => (hfn p hpl).1 (hd x p hx hp hdiv))
  have aux (u : List Quad) (hu : u ⊆ l) :
      (u.map fun q => M/q.b).sum ≤ Density.weight M (u.map f) := by
    induction u with
    | nil => exact Nat.le_refl _
    | cons q u ih =>
      have h1 := (hf q (hu (.head _))).2.2
      exact Nat.add_le_add (Nat.div_le_div_left h1.2 (by omega)) (ih (fun _ hx =>
        hu (List.mem_cons_of_mem _ hx)))
  exact Nat.lt_of_le_of_lt (aux l (fun _ h => h)) ht

/-- A family of edges that cannot be coloured: every admissible colouring
makes one of them monochromatic. Pairwise coprime gadgets obey the same
reciprocal budget as single monochromatic edges, for every `m`. -/
def Uncolourable (m : Nat) (E : List Quad) :=
  ∀ f : Nat → Nat, (∀ x, f x < m) → Representative.Cancels f → ∃ q ∈ E, Monochromatic f q

def CoprimeEdges (E F : List Quad) :=
  ∀ q ∈ E, ∀ r ∈ F, ∀ x y, Endpoint q x → Endpoint r y → Nat.gcd x y = 1

/-- For a primitive collision the exact exponent for an individually
forced edge is lcm(1,...,m). Prime valuations modulo each j ≤ m detect
every exception. -/
theorem forced_singleton_iff {q : Quad} {m N : Nat} (hq : Good N q) (hp : PrimitiveQuad q) :
    Uncolourable m [q] ↔ ∀ x, Endpoint q x → Powers.Universal m x := by
  obtain ⟨ha,hac,hcd,hdb,_,_⟩ := hq
  have pos (x : Nat) (hx : Endpoint q x) : 0 < x := by
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  constructor
  · intro h x hx
    apply Powers.of_val (pos x hx)
    intro p hpr j hj hm
    let f (t : Nat) := Powers.val p t % j
    obtain ⟨r,hr,hmono⟩ := h f (fun _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ hj) hm)
      (Powers.cancels hpr j)
    obtain rfl : r = q := List.mem_singleton.mp hr
    have same (t : Nat) (ht : Endpoint r t) : f t = f r.b := by
      obtain ⟨h1,h2,h3⟩ := hmono
      rcases ht with rfl|rfl|rfl|rfl <;> first | rfl | assumption
    change f x = 0
    rw [same x hx]
    apply Classical.byContradiction
    intro hn
    have all (t : Nat) (ht : Endpoint r t) : p ∣ t := by
      apply (Powers.pos_iff hpr (pos t ht)).mp
      apply Nat.lt_of_not_ge
      intro hle
      apply hn
      rw [← same t ht]
      simp [f,show Powers.val p t = 0 by omega]
    have hdiv : p ∣ Nat.gcd (Nat.gcd r.a r.b) (Nat.gcd r.c r.d) :=
      Nat.dvd_gcd (Nat.dvd_gcd (all _ (Or.inl rfl)) (all _ (Or.inr (Or.inl rfl))))
        (Nat.dvd_gcd (all _ (Or.inr (Or.inr (Or.inl rfl))))
          (all _ (Or.inr (Or.inr (Or.inr rfl)))))
    unfold PrimitiveQuad at hp
    rw [hp,Nat.dvd_one] at hdiv
    have := hpr.1
    omega
  · intro h f hf hc
    have same (x : Nat) (hx : Endpoint q x) := Powers.identity hf hc (h x hx)
    have hb := same q.b (Or.inr (Or.inl rfl))
    exact ⟨q,.head _,(same q.a (Or.inl rfl)).trans hb.symm,
      (same q.c (Or.inr (Or.inr (Or.inl rfl)))).trans hb.symm,
      (same q.d (Or.inr (Or.inr (Or.inr rfl)))).trans hb.symm⟩

/-- A forced primitive edge for m ≥ 2 disappears on the squarefree set. -/
theorem forced_has_square {q : Quad} {m N : Nat} (hm : 2 ≤ m)
    (hq : Good N q) (hp : PrimitiveQuad q) (h : Uncolourable m [q]) :
    ∃ a, 1 < a ∧ q.b = a*a := by
  obtain ⟨b,hb,he⟩ := (forced_singleton_iff hq hp).mp h _ (Or.inr (Or.inl rfl))
  obtain ⟨u,hu⟩ := Powers.divides (by decide : 0 < 2) hm
  rw [hu,Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two] at he
  refine ⟨b^u,?_,he⟩
  have := Nat.pow_pos (n := u) hb
  obtain ⟨ha,hac,hcd,hdb,_,_⟩ := hq
  by_cases h : b^u = 1
  · rw [h] at he; omega
  omega

/-- If every gadget uses at least one composite endpoint, the disjoint
prime support condition by itself bounds the entire charge by 3M/4.
This does not require any colouring or density hypothesis. -/
theorem composite_gadget_bound (gs : List (Nat × List Quad)) (M : Nat)
    (hcomp : ∀ G ∈ gs, ∃ q ∈ G.2, ∃ x, Endpoint q x ∧ x ≤ G.1 ∧ 1 < x ∧ ¬ Sieve.Prime x)
    (hcop : gs.Pairwise fun G H => CoprimeEdges G.2 H.2) :
    4*(gs.map fun G => M/G.1).sum ≤ 3*M := by
  have pick (G : Nat × List Quad) : ∃ t, G ∈ gs → 1 < t ∧ t*t ≤ G.1 ∧
      ∃ q ∈ G.2, ∃ x, Endpoint q x ∧ t ∣ x := by
    by_cases h : G ∈ gs
    case neg => exact ⟨0,fun h' => absurd h' h⟩
    obtain ⟨q,hq,x,hx,hb,h1,hn⟩ := hcomp G h
    obtain ⟨p,hp,⟨a,ha⟩⟩ := Representative.factor h1
    have hne : a ≠ 1 := fun e => hn (by rw [ha,e,Nat.mul_one]; exact hp)
    have hpos := Nat.pos_of_mul_pos_left (show 0 < p*a by omega)
    have := hp.1
    rcases Nat.le_total p a with hle|hle
    · exact ⟨p,fun _ => ⟨hp.1,Nat.le_trans (Nat.mul_le_mul_left _ hle) (by omega),
        q,hq,x,hx,⟨a,ha⟩⟩⟩
    · exact ⟨a,fun _ => ⟨by omega,Nat.le_trans (Nat.mul_le_mul_right _ hle) (by omega),
        q,hq,x,hx,⟨p,by rw [ha,Nat.mul_comm]⟩⟩⟩
  let f (G : Nat × List Quad) := Classical.choose (pick G)
  have hf (G : Nat × List Quad) (hG : G ∈ gs) : 1 < f G ∧ f G*f G ≤ G.1 ∧
      ∃ q ∈ G.2, ∃ x, Endpoint q x ∧ f G ∣ x := Classical.choose_spec (pick G) hG
  have nd : (gs.map f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    intro he
    obtain ⟨hp,_,q,hq,x,hx,hd⟩ := hf _ (List.getElem_mem hi)
    obtain ⟨_,_,u,hu,y,hy,hd'⟩ := hf _ (List.getElem_mem hj)
    rw [← he] at hd'
    have h := List.pairwise_iff_getElem.mp hcop i j hi hj hij q hq u hu x y hx hy
    exact Nat.ne_of_gt hp (Nat.gcd_eq_one_iff.mp h _ hd hd')
  have bound := Powers.square_weight M _ nd (by
    intro t ht
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp ht
    exact (hf G hG).1)
  have aux (l : List (Nat × List Quad)) (hl : l ⊆ gs) :
      (l.map fun G => M/G.1).sum ≤ ((l.map f).map fun t => M/(t*t)).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons G l ih =>
      have h := hf G (hl (.head _))
      have ht : 0 < f G := by have := h.1; omega
      exact Nat.add_le_add (Nat.div_le_div_left h.2.1 (Nat.mul_pos ht ht))
        (ih fun _ hu => hl (List.mem_cons_of_mem _ hu))
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (aux gs fun _ h => h)) bound

theorem gadget_budget {P : Nat → Prop} {g : Nat → Nat} {m k M : Nat}
    (hM : 0 < M) (hg : ∀ x, g x < m) (hcan : Representative.Cancels g)
    (hd : Representative.Closed P)
    (hdens : ∀ N, N ≤ k*(Density.points P N).length)
    (h : ∀ N, NoPrimitive g P N)
    (gs : List (Nat × List Quad))
    (hgood : ∀ G ∈ gs, ∀ q ∈ G.2, Good G.1 q ∧ PrimitiveQuad q)
    (hnc : ∀ G ∈ gs, Uncolourable m G.2)
    (hcop : gs.Pairwise fun G H => CoprimeEdges G.2 H.2) :
    (gs.map fun G => M/G.1).sum < 2*(k+1)*M := by
  have pick (G : Nat × List Quad) : ∃ q, G ∈ gs → q ∈ G.2 ∧ Monochromatic g q := by
    by_cases hG : G ∈ gs
    · obtain ⟨q,hq,hm⟩ := hnc G hG g hg hcan
      exact ⟨q,fun _ => ⟨hq,hm⟩⟩
    · exact ⟨⟨0,0,0,0⟩,fun h => absurd h hG⟩
  let f (G : Nat × List Quad) := Classical.choose (pick G)
  have hf (G : Nat × List Quad) (hG : G ∈ gs) : f G ∈ G.2 ∧ Monochromatic g (f G) :=
    Classical.choose_spec (pick G) hG
  have hb (G : Nat × List Quad) (hG : G ∈ gs) : 2 < (f G).b ∧ (f G).b ≤ G.1 := by
    obtain ⟨⟨ha,hac,hcd,hdb,hb,_⟩,_⟩ := hgood G hG _ (hf G hG).1
    omega
  have hpair : ∀ i j (hi : i < gs.length) (hj : j < gs.length), i ≠ j →
      ∀ x y, Endpoint (f gs[i]) x → Endpoint (f gs[j]) y → Nat.gcd x y = 1 := by
    intro i j hi hj hij x y hx hy
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hcop i j hi hj hlt _
        (hf _ (List.getElem_mem hi)).1 _ (hf _ (List.getElem_mem hj)).1 x y hx hy
    · rw [Nat.gcd_comm]
      exact List.pairwise_iff_getElem.mp hcop j i hj hi hlt _
        (hf _ (List.getElem_mem hj)).1 _ (hf _ (List.getElem_mem hi)).1 y x hy hx
  have hnd : (gs.map f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at he
    have := hpair i j hi hj (by omega) _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    rw [he,Nat.gcd_self] at this
    have := (hb _ (List.getElem_mem hj)).1
    omega
  have hl := coprime_collision_budget hM hd hdens h (gs.map f) hnd
    (fun q hq => by
      obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hq
      obtain ⟨⟨ha,hac,hcd,hdb,_,he⟩,hp⟩ := hgood G hG _ (hf G hG).1
      exact ⟨⟨ha,hac,hcd,hdb,Nat.le_refl _,he⟩,hp,(hf G hG).2⟩)
    (fun q hq r hr hne x y hx hy => by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at hx hy hne ⊢
      exact hpair i j hi hj (fun e => hne (by subst e; rfl)) x y hx hy)
  have aux (u : List (Nat × List Quad)) (hu : u ⊆ gs) :
      (u.map fun G => M/G.1).sum ≤ ((u.map f).map fun q => M/q.b).sum := by
    induction u with
    | nil => exact Nat.le_refl _
    | cons G u ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.div_le_div_left (hb G (hu (.head _))).2
        (by have := (hb G (hu (.head _))).1; omega))
        (ih (fun _ hx => hu (List.mem_cons_of_mem _ hx)))
  exact Nat.lt_of_le_of_lt (aux gs (fun _ h => h)) hl

/-! ## Kernel-certified half density for N ≤ 400 (Round 42)

The 200 bases below are a subset of the length-1203 word in
scripts/certificates/r41_half.txt. Sidon-ness is checked by the sound
merge-sort test of `SortCheck` under `decide +kernel`. -/
namespace HalfSmall
open SortCheck

def base400 : List Nat := [1, 2, 3, 6, 7, 11, 13, 15, 17, 19, 21, 23, 24, 25, 27, 28, 29, 34, 35, 39, 41, 43, 45, 46, 47, 49, 52, 53, 56, 57, 59, 61, 65, 67, 68, 69, 71, 75, 76, 77, 81, 83, 85, 87, 88, 89, 91, 95, 97, 98, 100, 101, 102, 103, 104, 110, 113, 115, 116, 118, 119, 122, 125, 127, 129, 131, 133, 135, 136, 137, 139, 140, 141, 143, 147, 149, 152, 154, 155, 159, 161, 163, 164, 167, 169, 171, 173, 175, 177, 179, 181, 182, 185, 187, 189, 191, 193, 195, 197, 199, 201, 203, 205, 207, 209, 211, 212, 213, 215, 217, 218, 223, 224, 225, 226, 229, 233, 235, 237, 238, 239, 241, 242, 245, 247, 251, 253, 254, 257, 259, 260, 262, 263, 265, 269, 271, 272, 273, 277, 279, 281, 283, 284, 287, 289, 291, 293, 294, 297, 299, 301, 303, 305, 307, 309, 311, 313, 315, 317, 319, 320, 323, 325, 327, 329, 331, 332, 335, 337, 339, 341, 343, 345, 347, 349, 351, 353, 355, 357, 359, 361, 362, 365, 366, 369, 371, 373, 375, 377, 379, 381, 383, 385, 387, 388, 389, 391, 395, 397, 399]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base400_sidon : IsCubeSidon base400 :=
  sidon_of_check 40 (by decide +kernel) (by decide +kernel)

theorem base400_nodup : base400.Nodup := by decide +kernel

theorem base400_pos : ∀ a ∈ base400, 1 ≤ a := by decide +kernel

set_option maxRecDepth 100000 in
theorem base400_count :
    ∀ i, 0 < i → i ≤ 400 → i ≤ (base400.filter fun a => decide (a ≤ i)).length * 2 := by
  have h : ∀ i, i < 401 → 0 < i → i ≤ (base400.filter fun a => decide (a ≤ i)).length * 2 := by
    decide +kernel
  intro i h0 h1
  exact h i (by omega) h0

theorem chain400 : PrefixChain 2 400 :=
  .step .start base400_nodup base400_pos base400_sidon base400_count

end HalfSmall

/-- Finite fragment of `erdos_1206` with `k = 2`, for every `1 ≤ N ≤ 400`. -/
theorem erdos_1206_upto_400 (N : Nat) (h1 : 1 ≤ N) (h2 : N ≤ 400) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧ A.length * 2 ≥ N :=
  HalfSmall.chain400.bound N h1 h2

/-- Finite fragment of `erdos_1206` with `k = 2`, for every `1 ≤ N ≤ 1000`
(Round 50: one explicit 502-element list, see `HalfThousand`). -/
theorem erdos_1206_upto_1000 (N : Nat) (h1 : 1 ≤ N) (h2 : N ≤ 1000) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧ A.length * 2 ≥ N :=
  HalfThousand.upto N h1 h2

end Erdos1206
