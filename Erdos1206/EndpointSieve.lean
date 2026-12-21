import Erdos1206.Powers

/-!
For a fixed reduced slope the two signed pairs have different local
conditions. A prime splitting on just one side can occur in the other
pair only through the common dilation. Opposite signs on these primes
in the two scores cancel the dilation exactly.
-/

namespace Erdos1206.EndpointSieve
open Sieve

variable {l : Nat} {p q z x y : Int}

/-- A projective square root of D modulo l. -/
def Split (l : Nat) (D : Int) : Prop :=
  ∃ r s : Int, ¬ (l : Int) ∣ s ∧ (l : Int) ∣ r^2 - D*s^2

def disc (p q : Int) : Int := 3*p*(4*q^3-p^3)

def Conic (p q z x y : Int) : Prop :=
  3*q*x^2 + q^3*z^2 = 3*p*y^2 + p^3*z^2

theorem of_cubes {A B C D : Int} (hz : z ≠ 0) (h1 : A+B = q*z) (h2 : C+D = p*z)
    (he : A^3+B^3 = C^3+D^3) : Conic p q z (A-B) (C-D) := by
  have pair (a b : Int) : (a+b)*(3*(a-b)^2+(a+b)^2) = 4*(a^3+b^3) := by grind
  have f := pair A B
  have g := pair C D
  rw [h1,he] at f
  rw [h2] at g
  apply Int.eq_of_mul_eq_mul_left hz
  change z * (3*q*(A-B)^2+q^3*z^2) = z * (3*p*(C-D)^2+p^3*z^2)
  grind

private theorem factor (hl : Prime l) {u v : Int} (h : (l : Int) ∣ u*v) :
    (l : Int) ∣ u ∨ (l : Int) ∣ v := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  exact (hl.split h).imp Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr

private theorem sq (hl : Prime l) {u : Int} (h : (l : Int) ∣ u^2) : (l : Int) ∣ u := by
  rw [show u^2 = u*u by grind] at h
  exact (factor hl h).elim id id

/-- Product of the two doubled endpoints of the first signed pair. -/
def pair (q z x : Int) : Int := (q*z+x)*(q*z-x)

private theorem zero_of_hit (hl : Prime l) (dz : (l : Int) ∣ z) (hit : (l : Int) ∣ pair q z x) :
    (l : Int) ∣ x := by
  apply sq hl
  have g := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := q^2*z) dz) hit
  rwa [show q^2*z*z - pair q z x = x^2 by unfold pair; grind] at g

/-- On a primitive chart, divisibility of either endpoint forces splitting. -/
theorem split_of_hit (hl : Prime l) (hp : ¬ (l : Int) ∣ 3*p)
    (hc : Conic p q z x y) (prim : (l : Int) ∣ z → (l : Int) ∣ x → (l : Int) ∣ y → False)
    (hit : (l : Int) ∣ pair q z x) : Split l (disc p q) := by
  have eq : (3*p*y)^2 - disc p q*z^2 = -9*p*q*pair q z x := by
    unfold Conic at hc
    unfold disc pair
    grind
  refine ⟨3*p*y,z,?_,by rw [eq]; exact Int.dvd_mul_of_dvd_right hit⟩
  intro dz
  have dx := zero_of_hit hl dz hit
  have dy : (l : Int) ∣ (3*p)*y^2 := by
    have e : (3*p)*y^2 = 3*q*x*x + (q^3-p^3)*z*z := by unfold Conic at hc; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right dx) (Int.dvd_mul_of_dvd_right dz)
  exact prim dz dx (sq hl ((factor hl dy).resolve_left hp))

/-- The two pairs cannot both be hit away from the discriminant. -/
theorem disjoint (hl : Prime l)
    (hd : ¬ (l : Int) ∣ 4*(p^3-q^3)) (hc : Conic p q z x y)
    (prim : (l : Int) ∣ z → (l : Int) ∣ x → (l : Int) ∣ y → False)
    (h1 : (l : Int) ∣ pair q z x) (h2 : (l : Int) ∣ pair p z y) : False := by
  have e : 3*p*pair p z y - 3*q*pair q z x = 4*(p^3-q^3)*z^2 := by
    unfold Conic at hc
    unfold pair
    grind
  have h := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := 3*p) h2)
    (Int.dvd_mul_of_dvd_right (b := 3*q) h1)
  rw [e] at h
  have dz := sq hl ((factor hl h).resolve_left hd)
  exact prim dz (zero_of_hit hl dz h1) (zero_of_hit hl dz h2)

/-- Count prime factors with multiplicity on a finite list of primes. -/
noncomputable def mass (L : List Nat) (n : Nat) : Int :=
  ((L.map (fun r => Powers.val r n)).sum : Nat)

def Primes (L : List Nat) := ∀ r ∈ L, Prime r

variable {L R S : List Nat} {a b c d t : Nat}

theorem mass_mul (h : Primes L) (ha : 0 < a) (hb : 0 < b) :
    mass L (a*b) = mass L a + mass L b := by
  induction L with
  | nil => simp [mass]
  | cons r L ih =>
    have e := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    simp only [mass,List.map_cons,List.sum_cons,Powers.add (h r (.head _)) ha hb] at e ⊢
    omega

private theorem miss (h : Primes L) (ha : 0 < a) (hno : ∀ r ∈ L, ¬ r ∣ a) : mass L a = 0 := by
  induction L with
  | nil => simp [mass]
  | cons r L ih =>
    have e := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
      (fun _ hx => hno _ (List.mem_cons_of_mem _ hx))
    have v := mt (Powers.pos_iff (h r (.head _)) ha).mp (hno r (.head _))
    simp only [mass,List.map_cons,List.sum_cons] at e ⊢
    omega

/-- S splits on both sides, L only on the current side, R only opposite. -/
noncomputable def score (S L R : List Nat) (n : Nat) : Int :=
  mass S n + mass L n - mass R n

private theorem pair_score (hs : Primes S) (hl : Primes L) (hr : Primes R)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hno : ∀ r ∈ R, ¬ r ∣ a*b) :
    score S L R (t*a) + score S L R (t*b) =
      2*score S L R t + mass S (a*b) + mass L (a*b) := by
  have e := miss hr (Nat.mul_pos ha hb) hno
  rw [mass_mul hr ha hb] at e
  unfold score
  rw [mass_mul hs ht ha, mass_mul hl ht ha, mass_mul hr ht ha,
    mass_mul hs ht hb, mass_mul hl ht hb, mass_mul hr ht hb, mass_mul hs ha hb, mass_mul hl ha hb]
  omega

/-- The signed tests leave a nonnegative multiplicity on every primitive
factor and charge the common multiplier four times on the shared primes. -/
theorem score_identity (hs : Primes S) (hl : Primes L) (hr : Primes R)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : ∀ r ∈ R, ¬ r ∣ a*b) (h2 : ∀ r ∈ L, ¬ r ∣ c*d) :
    score S L R (t*a) + score S L R (t*b) + (score S R L (t*c) + score S R L (t*d)) =
      4*mass S t + mass S (a*b*(c*d)) + mass L (a*b) + mass R (c*d) := by
  rw [pair_score hs hl hr ht ha hb h1, pair_score hs hr hl ht hc hd h2,
      mass_mul hs (Nat.mul_pos ha hb) (Nat.mul_pos hc hd)]
  unfold score
  omega

/-- If the discriminant does not split, a prime cannot occur in the first
pair of primitive endpoints. Either sign is permitted on each base. -/
theorem miss_pair {A B : Int} (hl : Prime l) (hp : ¬ (l : Int) ∣ 3*p)
    (hc : Conic p q z (A-B) y)
    (prim : (l : Int) ∣ z → (l : Int) ∣ A-B → (l : Int) ∣ y → False)
    (e : A+B = q*z) (h : ¬ Split l (disc p q)) : ¬ l ∣ A.natAbs*B.natAbs := by
  intro hd
  rw [← Int.natAbs_mul, ← Int.ofNat_dvd_left] at hd
  apply h
  apply split_of_hit hl hp hc prim
  rw [show pair q z (A-B) = 4*(A*B) by unfold pair; rw [← e]; grind]
  exact Int.dvd_mul_of_dvd_right hd

/-- An integer approximation to the three prime sums, scaled by m.
Only the side of each test needed to upper bound the score is imposed. -/
def Typical (S L R : List Nat) (m s u v err : Int) (n : Nat) : Prop :=
  m*mass S n ≤ s+err ∧ m*mass L n ≤ u+err ∧ v ≤ m*mass R n+err

private theorem score_upper {m s u v err : Int} (h : Typical S L R m s u v err a) :
    m*score S L R a ≤ s+u-v+3*err := by
  unfold Typical at h
  unfold score
  rw [Int.mul_sub, Int.mul_add]
  omega

/-- Finite version of (38) directly on a signed cube identity. Primitivity
is only needed at primes that fail to split on one of the two sides. -/
theorem sieve_bound {A B C D m s u v err : Int}
    (ht : 0 < t) (ha : 0 < A.natAbs) (hb : 0 < B.natAbs)
    (hc : 0 < C.natAbs) (hd : 0 < D.natAbs)
    (hz : z ≠ 0) (e1 : A+B = q*z) (e2 : C+D = p*z) (eq : A^3+B^3 = C^3+D^3)
    (hs : Primes S) (hl : Primes L) (hr : Primes R)
    (prim : ∀ l, l ∈ L ∨ l ∈ R → (l : Int) ∣ z →
      (l : Int) ∣ A-B → (l : Int) ∣ C-D → False)
    (left : ∀ l ∈ L, (¬ (l : Int) ∣ 3*q) ∧ ¬ Split l (disc q p))
    (right : ∀ l ∈ R, (¬ (l : Int) ∣ 3*p) ∧ ¬ Split l (disc p q))
    (ta : Typical S L R m s u v err (t*A.natAbs))
    (tb : Typical S L R m s u v err (t*B.natAbs))
    (tc : Typical S R L m s v u err (t*C.natAbs))
    (td : Typical S R L m s v u err (t*D.natAbs)) :
    m*(4*mass S t + mass S (A.natAbs*B.natAbs*(C.natAbs*D.natAbs)) +
      mass L (A.natAbs*B.natAbs) + mass R (C.natAbs*D.natAbs)) ≤ 4*s+12*err := by
  have h1 (l : Nat) (h : l ∈ R) := miss_pair (hr l h) (right l h).1
    (of_cubes hz e1 e2 eq) (prim l (Or.inr h)) e1 (right l h).2
  have h2 (l : Nat) (h : l ∈ L) := miss_pair (hl l h) (left l h).1
    (of_cubes hz e2 e1 eq.symm) (fun dz dy dx => prim l (Or.inl h) dz dx dy) e2 (left l h).2
  rw [← score_identity hs hl hr ht ha hb hc hd h1 h2, Int.mul_add, Int.mul_add, Int.mul_add]
  have := score_upper ta
  have := score_upper tb
  have := score_upper tc
  have := score_upper td
  omega

end Erdos1206.EndpointSieve
