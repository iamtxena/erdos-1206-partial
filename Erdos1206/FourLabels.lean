import Erdos1206.Representative
import Erdos1206.SharedRanges
import Erdos1206.Moment

/-!
A finite lower bound for the number of rows with four positive weights.
The weights model scaled logarithms of large prime factors, zero if absent.
The extra minimum pays for the first weight being isolated from the other
three. Equal weights on just three entries give equality at zero.
-/
namespace Erdos1206.FourLabels
open Collisions
open scoped Classical

def credit (a b c d : Int) :=
  min (min (a^2) ((a-b)^2)) (min ((a-c)^2) ((a-d)^2))

def value (a b c d : Int) :=
  (a+b+c+d)^2 - 3*(a^2+b^2+c^2+d^2) + credit a b c d

theorem credit_ge {a b c d t : Int} (ha : t ≤ a^2) (hb : t ≤ (a-b)^2)
    (hc : t ≤ (a-c)^2) (hd : t ≤ (a-d)^2) : t ≤ credit a b c d := by
  unfold credit; omega

private theorem three (a b c : Int) :
    (a+b+c)^2 - 3*(a^2+b^2+c^2) + (a-b)^2 ≤ 0 := by
  rw [show (a+b+c)^2 - 3*(a^2+b^2+c^2) + (a-b)^2 =
       -((a-c)^2+(b-c)^2) by grind]
  have := Int.sq_nonneg (a-c)
  have := Int.sq_nonneg (b-c)
  omega

theorem missing {a b c d : Int} (h : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) :
    value a b c d ≤ 0 := by
  unfold value credit
  rcases h with h|h|h|h
  · subst a
    have := three b c d
    have := Int.sq_nonneg (b-c)
    simp only [Int.zero_add, Int.zero_pow (by decide : 2 ≠ 0)]
    omega
  · subst b
    have := three a c d
    simp only [Int.add_zero, Int.zero_pow (by decide : 2 ≠ 0)]
    omega
  · subst c
    have := three a b d
    simp only [Int.add_zero, Int.zero_pow (by decide : 2 ≠ 0)]
    omega
  · subst d
    have := three a b c
    simp only [Int.add_zero, Int.zero_pow (by decide : 2 ≠ 0)]
    omega

private theorem four (a b c d : Int) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  have eq : 4*(a^2+b^2+c^2+d^2)-(a+b+c+d)^2 =
      (a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2 := by grind
  have := Int.sq_nonneg (a-b)
  have := Int.sq_nonneg (a-c)
  have := Int.sq_nonneg (a-d)
  have := Int.sq_nonneg (b-c)
  have := Int.sq_nonneg (b-d)
  have := Int.sq_nonneg (c-d)
  omega

theorem upper {a b c d k : Int} (ha : a^2 ≤ k) (hb : b^2 ≤ k)
    (hc : c^2 ≤ k) (hd : d^2 ≤ k) : value a b c d ≤ 5*k := by
  have := four a b c d
  unfold value credit
  omega

def live (w : Nat → Nat) (q : Quad) : Bool :=
  decide (0 < w q.a ∧ 0 < w q.b ∧ 0 < w q.c ∧ 0 < w q.d)

def score (w : Nat → Nat) (q : Quad) :=
  value (w q.a) (w q.b) (w q.c) (w q.d)

/-- All weights are integral. List repetitions allow arbitrary rational
row probabilities after multiplying by a common denominator. -/
theorem supply {w : Nat → Nat} {K : Nat} (cap : ∀ x, w x ≤ K) (E : List Quad) :
    (E.map (score w)).sum ≤ 5*(K:Int)^2*(E.filter (live w)).length := by
  induction E with
  | nil => simp
  | cons q E ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons]
    split
    · have h (x) : (w x:Int)^2 ≤ (K:Int)^2 := by
        have := Nat.pow_le_pow_left (cap x) 2
        rw [← Int.natCast_pow,← Int.natCast_pow]
        omega
      have step : score w q ≤ 5*(K:Int)^2 := upper (h _) (h _) (h _) (h _)
      rw [List.length_cons,Int.natCast_add,Int.mul_add,Int.natCast_one,Int.mul_one]
      omega
    · rename_i hn
      simp only [live,decide_eq_true_eq] at hn
      have step : score w q ≤ 0 := missing (by omega)
      omega

/-- After arbitrary deletions, pay for the lost rows using the four
incidence second moments of the original family. -/
theorem robust {w : Nat → Nat} {K R : Nat} (cap : ∀ x, w x ≤ K)
    (V : List Nat) (deleted : Nat → Bool) (E : List Quad)
    (cost : 4*(V.filter deleted).length * Moment.total V E ≤ R^2) :
    let survives := fun q => !(decide (Moment.Hits (V.filter deleted) q))
    (E.map (score w)).sum ≤
      5*(K:Int)^2*((((E.filter (live w)).filter survives).length + R : Nat) : Int) := by
  classical
  intro survives
  let L := E.filter (live w)
  let H := L.filter (fun q => !(survives q))
  have sub : H.Sublist E := List.filter_sublist.trans List.filter_sublist
  have mono (f : Quad → Nat) (V : List Nat) : Moment.squares V H f ≤ Moment.squares V E f := by
    unfold Moment.squares
    induction V with
    | nil => simp
    | cons x V ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.pow_le_pow_left (sub.filter _).length_le _) ih
  have bd : Moment.total V H ≤ Moment.total V E :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (mono _ V) (mono _ V)) (mono _ V)) (mono _ V)
  have h := Moment.cover V H deleted (by
    intro q hq
    simpa [survives] using (List.mem_filter.mp hq).2)
  have hR : H.length ≤ R := by
    have := Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ bd) cost)
    exact Nat.le_of_not_gt fun g => Nat.not_lt_of_ge this (Nat.pow_lt_pow_left g (by decide))
  have splitLen (l : List Quad) :
      l.length = (l.filter survives).length + (l.filter (fun q => !(survives q))).length := by
    induction l with
    | nil => rfl
    | cons q l ih => cases hq : survives q <;> simp [hq] <;> omega
  refine Int.le_trans (supply cap E) ?_
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (by decide) (Int.sq_nonneg _))
  change (L.length : Int) ≤ ↑((L.filter survives).length + R)
  have : L.length = (L.filter survives).length + H.length := splitLen L
  omega

/-- An auxiliary centered statistic t on one vertex is on the scale K².
The corresponding log weight a is on the scale K. -/
def term (s a t : Int) := 2*t*a*(s-3*a) - t^2

private theorem term_upper (s a t K : Int) (h : a^2 ≤ K^2) :
    term s a t ≤ K^2*(s-3*a)^2 := by
  have sq := Int.sq_nonneg (a*(s-3*a)-t)
  have bd := Int.mul_le_mul_of_nonneg_right h (Int.sq_nonneg (s-3*a))
  unfold term
  grind

private theorem term_refined (s a t K : Int) (h : a^2 ≤ K^2) :
    term s a t + (if a = 0 then K^2*s^2 else 0) ≤ K^2*(s-3*a)^2 := by
  by_cases e : a = 0
  · have := Int.sq_nonneg t
    simp [e,term]
    omega
  · simpa [e] using term_upper s a t K h

def test (K a b c d t u v w : Int) :=
  let s := a+b+c+d
  term s a t + term s b u + term s c v + term s d w +
    3*K^2*(s^2-3*(a^2+b^2+c^2+d^2))

/-- The extra small prime gives a lower bound for all four weights
being present, with no hypothesis about near equality of the weights. -/
theorem test_le {a b c d K : Int} (t u v w : Int)
    (ha : a^2 ≤ K^2) (hb : b^2 ≤ K^2) (hc : c^2 ≤ K^2) (hd : d^2 ≤ K^2) :
    test K a b c d t u v w ≤
      if a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 then 0 else 16*K^4 := by
  let s := a+b+c+d
  let bonus (x : Int) := if x = 0 then K^2*s^2 else 0
  have step (x t : Int) (h : x^2 ≤ K^2) :
      term s x t + bonus x ≤ K^2*(s-3*x)^2 := term_refined s x t K h
  have eq :
      K^2*(s-3*a)^2 + K^2*(s-3*b)^2 + K^2*(s-3*c)^2 + K^2*(s-3*d)^2 +
      3*K^2*(s^2-3*(a^2+b^2+c^2+d^2)) = K^2*s^2 := by
    unfold s; grind
  have sum : test K a b c d t u v w +
      bonus a + bonus b + bonus c + bonus d ≤ K^2*s^2 := by
    have := step a t ha
    have := step b u hb
    have := step c v hc
    have := step d w hd
    dsimp only [test]
    rw [← show s = a+b+c+d from rfl]
    omega
  have pos := Int.mul_nonneg (Int.sq_nonneg K) (Int.sq_nonneg s)
  have nonneg (x) : 0 ≤ bonus x := by unfold bonus; split <;> omega
  have := nonneg a
  have := nonneg b
  have := nonneg c
  have := nonneg d
  split
  · rename_i h
    rcases h with e|e|e|e
    · have : bonus a = K^2*s^2 := ite_eq_left e
      omega
    · have : bonus b = K^2*s^2 := ite_eq_left e
      omega
    · have : bonus c = K^2*s^2 := ite_eq_left e
      omega
    · have : bonus d = K^2*s^2 := ite_eq_left e
      omega
  · have small : s^2 ≤ 16*K^2 := by
      have := four a b c d
      unfold s
      omega
    have h := Int.mul_le_mul_of_nonneg_left small (Int.sq_nonneg K)
    rw [show K^2*(16*K^2) = 16*K^4 by grind] at h
    omega

def markedScore (K : Nat) (w : Nat → Nat) (h : Nat → Int) (q : Quad) :=
  test K (w q.a) (w q.b) (w q.c) (w q.d) (h q.a) (h q.b) (h q.c) (h q.d)

theorem marked_supply {w : Nat → Nat} {K : Nat} (cap : ∀ x, w x ≤ K)
    (h : Nat → Int) (E : List Quad) :
    (E.map (markedScore K w h)).sum ≤ 16*(K:Int)^4*(E.filter (live w)).length := by
  have bound (x) : (w x:Int)^2 ≤ (K:Int)^2 := by
    rw [← Int.natCast_pow,← Int.natCast_pow]
    exact Int.ofNat_le.mpr (Nat.pow_le_pow_left (cap x) 2)
  induction E with
  | nil => simp
  | cons q E ih =>
    have step := test_le (h q.a) (h q.b) (h q.c) (h q.d)
      (bound q.a) (bound q.b) (bound q.c) (bound q.d)
    rw [List.map_cons,List.sum_cons,List.filter_cons]
    unfold markedScore at ih ⊢
    split
    · rename_i hy
      simp only [live,decide_eq_true_eq] at hy
      rw [ite_eq_right (by omega)] at step
      rw [List.length_cons,Int.natCast_add,Int.mul_add,Int.natCast_one,Int.mul_one]
      omega
    · rename_i hn
      simp only [live,decide_eq_true_eq] at hn
      rw [ite_eq_left (by omega)] at step
      omega

/-- On the list of small primes of one vertex, an admissible multiplier
takes a factor r at an included prime, and the complementary z elsewhere. -/
def share (r z : Nat) (L : List Nat) (d : Nat) : Nat :=
  (L.map fun p => if p ∣ d then r else z).prod

def separate (L D : List Nat) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, (∀ p ∈ L, p ∣ d ↔ p ∣ e) → d = e

theorem separate_squarefree {L D : List Nat}
    (squarefree : ∀ d ∈ D, 0 < d ∧ Conic.Squarefree d)
    (support : ∀ d ∈ D, ∀ p, Sieve.Prime p → p ∣ d → p ∈ L) :
    separate L D := by
  have one (d e : Nat) (hd : d ∈ D) (pr : ∀ p ∈ L, p ∣ d → p ∣ e) : d ∣ e := by
    obtain ⟨pos,sf⟩ := squarefree d hd
    obtain ⟨x,hx⟩ := Nat.gcd_dvd_left d e
    have xpos : 0 < x := Nat.pos_of_mul_pos_left (hx ▸ pos : 0 < d.gcd e * x)
    by_cases h : x = 1
    · rw [h,Nat.mul_one] at hx
      exact hx.symm ▸ Nat.gcd_dvd_right d e
    obtain ⟨p,hp,pdx⟩ := Representative.factor (show 1 < x by omega)
    have pd : p ∣ d := Nat.dvd_trans pdx ⟨d.gcd e, by rw [Nat.mul_comm x,hx.symm]⟩
    have pg := Nat.dvd_gcd pd (pr p (support d hd p hp pd) pd)
    have bad : p*p ∣ d := hx.symm ▸ Nat.mul_dvd_mul pg pdx
    have := sf p bad
    have := hp.1
    omega
  intro d hd e he same
  exact Nat.dvd_antisymm (one d e hd fun p h => (same p h).mp)
    (one e d he fun p h => (same p h).mpr)

private theorem split_share (r z p : Nat) (L D : List Nat) :
    (D.map (share r z (p::L))).sum =
    r * ((D.filter (fun d => decide (p ∣ d))).map (share r z L)).sum +
    z * ((D.filter (fun d => decide (¬p ∣ d))).map (share r z L)).sum := by
  induction D with
  | nil => simp
  | cons d D ih =>
    rw [List.map_cons, List.sum_cons,ih]
    have eq : share r z (p::L) d = (if p ∣ d then r else z) * share r z L d := by simp [share]
    by_cases h : p ∣ d <;> simp [eq,h,Nat.mul_add] <;> omega

/-- The sum over an arbitrary set of distinct prime patterns is at most
the mass of all patterns. This is (284) with denominators cleared. -/
theorem share_sum (r z : Nat) (L D : List Nat) (hd : D.Nodup) (hs : separate L D) :
    (D.map (share r z L)).sum ≤ (r+z)^L.length := by
  induction L generalizing D with
  | nil =>
    cases D with
    | nil => simp
    | cons d D =>
      cases D with
      | nil => simp [share]
      | cons e D =>
        have he : d = e := hs d (.head _) e (by simp) (by simp)
        exact False.elim ((List.nodup_cons.mp hd).1 (by simp [he]))
  | cons p L ih =>
    have step (P : Nat → Prop) [DecidablePred P]
        (same : ∀ d e, P d → P e → (p ∣ d ↔ p ∣ e)) :
        ((D.filter (fun d => decide (P d))).map (share r z L)).sum ≤ (r+z)^L.length := by
      apply ih _ (hd.filter _)
      intro d h e k he
      obtain ⟨hd,hp⟩ := List.mem_filter.mp h
      obtain ⟨he',hq⟩ := List.mem_filter.mp k
      apply hs d hd e he'
      intro q hq'
      rcases List.mem_cons.mp hq' with rfl|h'
      · exact same d e (of_decide_eq_true hp) (of_decide_eq_true hq)
      · exact he q h'
    rw [split_share,List.length_cons,Nat.pow_succ,Nat.mul_comm _ (r+z), Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (step (fun d => p ∣ d) (by grind)))
      (Nat.mul_le_mul_left _ (step (fun d => ¬p ∣ d) (by grind)))

private theorem merge {a b c u v w : Nat} (ha : a^2 ≤ b*c) (hu : u^2 ≤ v*w) :
    (a+u)^2 ≤ (b+v)*(c+w) := by
  have middle : 2*a*u ≤ b*w + v*c := by
    have hh := Nat.mul_le_mul ha hu
    have sq : (2*a*u)^2 ≤ (b*w+v*c)^2 := by
      have low := Nat.mul_le_mul_left 4 hh
      have s : 4*(b*w)*(v*c) ≤ (b*w+v*c)^2 := by
        rcases Nat.le_total (b*w) (v*c) with h|h
        · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
          rw [e]
          grind
        · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
          rw [e]
          grind
      grind
    exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge sq (Nat.pow_lt_pow_left h (by decide))
  grind

/-- Degree recombination at a vertex. The contributions f and costs g
are scaled to make f(d)^2 ≤ share(d) * g(d). -/
theorem recombine (r z : Nat) (L D : List Nat) (hd : D.Nodup) (hs : separate L D)
    (f g : Nat → Nat) (bound : ∀ d ∈ D, f d ^ 2 ≤ share r z L d * g d) :
    (D.map f).sum^2 ≤ (r+z)^L.length * (D.map g).sum := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (share_sum r z L D hd hs))
  clear hd hs
  induction D with
  | nil => simp
  | cons d D ih =>
    simp only [List.map_cons,List.sum_cons]
    exact merge (bound d (.head _)) (ih fun t h => bound t (List.mem_cons_of_mem _ h))

end Erdos1206.FourLabels

namespace Erdos1206.PrimeLinks
open Collisions

/-- For any common divisor, divisibility of three entries forces the fourth. -/
theorem not_three {N : Nat} {q : Quad} (hg : Good N q) (m : Nat) :
    multiplicity m q ≠ 3 := by
  have one {a b c d : Nat} (e : a^3+b^3=c^3+d^3)
      (ha : m ∣ a) (hc : m ∣ c) (hd : m ∣ d) : m ∣ b := by
    have pow3 {x : Nat} (h : m ∣ x) : m^3 ∣ x^3 := by
      obtain ⟨y,rfl⟩ := h
      rw [Nat.mul_pow]
      exact Nat.dvd_mul_right _ _
    apply CubeFactors.cube_dvd
    rw [Nat.dvd_add_iff_right (pow3 ha),e]
    exact Nat.dvd_add (pow3 hc) (pow3 hd)
  have e := hg.2.2.2.2.2
  have e' : q.b^3+q.a^3=q.c^3+q.d^3 := by rwa [Nat.add_comm]
  have e'' : q.d^3+q.c^3=q.a^3+q.b^3 := by rw [Nat.add_comm,e]
  have := one e
  have := one e'
  have := one e.symm
  have := one e''
  unfold multiplicity
  split <;> split <;> split <;> split <;> first | decide | solve_by_elim | grind

end Erdos1206.PrimeLinks
