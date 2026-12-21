import Erdos1206.BranchCover
import Erdos1206.FiniteSlices
import Erdos1206.SortCheck

/-! Computable lists and tests for prime children. The connection to linkLoss
and the interpretation of marked sums are in the main module. -/
namespace Erdos1206.LayerCheck
open LogTickets Density Sieve SortCheck MinimalCover.Branch

def prime (p : Nat) := decide (1 < p ∧ ∀ d, d < p → d ∣ p → d = 1)

theorem isPrime {p : Nat} : prime p = true ↔ Prime p := by
  rw [prime,decide_eq_true_eq]
  constructor
  · rintro ⟨h,a⟩
    refine ⟨h,fun d hd => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < p) hd
    exact (Nat.lt_or_eq_of_le this).imp_left (fun lt => a d lt hd)
  · exact fun h => ⟨h.1,fun d lt hd => (h.2 d hd).resolve_right (Nat.ne_of_lt lt)⟩

def smooth (y X : Nat) := (List.range' 1 X).filter fun n =>
  decide (∀ p, p < n+1 → p ∣ n → y < p → prime p = false)

theorem smooth_eq (y X : Nat) : smooth y X = points (SmallFactors y) X := by
  classical
  unfold smooth points
  apply List.filter_congr
  intro n hn
  have pos := (List.mem_range'_1.mp hn).1
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro h p hp hd
    have := h p (Nat.lt_succ_of_le (Nat.le_of_dvd pos hd)) hd
    exact Nat.le_of_not_lt (fun lt => Bool.noConfusion ((isPrime.mpr hp).symm.trans (this lt)))
  · intro h p _ d lt
    exact Bool.eq_false_iff.mpr (fun pr => Nat.not_lt_of_ge (h p (isPrime.mp pr) d) lt)

def children (y z X : Nat) :=
  ((List.range' 1 X).filter (fun d => decide (y < d ∧ d ≤ z) && prime d)).map
    (fun d => (smooth y (X/d)).map (d * ·))

def conflict : List Nat → Bool
  | [a,b,c,d] => decide (a ≤ b ∧ c ≤ d ∧ a^3+b^3 = c^3+d^3 ∧ ¬(a = c ∧ b = d))
  | _ => false

def inside (V : List Nat) (Vs : Rows) (e : List Nat) :=
  conflict e && decide (e ⊆ V ∨ ∃ W ∈ Vs, e ⊆ W)

def cross (V : List Nat) (Vs : Rows) (e : List Nat) :=
  conflict e && decide (∃ b ∈ e, b ∈ Vs.flatten ∧ e ⊆ b::V)

def remove (V D : List Nat) := V.filter (fun x => !decide (x ∈ D))

noncomputable def test (V : List Nat) := incr V 0 && incr (ms 20 (sums V)) 0

noncomputable def separate (V : List Nat) (Vs : Rows) (D : List Nat) :=
  test (remove V D) && Vs.all (fun W => test (remove W D))

/-- The mask is only a proposed separator. We explicitly check its
acceptance on every old sum and rejection on every new probe. -/
noncomputable def mask (m : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ h => Nat.lor (Nat.shiftLeft 1 (x%m)) h) L

noncomputable def marked (L mods : List Nat) (x : Nat) : Bool :=
  mods.all fun m => (Nat.land (Nat.shiftRight (mask m L) (x%m)) 1).beq 1

noncomputable def separated (A B mods : List Nat) : Bool :=
  let mark := marked (sums A) mods
  (sums A).all mark && B.all (fun b => (b::A).all (fun a => !(mark (a^3+b^3))))

end Erdos1206.LayerCheck
