import Erdos1206.Collinear
import Erdos1206.Families

/-! Turning the signed cube identities into families of ordered natural
pairs. The chamber used here also certifies distinctness of all six bases. -/
namespace Erdos1206.Collinear
open Families

def row (a b c d e f : Int) : Family :=
  [((-b).toNat,a.toNat),((-c).toNat,d.toNat),((-e).toNat,f.toNat)]

def chamber (a b c d e f : Int) :=
  0 < -b ∧ -b < a ∧ a < -c ∧ -c < d ∧ d < -e ∧ -e < f

theorem row_valid {a b c d e f : Int} (h : chamber a b c d e f)
    (h1 : a^3+b^3 = c^3+d^3) (h2 : a^3+b^3 = e^3+f^3) :
    Valid (row a b c d e f) ∧ (bases (row a b c d e f)).Nodup := by
  let l := row a b c d e f
  unfold chamber at h
  have diff (p : Pair) (hp : p ∈ l) : (p.2 : Int)^3-(p.1 : Int)^3 = a^3+b^3 := by
    simp only [l,row,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> simp only [Int.toNat_of_nonneg (show 0 ≤ -b by omega),
      Int.toNat_of_nonneg (show 0 ≤ a by omega),Int.toNat_of_nonneg (show 0 ≤ -c by omega),
      Int.toNat_of_nonneg (show 0 ≤ d by omega),Int.toNat_of_nonneg (show 0 ≤ -e by omega),
      Int.toNat_of_nonneg (show 0 ≤ f by omega)] <;> grind
  refine ⟨⟨by simp [row],?_,?_⟩,?_⟩
  · intro p hp
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> dsimp <;> omega
  · intro p hp q hq
    have := diff p hp
    have := diff q hq
    right
    rw [← Int.natCast_inj]
    push_cast
    omega
  · simp [bases,row,ends]
    omega

def triple (p q R x y : Int) :=
  row (first p q R (2*x)) (second p q R (2*x))
    (first p q R (-x+3*y)) (second p q R (-x+3*y))
    (first p q R (-x-3*y)) (second p q R (-x-3*y))

def ordered (p q R x y : Int) :=
  chamber (first p q R (2*x)) (second p q R (2*x))
    (first p q R (-x+3*y)) (second p q R (-x+3*y))
    (first p q R (-x-3*y)) (second p q R (-x-3*y))

theorem triple_valid {p q R x y : Int} (hn : x^2+3*y^2 = p*q*R^2)
    (ho : ordered p q R x y) :
    Valid (triple p q R x y) ∧ (bases (triple p q R x y)).Nodup :=
  row_valid ho (rotation hn).1 (rotation hn).2

theorem family_valid (u v m l : Int) :
    let R := m^2+3*l^2
    let x := u*v*(m^2-3*l^2)
    let y := 2*u*v*m*l
    ordered (u^2) (v^2) R x y →
      Valid (triple (u^2) (v^2) R x y) ∧ (bases (triple (u^2) (v^2) R x y)).Nodup := by
  dsimp only
  exact triple_valid (by grind)

/-- Two triples with one common lower endpoint and eight different
upper endpoints. Both windows are contained in the bands at N = 6594. -/
def sample := [triple 39 37 2 75 7, triple 13 12 14 174 10]
def low : List Nat := [1810,2508,3112]
def high : List Nat := [3888,4094,4668,4814,4844,5040,6482,6594]

theorem sample_valid : ∀ l ∈ sample, Valid l ∧ (bases l).Nodup := by
  intro l hl
  simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl <;> apply triple_valid <;> first | decide +kernel | unfold ordered chamber; decide +kernel

theorem sample_counts :
    (low ++ high).Nodup ∧ (∀ v ∈ support sample, v ∈ low ++ high) ∧
    (∀ v ∈ low, (support sample).count v ≤ 2 ∧ 6594 < 4*v ∧ 2*v ≤ 6594) ∧
    (∀ v ∈ high, (support sample).count v ≤ 1 ∧ 6594 < 2*v ∧ v ≤ 6594) ∧
    (support sample).count 2508 = 2 ∧ cost sample = 4 := by
  decide +kernel

end Erdos1206.Collinear
