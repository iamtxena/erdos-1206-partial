import Erdos1206.Narrow

/-!
A cubic curve through the diagonal of the Fermat surface.
Before shifting x by 2v the two norm vectors are (x+3v,-v)
and (x,-v), with third factor 1 and common divisor 9v.
After the shift all four forms have positive coefficients.
-/
namespace Erdos1206.CubicSeed
open Collisions

def row (x v : Nat) : Quad :=
  ⟨x^3 + v*(8*x^2 + 20*x*v + 7*v^2),
   x^3 + v*(13*x^2 + 55*x*v + 84*v^2),
   x^3 + v*(10*x^2 + 40*x*v + 63*v^2),
   x^3 + v*(11*x^2 + 47*x*v + 70*v^2)⟩

theorem identity (x v : Nat) :
    (row x v).a^3 + (row x v).b^3 = (row x v).c^3 + (row x v).d^3 := by
  simp only [row]
  grind

/-- All four bases lie strictly between x³ and (x+5v)³. -/
theorem inside (x v : Nat) (hv : 0 < v) :
    let q := row x v
    x^3 < q.a ∧ q.a < q.c ∧ q.c < q.d ∧ q.d < q.b ∧ q.b < (x+5*v)^3 := by
  have hp := Nat.pow_pos (n := 3) hv
  simp only [row]
  grind

theorem same {v m : Nat} (x : Nat) (h : m ∣ v) : Narrow.Same m (x^3) (row x v) := by
  obtain ⟨i,rfl⟩ := h
  simp [Narrow.Same,row,Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- Every dilation is still a collision, with specified residue and
explicit height. There is no coprimality assumption. -/
theorem window {v m t : Nat} (x : Nat) (hv : 0 < v) (ht : 0 < t) (h : m ∣ v) :
    let q := Narrow.dil t (row x v)
    Good (t*(x+5*v)^3) q ∧ t*x^3 < q.a ∧ q.c < q.d ∧
      q.b < t*(x+5*v)^3 ∧ Narrow.Same m (t*x^3) q := by
  obtain ⟨ha,hac,hcd,hdb,hb⟩ := inside x v hv
  have hm {a : Nat} (he : a%m = x^3%m) : t*a%m = t*x^3%m := by
    rw [Nat.mul_mod,he,← Nat.mul_mod]
  obtain ⟨h1,h2,h3,h4⟩ := same x h
  have hl := Nat.mul_lt_mul_of_pos_left ha ht
  have hu := Nat.mul_lt_mul_of_pos_left hb ht
  have hc := Nat.mul_lt_mul_of_pos_left hcd ht
  refine ⟨⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hl,Nat.mul_lt_mul_of_pos_left hac ht,
    Nat.le_of_lt hc,Nat.mul_lt_mul_of_pos_left hdb ht,Nat.le_of_lt hu,?_⟩,
    hl,hc,hu,hm h1,hm h2,hm h3,hm h4⟩
  simp only [Narrow.dil,Nat.mul_pow,← Nat.mul_add,identity]

/-- In a progression of step m starting at r, take x = 1 mod m.
The block starts at any location indexed by j. -/
theorem block (r m j : Nat) (hr : 0 < r) (hm : 0 < m) :
    ∃ q, Good (r*(1+m*(j+5))^3) q ∧ r*(1+m*j)^3 < q.a ∧
      q.b < r*(1+m*(j+5))^3 ∧ Narrow.Same m r q := by
  obtain ⟨hq,ha,_,hb,hs⟩ := window (1+m*j) hm hr (Nat.dvd_refl _)
  have he : 1 + m*j + 5*m = 1 + m*(j+5) := by grind
  rw [he] at hq hb
  have hc : r*(1+m*j)^3%m = r%m := by
    rw [Nat.mul_mod,Nat.pow_mod,Nat.add_mul_mod_self_left,← Nat.pow_mod,
      Nat.one_pow,← Nat.mul_mod,Nat.mul_one]
  refine ⟨_,hq,ha,hb,?_⟩
  simpa only [Narrow.Same,hc] using hs

end Erdos1206.CubicSeed
