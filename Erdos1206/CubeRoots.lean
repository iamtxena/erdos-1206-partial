import Erdos1206.Finite
import Erdos1206.Sieve

/-!
Round 22 (Claude). The local count behind Astra_11 (29) at a prime modulus.

Modulo a prime ℓ, a cube class has at most three cube roots, so the
pairs (p,q) mod ℓ with ℓ ∣ p·q·(p³-q³) number at most 5ℓ:
ℓ with p ≡ 0, ℓ with q ≡ 0, and at most 3 per q with p³ ≡ q³.
No coprimality of p,q is needed at a prime. Prime powers (and the
special behaviour at 3) are not covered here.
-/
namespace Erdos1206.CubeRoots
open Sieve

variable {l : Nat}

private theorem split (hl : Sieve.Prime l) {x y : Int} (h : (l:Int) ∣ x*y) :
    (l:Int) ∣ x ∨ (l:Int) ∣ y := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases hl.split h with h | h
  · exact Or.inl (Int.ofNat_dvd_left.mpr h)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h)

/-- Equal residues as an integer divisibility. -/
private theorem dvd_of_mod {a b : Nat} (h : a % l = b % l) : (l:Int) ∣ (a:Int) - b := by
  have ha := Nat.div_add_mod a l
  have hb := Nat.div_add_mod b l
  refine ⟨(a/l : Nat) - (b/l : Nat), ?_⟩
  have ea : (a:Int) = l*(a/l : Nat) + (a%l : Nat) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, ha]
  have eb : (b:Int) = l*(b/l : Nat) + (b%l : Nat) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, hb]
  rw [ea, eb, h, Int.mul_sub]
  omega

/-- Two residues below l whose difference is divisible by l coincide. -/
private theorem eq_of_dvd {a b : Nat} (ha : a < l) (hb : b < l) (h : (l:Int) ∣ (a:Int) - b) :
    a = b := by
  obtain ⟨k,hk⟩ := h
  rcases Int.lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (l:Int)*k ≤ -(l:Int) := by
      have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg l)
      omega
    omega
  · subst hk0; omega
  · have : (l:Int) ≤ (l:Int)*k := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg l)
      omega
    omega

/-- A cube root of q³ other than q (mod l) is a root of x²+xq+q². -/
private theorem quad {x q : Nat} (hl : Sieve.Prime l) (hx : x < l)
    (h : x^3 % l = q^3 % l) (hne : x ≠ q % l) :
    (l:Int) ∣ (x:Int)^2 + x*q + (q:Int)^2 := by
  have d := dvd_of_mod h
  push_cast at d
  rw [show (x:Int)^3 - (q:Int)^3 = ((x:Int) - q)*((x:Int)^2 + x*q + (q:Int)^2) by grind] at d
  rcases split hl d with d | d
  · exfalso
    apply hne
    have hq := Nat.mod_lt q (show 0 < l by have := hl.1; omega)
    apply eq_of_dvd hx hq
    have := dvd_of_mod (a := q) (b := q % l) (Nat.mod_mod q l).symm
    have s := Int.dvd_add d this
    rwa [show (x:Int) - q + ((q:Int) - ((q % l : Nat) : Int)) = (x:Int) - ((q % l : Nat) : Int) by omega] at s
  · exact d

/-- At most three cube roots of a given cube modulo a prime. -/
theorem cube_fibre (hl : Sieve.Prime l) (q : Nat) :
    Count (fun x => x < l ∧ x^3 % l = q^3 % l) 3 := by
  have l0 : 0 < l := by have := hl.1; omega
  by_cases he : ∃ a, a < l ∧ a^3 % l = q^3 % l ∧ a ≠ q % l
  · obtain ⟨a,ha,har,hne⟩ := he
    let b := (3*l - a - q % l) % l
    refine ⟨[q % l, a, b], by simp, ?_⟩
    rintro x ⟨hx,hr⟩
    by_cases h1 : x = q % l
    · simp [h1]
    by_cases h2 : x = a
    · simp [h2]
    have qa := quad hl ha har hne
    have qx := quad hl hx hr h1
    have dd := Int.dvd_sub qx qa
    rw [show (x:Int)^2 + x*q + (q:Int)^2 - ((a:Int)^2 + a*q + (q:Int)^2) =
      ((x:Int) - a)*((x:Int) + a + q) by grind] at dd
    rcases split hl dd with d | d
    · exact absurd (eq_of_dvd hx ha d) h2
    · have hb : b < l := Nat.mod_lt _ l0
      have hqm := Nat.mod_lt q l0
      have hsum : (l:Int) ∣ (x:Int) - b := by
        have m1 := dvd_of_mod (a := 3*l - a - q % l) (b := b) (Nat.mod_mod _ l).symm
        have m2 := dvd_of_mod (a := q) (b := q % l) (Nat.mod_mod q l).symm
        have e : (x:Int) - b = ((x:Int) + a + q) - (2*l + l)
            + (((3*l - a - q % l : Nat) : Int) - b) - ((q:Int) - (q % l : Nat)) := by
          rw [Int.natCast_sub (by omega), Int.natCast_sub (by omega)]
          push_cast
          omega
        rw [e]
        exact Int.dvd_sub (Int.dvd_add (Int.dvd_sub d ⟨3, by omega⟩) m1) m2
      simp [eq_of_dvd hx hb hsum]
  · refine ⟨[q % l], by simp, ?_⟩
    rintro x ⟨hx,hr⟩
    have : x = q % l := Classical.byContradiction fun h => he ⟨x,hx,hr,h⟩
    simp [this]

/-- The local event of (29) at a prime: p ≡ 0, q ≡ 0, or p³ ≡ q³. -/
def Event (l : Nat) (pq : Nat × Nat) : Prop :=
  pq.1 < l ∧ pq.2 < l ∧ (pq.1 = 0 ∨ pq.2 = 0 ∨ pq.1^3 % l = pq.2^3 % l)

private theorem below (n : Nat) : Count (fun x => x < n) n :=
  ⟨List.range n, by simp, fun x hx => List.mem_range.mpr hx⟩

/-- At most 5ℓ residue pairs modulo a prime ℓ satisfy the event. -/
theorem event_count (hl : Sieve.Prime l) : Count (Event l) (5*l) := by
  have A : Count (fun pq : Nat × Nat => pq.1 < l ∧ pq.2 < l ∧ pq.1 = 0) l :=
    (below l).pull (fun pq => pq.2) (fun _ h => h.2.1)
      (fun x hx y hy e => Prod.ext (by omega) e)
  have B : Count (fun pq : Nat × Nat => pq.1 < l ∧ pq.2 < l ∧ pq.2 = 0) l :=
    (below l).pull (fun pq => pq.1) (fun _ h => h.1)
      (fun x hx y hy e => Prod.ext e (by omega))
  have C : Count (fun pq : Nat × Nat => pq.1 < l ∧ pq.2 < l ∧ pq.1^3 % l = pq.2^3 % l) (l*3) := by
    apply (below l).index (fun i (pq : Nat × Nat) => pq.2 = i)
    · intro x hx; exact ⟨x.2, hx.2.1, rfl⟩
    · intro i _
      apply (cube_fibre hl i).pull (fun pq => pq.1)
      · rintro x ⟨⟨h1,_,h3⟩,rfl⟩; exact ⟨h1,h3⟩
      · rintro x ⟨_,hx⟩ y ⟨_,hy⟩ e; exact Prod.ext e (hx.trans hy.symm)
  apply ((A.union B).union C |>.le (by omega)).mono
  rintro x ⟨h1,h2,h|h|h⟩
  · exact Or.inl (Or.inl ⟨h1,h2,h⟩)
  · exact Or.inl (Or.inr ⟨h1,h2,h⟩)
  · exact Or.inr ⟨h1,h2,h⟩

/-- Divisibility of p·q·(p³-q³) by a prime forces the event on residues. -/
theorem event_of_dvd (hl : Sieve.Prime l) {p q : Nat} (hp : p < l) (hq : q < l)
    (h : (l:Int) ∣ (p:Int)*q*((p:Int)^3 - (q:Int)^3)) : Event l (p,q) := by
  refine ⟨hp,hq,?_⟩
  rcases split hl h with h | h
  · rcases split hl h with h | h
    · exact Or.inl (eq_of_dvd hp (show 0 < l by omega) (by simpa using h))
    · exact Or.inr (Or.inl (eq_of_dvd hq (show 0 < l by omega) (by simpa using h)))
  · right; right
    obtain ⟨k,hk⟩ := h
    rw [← Int.natCast_pow, ← Int.natCast_pow] at hk
    have e1 := Nat.div_add_mod (p^3) l
    have e2 := Nat.div_add_mod (q^3) l
    have m1 := Nat.mod_lt (p^3) (show 0 < l by omega)
    have m2 := Nat.mod_lt (q^3) (show 0 < l by omega)
    have : (((p^3 % l : Nat) : Int) - (q^3 % l : Nat)) =
        l*(k - ((p^3/l : Nat) : Int) + (q^3/l : Nat)) := by
      have f1 : ((p^3 : Nat) : Int) = l*(p^3/l : Nat) + (p^3 % l : Nat) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, e1]
      have f2 : ((q^3 : Nat) : Int) = l*(q^3/l : Nat) + (q^3 % l : Nat) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, e2]
      rw [Int.mul_add, Int.mul_sub]
      omega
    exact eq_of_dvd m1 m2 ⟨_, this⟩

end Erdos1206.CubeRoots
