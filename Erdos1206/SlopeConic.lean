import Erdos1206.LocalSlope
import Erdos1206.Sieve

/-!
R104. The passage from a cube row to the diagonal conic of its slope,
used in (401), and the local facts about slot lines modulo a divisor.
A row a^3+b^3 = c^3+d^3 with pair sums q*z, p*z and differences
x = a-b, y = c-d lies on 3q x^2 - 3p y^2 - (p^3-q^3) z^2 = 0.
-/
namespace Erdos1206.PrefixTree.SlopeConic
open LocalSlope

variable {a b c d p q z x y l k : Int}

/-- Twice an entry is the pair sum plus or minus the difference, and the
cube sum is s(s^2+3x^2)/4. -/
theorem cube_pair (a b : Int) :
    4*(a^3+b^3) = (a+b)*((a+b)^2 + 3*(a-b)^2) := by grind

/-- A row of slope p/q lies on the conic of that slope (z ≠ 0). -/
theorem row_cone (row : a^3+b^3 = c^3+d^3) (s : a+b = q*z) (t : c+d = p*z)
    (hz : z ≠ 0) :
    onCone (3*q) (-(3*p)) (-(p^3-q^3)) (a-b) (c-d) z := by
  unfold onCone
  have h4 : (q*z)*((q*z)^2 + 3*(a-b)^2) = (p*z)*((p*z)^2 + 3*(c-d)^2) := by
    rw [← s, ← t, ← cube_pair, ← cube_pair, row]
  have h5 : z*(3*q*(a-b)^2 - 3*p*(c-d)^2 - (p^3-q^3)*z^2) = 0 := by grind
  rcases Int.mul_eq_zero.mp h5 with h | h
  · exact absurd h hz
  · grind

/-- First slot line x = ±q z modulo l: the restricted equation of (401). -/
theorem first_slot (cone : onCone (3*q) (-(3*p)) (-(p^3-q^3)) x y z)
    (e : x = q*z + l*k ∨ x = -(q*z) + l*k) :
    l ∣ 3*p*y^2 - (4*q^3-p^3)*z^2 := by
  unfold onCone at cone
  rcases e with e | e
  · exact ⟨3*q*(2*q*z*k + l*k^2), by subst e; grind⟩
  · exact ⟨3*q*(-2*q*z*k + l*k^2), by subst e; grind⟩

/-- Second slot line y = ±p z modulo l. -/
theorem second_slot (cone : onCone (3*q) (-(3*p)) (-(p^3-q^3)) x y z)
    (e : y = p*z + l*k ∨ y = -(p*z) + l*k) :
    l ∣ 3*q*x^2 - (4*p^3-q^3)*z^2 := by
  unfold onCone at cone
  rcases e with e | e
  · exact ⟨3*p*(2*p*z*k + l*k^2), by subst e; grind⟩
  · exact ⟨3*p*(-2*p*z*k + l*k^2), by subst e; grind⟩

/-- If l ∣ p, the first slot line forces l ∣ 4 q^3 z^2 (so l ∣ z, then l ∣ x,
when l is a prime coprime to 2q): the reduction is the singular point
(0:1:0). -/
theorem first_slot_p (cone : onCone (3*q) (-(3*p)) (-(p^3-q^3)) x y z)
    (hp : l ∣ p) (e : x = q*z + l*k ∨ x = -(q*z) + l*k) :
    l ∣ 4*q^3*z^2 := by
  have h := first_slot cone e
  obtain ⟨r, hr⟩ := hp
  subst hr
  have : 4*q^3*z^2 = -(3*(l*r)*y^2 - (4*q^3-(l*r)^3)*z^2) + l*(3*r*y^2 + l^2*r^3*z^2) := by
    grind
  rw [this]
  exact Int.dvd_add (Int.dvd_neg.mpr h) (Int.dvd_mul_right _ _)

/-- At the singular reduction l ∣ x, l ∣ z the conic forces l^2 ∣ 3p y^2;
for a prime l > 3 not dividing y this is l^2 ∣ p, so the singular primes of
a slot multiply to at most √p, as claimed in (401). -/
theorem singular_square (cone : onCone (3*q) (-(3*p)) (-(p^3-q^3)) x y z)
    (hx : l ∣ x) (hz : l ∣ z) : l^2 ∣ 3*p*y^2 := by
  unfold onCone at cone
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hz
  subst hu hv
  exact ⟨3*q*u^2 - (p^3-q^3)*v^2, by grind⟩

/-- On the first slot line, l ∣ x alone gives l ∣ q*z. This rules out
(0:0:1) when q is a unit. -/
theorem slot_misses_vertex (e : x = q*z + l*k ∨ x = -(q*z) + l*k)
    (hx : l ∣ x) : l ∣ q*z := by
  rcases e with e | e
  · have : q*z = x - l*k := by grind
    rw [this]; exact Int.dvd_sub hx (Int.dvd_mul_right _ _)
  · have : q*z = -(x - l*k) := by grind
    rw [this]; exact Int.dvd_neg.mpr (Int.dvd_sub hx (Int.dvd_mul_right _ _))

section
variable {r : Nat}

private theorem unit (hr : Sieve.Prime r) {v : Int} (hn : ¬ (r : Int) ∣ v) :
    r.Coprime v.natAbs := by
  rw [Int.ofNat_dvd_left] at hn
  exact Nat.gcd_eq_one_iff.mpr fun d hd dv =>
    (hr.2 d hd).resolve_right (fun e => hn (e ▸ dv))

/-- Cancel the two units at once, also for composite moduli. -/
theorem singular_cancel (cone : onCone (3*q) (-(3*p)) (-(p^3-q^3)) x y z)
    (hx : (r : Int) ∣ x) (hz : (r : Int) ∣ z)
    (h3 : r.Coprime 3) (hy : r.Coprime y.natAbs) : r^2 ∣ p.natAbs := by
  have h := singular_square cone hx hz
  rw [← Int.natCast_pow,Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow] at h
  exact (h3.pow_left 2).dvd_of_dvd_mul_left
    (((hy.pow_left 2).pow_right 2).dvd_of_dvd_mul_right h)

/-- At a prime of p on the first line the point is necessarily singular.
For a primitive triple it forces the square into the numerator. -/
theorem first_prime (hr : Sieve.Prime r) (big : 3 < r)
    (cone : onCone (3*q) (-(3*p)) (-(p^3-q^3)) x y z)
    (hp : (r : Int) ∣ p) (hq : ¬ (r : Int) ∣ q)
    (e : x = q*z + r*k ∨ x = -(q*z) + r*k)
    (prim : (r : Int) ∣ x → (r : Int) ∣ z → ¬ (r : Int) ∣ y) :
    (r : Int) ∣ z ∧ (r : Int) ∣ x ∧ r^2 ∣ p.natAbs := by
  have h := first_slot_p cone hp e
  have c2 : r.Coprime 2 := unit hr (v := 2) (by
    rw [Int.ofNat_dvd_left]; intro d
    have := Nat.le_of_dvd (by decide : 0 < (2:Int).natAbs) d
    omega)
  have c3 : r.Coprime 3 := unit hr (v := 3) (by
    rw [Int.ofNat_dvd_left]; intro d
    have := Nat.le_of_dvd (by decide : 0 < (3:Int).natAbs) d
    omega)
  rw [Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
    Nat.pow_two z.natAbs] at h
  have hz : (r : Int) ∣ z := Int.ofNat_dvd_left.mpr ((hr.split
    (((c2.pow_right 2).mul_right ((unit hr hq).pow_right 3)).dvd_of_dvd_mul_left h)).elim id id)
  have hx : (r : Int) ∣ x := by
    rcases e with e|e <;> rw [e]
    · exact Int.dvd_add (Int.dvd_mul_of_dvd_right hz) (Int.dvd_mul_right _ _)
    · exact Int.dvd_add (Int.dvd_neg.mpr (Int.dvd_mul_of_dvd_right hz)) (Int.dvd_mul_right _ _)
  exact ⟨hz,hx,singular_cancel cone hx hz c3 (unit hr (prim hx hz))⟩

theorem second_prime (hr : Sieve.Prime r) (big : 3 < r)
    (cone : onCone (3*q) (-(3*p)) (-(p^3-q^3)) x y z)
    (hq : (r : Int) ∣ q) (hp : ¬ (r : Int) ∣ p)
    (e : y = p*z + r*k ∨ y = -(p*z) + r*k)
    (prim : (r : Int) ∣ y → (r : Int) ∣ z → ¬ (r : Int) ∣ x) :
    (r : Int) ∣ z ∧ (r : Int) ∣ y ∧ r^2 ∣ q.natAbs := by
  apply first_prime hr big _ hq hp e prim
  unfold onCone at *
  grind

/-- Combine the local losses of one slot without counting a prime twice. -/
theorem square_product {L : List Nat} {n : Nat} (nd : L.Nodup)
    (sq : ∀ l ∈ L, Sieve.Prime l ∧ l^2 ∣ n) : L.prod^2 ∣ n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨out,nu⟩ := List.nodup_cons.mp nd
    obtain ⟨pa,da⟩ := sq a (.head _)
    have sub := fun b hb => sq b (List.mem_cons_of_mem a hb)
    have cop : a.Coprime L.prod := by
      clear ih nu nd sq
      induction L with
      | nil => simp
      | cons b L ih =>
        rw [List.prod_cons]
        apply Nat.Coprime.mul_right _ (ih (fun h => out (.tail _ h))
          (fun c hc => sub c (.tail _ hc)))
        apply Nat.gcd_eq_one_iff.mpr
        intro d h k
        rcases pa.2 d h with e|rfl
        · exact e
        · exact absurd (pa.eq (sub b (.head _)).1 k) (fun e => out (List.mem_cons.mpr (.inl e)))
    rw [List.prod_cons,Nat.mul_pow]
    exact ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd da (ih nu sub)

end
end Erdos1206.PrefixTree.SlopeConic
