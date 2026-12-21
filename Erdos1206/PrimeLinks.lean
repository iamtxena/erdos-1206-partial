import Erdos1206.Inert

/-! A mixed collision at a large prime has one entry in the new layer.
The proof separates linear and quadratic factors modulo p³, with a
longer range at primes congruent to 2 modulo 3. -/
namespace Erdos1206.PrimeLinks
open Sieve Collisions

variable {p X : Nat} {x y : Int}

def Range (p X : Nat) := 2*X < p^3 ∧ (3*X^2 < p^3 ∨ p%3 = 2)

private theorem cop (hp : Prime p) (h : ¬ (p:Int) ∣ x) : p.Coprime x.natAbs := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd hx
  exact (hp.2 d hd).resolve_right (fun e => h (Int.ofNat_dvd_left.mpr (e ▸ hx)))

private theorem split (hp : Prime p) (h : (p:Int) ∣ x*y) : (p:Int) ∣ x ∨ (p:Int) ∣ y := by
  rw [Int.ofNat_dvd_left,Int.natAbs_mul] at h
  exact (hp.split h).imp Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr

private theorem sq (x : Int) : x^2 = x*x := by grind

private theorem abs_sq (x : Int) : (↑(x.natAbs^2) : Int) = x^2 := by
  rw [Nat.pow_two,Int.natAbs_mul_self,sq]

private theorem factor (hp : Prime p) (hb : 5 ≤ p) (hx : ¬(p:Int) ∣ x)
    (hq : (p:Int) ∣ x^2-x*y+y^2) : (¬ (p:Int) ∣ x+y) ∧ p%3 ≠ 2 := by
  have prod : ¬ (p:Int) ∣ 3*x^2 := by
    intro h
    have nd : ¬ (p:Int) ∣ 3 := fun e => by
      have := Nat.le_of_dvd (by decide : 0 < 3) (Int.natCast_dvd_natCast.mp e)
      omega
    have h2 := (split hp h).resolve_left nd
    rw [sq] at h2
    exact hx ((split hp h2).elim id id)
  have no : ¬ (p:Int) ∣ x+y := by
    intro hd
    apply prod
    rw [show 3*x^2 = (x^2-x*y+y^2)+(x+y)*(2*x-y) by grind]
    exact Int.dvd_add hq (Int.dvd_mul_of_dvd_left hd)
  refine ⟨no,fun hi => ?_⟩
  have hh : p ∣ 3*(x-y).natAbs^2 + (x+y).natAbs^2 := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_add,Int.natCast_mul,abs_sq,abs_sq]
    rw [show (↑(3:Nat) : Int)*(x-y)^2+(x+y)^2 = 4*(x^2-x*y+y^2) by push_cast; grind]
    exact Int.dvd_mul_of_dvd_right hq
  exact no (Int.ofNat_dvd_left.mpr (Inert.anisotropic hp hb hi hh).2)

private theorem obstruction (hp : Prime p) (hb : 5 ≤ p) (hr : Range p X)
    (bx : x.natAbs ≤ X) (by' : y.natAbs ≤ X) (ne : x+y ≠ 0)
    (hd : (↑(p^3) : Int) ∣ x^3+y^3) : (p:Int) ∣ x := by
  apply Classical.byContradiction
  intro hx
  have fact : x^3+y^3 = (x+y)*(x^2-x*y+y^2) := by grind
  have d : p^3 ∣ (x+y).natAbs*(x^2-x*y+y^2).natAbs := by
    rw [fact,Int.ofNat_dvd_left,Int.natAbs_mul] at hd
    exact hd
  by_cases hq : (p:Int) ∣ x^2-x*y+y^2
  · obtain ⟨no,hi⟩ := factor hp hb hx hq
    have big := (cop hp no).pow_left 3 |>.dvd_of_dvd_mul_left d
    have nz : x^2-x*y+y^2 ≠ 0 := by
      intro h
      have hz : (2*x-y)^2 + 3*y^2 = 0 := by grind
      have := Int.sq_nonneg (2*x-y)
      have := Int.sq_nonneg y
      have hy : y^2 = 0 := by omega
      have hy' : y = 0 := by rw [sq] at hy; exact (Int.mul_eq_zero.mp hy).elim id id
      rw [hy'] at h
      have hx' : x*x = 0 := by simpa [sq] using h
      exact hx (by rw [(Int.mul_eq_zero.mp hx').elim id id]; exact Int.dvd_zero _)
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) big
    have h1 := Int.natAbs_add_le (x^2-x*y) (y^2)
    have h2 := Int.natAbs_sub_le (x^2) (x*y)
    rw [Int.natAbs_pow] at h1
    rw [Int.natAbs_pow,Int.natAbs_mul] at h2
    have h3 := Nat.pow_le_pow_left bx 2
    have h4 := Nat.pow_le_pow_left by' 2
    have h5 : x.natAbs*y.natAbs ≤ X^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul bx by'
    have h6 := hr.2.resolve_right hi
    omega
  · have big := (cop hp hq).pow_left 3 |>.dvd_of_dvd_mul_right d
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) big
    have := Int.natAbs_add_le x y
    have := hr.1
    omega

private theorem pair (hp : Prime p) (hb : 5 ≤ p) (hr : Range p X)
    {a b : Int} (ha : (p:Int) ∣ a) (hc : (p:Int) ∣ b)
    (bx : x.natAbs ≤ X) (by' : y.natAbs ≤ X) (ne : x+y ≠ 0)
    (eq : a^3+b^3+(x^3+y^3) = 0) : (p:Int) ∣ x ∧ (p:Int) ∣ y := by
  have hd : (↑(p^3) : Int) ∣ x^3+y^3 := by
    rw [show x^3+y^3 = -(a^3+b^3) by omega,Int.dvd_neg,Int.natCast_pow]
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hc
    exact ⟨u^3+v^3,by grind⟩
  exact ⟨obstruction hp hb hr bx by' ne hd,obstruction hp hb hr by' bx
    (by rwa [Int.add_comm]) (by rwa [Int.add_comm])⟩


private def indicator (p : Nat) (x : Int) := if (p:Int) ∣ x then 1 else 0

private theorem signed (hp : Prime p) (hb : 5 ≤ p) (hr : Range p X)
    {a b c d : Int} (ha : a.natAbs ≤ X) (hc : b.natAbs ≤ X)
    (he : c.natAbs ≤ X) (hf : d.natAbs ≤ X)
    (ab : a+b ≠ 0) (ac : a+c ≠ 0) (ad : a+d ≠ 0) (bc : b+c ≠ 0)
    (bd : b+d ≠ 0) (cd : c+d ≠ 0) (eq : a^3+b^3+(c^3+d^3) = 0) :
    let k := indicator p a + indicator p b + indicator p c + indicator p d
    k ≤ 1 ∨ k = 4 := by
  have two {x y u v : Int} (bu : u.natAbs ≤ X) (bv : v.natAbs ≤ X) (ne : u+v ≠ 0)
      (e : x^3+y^3+(u^3+v^3) = 0) :
      indicator p x + indicator p y ≤ 1 ∨
      indicator p x + indicator p y + indicator p u + indicator p v = 4 := by
    by_cases h : (p:Int) ∣ x
    · by_cases g : (p:Int) ∣ y
      · obtain ⟨hu,hv⟩ := pair hp hb hr h g bu bv ne e
        simp [indicator,h,g,hu,hv]
      · simp [indicator,h,g]
    · by_cases g : (p:Int) ∣ y <;> simp [indicator,h,g]
  have t1 := two (x := a) (y := b) he hf cd eq
  have t2 := two (x := a) (y := c) hc hf bd (by omega)
  have t3 := two (x := a) (y := d) hc he bc (by omega)
  have t4 := two (x := b) (y := c) ha hf ad (by omega)
  have t5 := two (x := b) (y := d) ha he ac (by omega)
  have t6 := two (x := c) (y := d) ha hc ab (by omega)
  omega

/-- Count endpoints divisible by p, including both middle slots. -/
def multiplicity (p : Nat) (q : Quad) :=
  (if p ∣ q.a then 1 else 0) + (if p ∣ q.b then 1 else 0) +
  (if p ∣ q.c then 1 else 0) + (if p ∣ q.d then 1 else 0)

/-- If two entries are in the p layer, the whole row is divisible by p.
For mixed rows only a single new vertex can participate. -/
theorem one_or_all (hp : Prime p) (hb : 5 ≤ p) (hr : Range p X)
    {q : Quad} (hg : Good X q) : multiplicity p q ≤ 1 ∨ multiplicity p q = 4 := by
  obtain ⟨h1,h2,h3,h4,h5,e⟩ := hg
  have t := signed hp hb hr (a := q.a) (b := q.b) (c := -(q.c:Int)) (d := -(q.d:Int))
    (by rw [Int.natAbs_natCast];omega) (by rw [Int.natAbs_natCast];omega)
    (by rw [Int.natAbs_neg,Int.natAbs_natCast];omega)
    (by rw [Int.natAbs_neg,Int.natAbs_natCast];omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by
      have h := congrArg (fun x : Nat => (x:Int)) e
      push_cast at h
      grind)
  simpa only [indicator,Int.dvd_neg,Int.natCast_dvd_natCast,multiplicity] using t

end Erdos1206.PrimeLinks
