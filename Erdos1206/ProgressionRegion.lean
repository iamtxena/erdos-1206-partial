import Erdos1206.ProgressionChoice
import Erdos1206.ExactMinimum

/-!
Sharp real constraints on the normalized gap and an upper and lower
envelope for the second parameter. The conic also forces a pair of
Eisenstein norms, with an explicit bound for the shortest vector.
-/

namespace Erdos1206.ProgressionRegion
open Collisions ProgressionCount ProgressionRays

variable {N W H n J m p q g : Nat} {w : Quad}

/-- If an increasing quadratic dominates a linear polynomial with
nonnegative coefficients at b, it still does so at any larger B. -/
private theorem extend {b B a c d : Nat} (h : c*b+d < a*b^2) (hb : b ≤ B) :
    c*B+d < a*B^2 := by
  have hp : 0 < b := by
    by_cases hz : b = 0
    · simp [hz] at h
    · omega
  have h1 := Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_lt_of_le hp hb)
  have h2 := Nat.mul_le_mul_left d hb
  have h3 := Nat.mul_le_mul_left (a*b*B) hb
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  grind

/-- All tests are strict. The n cutoff comes from the extremal real
configuration a = 0, c = d. -/
def Region (H n J : Nat) :=
  (H+2*n)^3 < 4*H^3 ∧
  4*n^3+6*n*J < 6*H*J ∧
  3*(H+2*n)*J + 6*n^2*H + 8*n^3 < 3*n*H^2

private theorem gap_cube (h : Good N w) (hl : Label m n J w) :
    (w.b+2*m^2*n)^3 < 4*w.b^3 := by
  obtain ⟨ha,hac,hcd,hdb,_,he⟩ := h
  have id : (w.c+w.d)^3 + 3*(w.c+w.d)*(w.d-w.c)^2 = 4*(w.c^3+w.d^3) := by
    have hh : w.c+(w.d-w.c) = w.d := by omega
    grind
  have pos := Nat.pow_pos (n := 3) ha
  have lo : w.a ≤ w.b+2*m^2*n := by omega
  have h1 := Nat.mul_le_mul_left (w.a^2) lo
  have h2 := Nat.mul_le_mul_left w.a (Nat.pow_le_pow_left lo 2)
  rw [hl.gap,← he] at id
  grind

theorem region (h : On N W n J (m,w)) (hn : 0 < n) (hj : 0 < J)
    (hb : w.b ≤ m^2*H) : Region H n J := by
  have hl : Label m n J w := h.label
  have hm : 0 < m := h.pos
  have ha : Good N w := h.good
  have hg := gap_cube ha hl
  obtain ⟨ha,hac,hcd,hdb,_,_⟩ := ha
  have hf : 3*(w.a+w.b)*J = n*(4*n^2*m^2+3*(coord (m,w)).y^2) := h.balance hn
  refine ⟨?_,?_,?_⟩
  · have hh : w.b*(m^2*(H+2*n)) ≤ (w.b+2*m^2*n)*(m^2*H) := by
      have := Nat.mul_le_mul_left (2*m^2*n) hb
      grind
    have h1 := Nat.pow_le_pow_left hh 3
    have h2 := Nat.mul_lt_mul_of_pos_right hg (Nat.pow_pos (n := 3)
      (Nat.lt_of_lt_of_le (show 0 < w.b by omega) hb))
    apply Nat.lt_of_mul_lt_mul_left (a := w.b^3*m^6)
    grind
  · have hh : w.a+w.b+2*m^2*n < 2*(m^2*H) := by have := hl.gap; omega
    have h1 := Nat.mul_lt_mul_of_pos_right hh hj
    apply Nat.lt_of_mul_lt_mul_left (a := m^2)
    grind
  · have rem := hl.rem
    rw [hl.gap,h.diffs.2] at rem
    change (w.b-w.a)^2 = (m*(coord (m,w)).y)^2 + _ + _ at rem
    have h1 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (show w.b-w.a < w.b by omega) (by decide : 2 ≠ 0)) hn
    have h2 := congrArg (3*n * ·) rem
    have h3 := congrArg (m^2 * ·) hf
    have h4 : ((3*J+6*n^2)*m^2)*w.b + (6*n*J+8*n^3)*m^4 < (3*n)*w.b^2 := by
      grind
    have := extend h4 hb
    apply Nat.lt_of_mul_lt_mul_left (a := m^4)
    grind

/-- Transfer a progression conic to the ordinary slope conic with
coordinates (n x, n y, g m), allowing a common divisor d to be removed. -/
theorem transfer {d r t : Nat} (h : On N W n J (m,w))
    (hn : 0 < n) (hg : 0 < g) (hq : g*q = J) (hp : g*p = J+2*n^2)
    (hd : 0 < d) (hr : d*r = n) (ht : d*t = g) :
    q < p ∧ 3*q*(r*(coord (m,w)).x)^2+q^3*(t*m)^2
      = 3*p*(r*(coord (m,w)).y)^2+p^3*(t*m)^2 := by
  have lt : q < p := Nat.lt_of_mul_lt_mul_left
    (show g*q < g*p by have := Nat.pow_pos (n := 2) hn; omega)
  let C := 2*g*(p^2+p*q+q^2)
  have hc : g*C = 8*n^4+12*J*n^2+6*J^2 := by
    rw [show g*C = 2*((g*p)^2+(g*p)*(g*q)+(g*q)^2) by unfold C; grind,hp,hq]
    grind
  have he := h.eqn hg hq hp hc
  change 3*q*(coord (m,w)).x^2 = 3*p*(coord (m,w)).y^2+C*m^2 at he
  have h1 : g*p = g*q+2*n^2 := by omega
  have h2 : g^2*p^3 = g^2*q^3+n^2*C := by
    have := congrArg (g*(p^2+p*q+q^2) * ·) h1
    unfold C
    grind
  refine ⟨lt,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hd)
  have h3 := congrArg (n^2 * ·) he
  have h4 := congrArg (· * m^2) h2
  have h5 := congrArg (· ^ 2) hr
  have h6 := congrArg (· ^ 2) ht
  grind

/-- The factor 6 is universal. Both p and q have to be norms. -/
theorem below {d r t : Nat} (h : On N W n J (m,w))
    (hn : 0 < n) (hg : 0 < g) (hq : g*q = J) (hp : g*p = J+2*n^2)
    (cop : p.Coprime q) (hd : 0 < d) (hr : d*r = n) (ht : d*t = g) :
    Eisenstein.Below p q (6*(r:Int)*W) := by
  obtain ⟨lt,he⟩ := transfer h hn hg hq hp hd hr ht
  have xp : 0 < (coord (m,w)).x := by
    have hh : Good N w := h.good
    have hx : w.b-w.a = m*(coord (m,w)).x := h.diffs.1
    unfold Good at hh
    exact Nat.pos_of_mul_pos_left (show 0 < m*(coord (m,w)).x by omega)
  have rp : 0 < r := Nat.pos_of_mul_pos_left (show 0 < d*r by omega)
  have x := Nat.mul_pos rp xp
  have u := congrArg (fun z : Nat => (z:Int)) he
  push_cast at u
  apply Eisenstein.Below.mono
    (Eisenstein.conic_lift (x := ↑(r*(coord (m,w)).x)) (y := ↑(r*(coord (m,w)).y))
      (t := ↑(t*m)) cop lt (by omega) (by push_cast; grind))
  have hb := Nat.mul_le_mul_left r h.bound
  rw [Int.mul_assoc,← Int.natCast_mul]
  omega


/-- Remove the square part of the scaling parameter before counting
local polar classes. No squarefreeness or primality hypothesis on u. -/
theorem square_at_u {u l v : Nat} (h : On N W n J (m,w))
    (hu : 0 < u) (hn : n = l*u) (hl : 0 < l) (hj : J = v*u^2)
    (cop : u.Coprime (3*l)) :
    u ∣ (coord (m,w)).x^2 ∧ u ∣ (coord (m,w)).y^2 := by
  let y := (coord (m,w)).y
  let x := (coord (m,w)).x
  have he : 3*(w.a+w.b)*J = n*(4*n^2*m^2+3*y^2) := h.balance
    (by rw [hn]; exact Nat.mul_pos hl hu)
  have he' : u*(3*(w.a+w.b)*v) = u*(4*l^3*u*m^2) + 3*l*y^2 := by
    apply Nat.eq_of_mul_eq_mul_left hu
    rw [hn,hj] at he
    grind
  have hy : u ∣ y^2 := by
    apply cop.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right u (4*l^3*u*m^2))).mpr
    rw [← he']
    exact Nat.dvd_mul_right _ _
  have hm : 0 < m := h.pos
  have hh := h.label.rem
  rw [h.diffs.1,h.diffs.2,hn,hj] at hh
  change (m*x)^2 = (m*y)^2 + 2*m^2*(l*u)*(w.c+w.d) + 2*m^4*(v*u^2) at hh
  refine ⟨?_,hy⟩
  change u ∣ x^2
  obtain ⟨t,ht⟩ := hy
  refine ⟨t + 2*l*(w.c+w.d) + 2*m^2*v*u,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hm)
  grind

/-- A necessary test for a parameter pair. The bound W controls
the outer difference divided by the step. -/
def Viable (H W : Nat) (z : Nat × Nat) :=
  let n := z.1
  let J := z.2
  Region H n J ∧ ∃ g p q d r t, 0 < g ∧ g*q = J ∧ g*p = J+2*n^2 ∧
    p.Coprime q ∧ 0 < d ∧ d*r = n ∧ d*t = g ∧ Eisenstein.Below p q (6*(r:Int)*W)

theorem viable (h : On N W n J (m,w)) (hn : 0 < n) (hj : 0 < J)
    (hb : w.b ≤ m^2*H) : Viable H W (n,J) := by
  let g := Nat.gcd (J+2*n^2) J
  let p := (J+2*n^2)/g
  let q := J/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hj
  have hp : g*p = J+2*n^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hq : g*q = J := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : p.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  let d := Nat.gcd n g
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hr : d*(n/d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ht : d*(g/d) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  exact ⟨region h hn hj hb,g,p,q,d,n/d,g/d,hg,hq,hp,cop,hd,hr,ht,
    below h hn hg hq hp cop hd hr ht⟩

open ProgressionAverage

/-- Count at the individual height m²H, over all steps up to B. -/
theorem filtered {B A T : Nat} (ex : Extract (B^2*H))
    (ht : FewDivisors (budget H (B*H)) T) (hT : 0 < T)
    (test : Count (Viable H (B*H)) A) :
    Count (fun i : Entry => 0 < i.1 ∧ i.1 ≤ B ∧ Good (i.1^2*H) i.2 ∧ Reduced i.1 i.2)
      (A*T^4 + 10*(B*H)*T^8) := by
  apply (count_by_labels (N := B^2*H) ht hT test).mono
  rintro ⟨m,w⟩ ⟨hm,hm',hw,hr⟩
  have bh : w.b ≤ m^2*H := hw.2.2.2.2.1
  have hb : Good (B^2*H) w := ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,
    Nat.le_trans bh (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm' 2)),hw.2.2.2.2.2⟩
  obtain ⟨n,J,hn,hj,hl⟩ := ex m hm w hb hr
  have hs := hl.size hw hm (Nat.le_refl (m^2*H))
  have hx : (w.b-w.a)/m ≤ B*H := by
    apply Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) bh))
    rw [Nat.pow_two,Nat.mul_assoc,Nat.mul_div_cancel_left _ hm]
    exact Nat.mul_le_mul_right _ hm'
  have h : On (B^2*H) (B*H) n J (m,w) := ⟨hm,hx,hb,hr,hl⟩
  exact ⟨n,J,⟨hn,by omega⟩,⟨hj,by omega⟩,viable h hn hj bh,h⟩

end Erdos1206.ProgressionRegion
