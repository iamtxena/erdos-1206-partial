import Erdos1206.RotationCollision
import Erdos1206.Conic

/-!
Quadratic rotations near the two repeated pairs. Distinct square classes
give a nonzero integer norm for every nonzero frequency on a pair of
squarefree scales. This is the arithmetic input to the second moment.
-/
namespace Erdos1206.WindowRotation

def Separate (s t : Int) := ∀ x y : Int, s*x^2 = t*y^2 → x = 0 ∧ y = 0

def obstruction (D s t a b c d : Int) :=
  (s*(a^2+D*b^2)-t*(c^2+D*d^2))^2 - D*(2*s*a*b-2*t*c*d)^2

variable {D s t a b c d : Int}

/-- Multiply the squared relation by (c−d√D)². -/
theorem clear_conjugate (h : s*(a^2+D*b^2) = t*(c^2+D*d^2))
    (k : 2*s*a*b = 2*t*c*d) :
    s*((a*c-D*b*d)^2+D*(b*c-a*d)^2) = t*(c^2-D*d^2)^2 ∧
    2*s*(a*c-D*b*d)*(b*c-a*d) = 0 := by
  have h1 := congrArg (· * (c^2+D*d^2)) h
  have k1 := congrArg (· * (2*D*c*d)) k
  have h2 := congrArg (· * (2*c*d)) h
  have k2 := congrArg (· * (c^2+D*d^2)) k
  constructor <;> grind

/-- None of D, t/s and t/(sD) is a rational square. -/
theorem norm_ne_zero (ns : Separate 1 D) (nt : Separate s t)
    (nd : Separate (s*D) t) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    obstruction D s t a b c d ≠ 0 := by
  intro he
  have ps : s ≠ 0 := by
    intro hs
    have := (nt 1 0 (by rw [hs]; simp)).1
    contradiction
  obtain ⟨eq,eq'⟩ := ns (s*(a^2+D*b^2)-t*(c^2+D*d^2)) (2*s*a*b-2*t*c*d)
    (by unfold obstruction at he; omega)
  have f : s*(a^2+D*b^2) = t*(c^2+D*d^2) := by omega
  have g : 2*s*a*b = 2*t*c*d := by omega
  obtain ⟨h,k⟩ := clear_conjugate f g
  have ev : c^2-D*d^2 = 0 := by
    rcases Int.mul_eq_zero.mp k with p | p
    · have h0 := (Int.mul_eq_zero.mp p).resolve_left
        (show 2*s ≠ 0 by omega)
      exact (nd (b*c-a*d) (c^2-D*d^2) (by rw [h0] at h; grind)).2
    exact (nt (a*c-D*b*d) (c^2-D*d^2) (by rw [p] at h; grind)).2
  obtain ⟨rfl,rfl⟩ := ns c d (by omega)
  have e : s*(a^2+D*b^2) = 0 := by simpa using f
  have v := (Int.mul_eq_zero.mp e).resolve_left ps
  have p : 2*s*a*b = 0 := by simpa using g
  have hab : a = 0 ∨ b = 0 := (Int.mul_eq_zero.mp
    (show a*b = 0 from (Int.mul_eq_zero.mp
      (show 2*s*(a*b) = 0 by rw [← Int.mul_assoc]; exact p)).resolve_left (by omega)))
  have := ns a b (by rcases hab with rfl|rfl <;> simp_all)
  omega

theorem norm_lower (ns : Separate 1 D) (nt : Separate s t)
    (nd : Separate (s*D) t) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    1 ≤ (obstruction D s t a b c d).natAbs := by
  have := norm_ne_zero ns nt nd nz
  omega

def X (a b m n : Int) := a*(m^2-3*n^2)-6*b*m*n
def Y (a b m n : Int) := b*(m^2-3*n^2)+2*a*m*n
def R (m n : Int) := m^2+3*n^2

theorem norm (a b m n : Int) :
    (X a b m n)^2 + 3*(Y a b m n)^2 = (a^2+3*b^2)*(R m n)^2 := by
  simp only [X,Y,R]
  grind

/-- With a nonsquare norm the real diagonal direction has no nonzero
integer point. Multiplication by a common scale preserves the equation. -/
theorem pair {p q m n : Int} (hp : a^2+3*b^2 = p*q)
    (ns : Separate 1 (p*q)) (hr : R m n ≠ 0) (t : Int) :
    let U := p*X a b m n - q^2*R m n
    let V := p^2*R m n - q*X a b m n
    let y := Y a b m n
    y ≠ 0 ∧
    (t*(U-3*p*y))^3 + (t*(V+3*q*y))^3 =
      (t*(U+3*p*y))^3 + (t*(V-3*q*y))^3 := by
  have h := norm a b m n
  rw [hp] at h
  constructor
  · intro he
    exact hr (ns (X a b m n) (R m n) (by rw [he] at h; simpa using h)).2
  have he := RotationCollision.collision p q (R m n) (X a b m n) (Y a b m n) h
  simp only [Int.mul_pow, ← Int.mul_add, he]


private theorem reduce {u v : Nat} (hv : 0 < v)
    (test : ∀ i j : Nat, i.Coprime j → u*i^2 = v*j^2 → False) :
    Separate u v := by
  intro x y he
  have e := congrArg Int.natAbs he
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  by_cases hx : x.natAbs = 0
  · rw [hx] at e
    have hy : y.natAbs = 0 := by
      apply Nat.eq_of_mul_eq_mul_left hv
      have hh : y.natAbs^2 = 0^2 := Nat.eq_of_mul_eq_mul_left hv (by simpa using e.symm)
      rw [(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hh]
    omega
  let g := Nat.gcd x.natAbs y.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have ex : g*(x.natAbs/g) = x.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ey : g*(y.natAbs/g) = y.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  apply False.elim
  apply test _ _ (Nat.coprime_div_gcd_div_gcd hg)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hg)
  rw [Nat.mul_left_comm,← Nat.mul_pow,ex,Nat.mul_left_comm _ v,← Nat.mul_pow,ey,e]

theorem nonsquare {D : Nat} (hp : 0 < D) (hn : ∀ n : Nat, D ≠ n^2) :
    Separate 1 D := by
  apply reduce (u := 1) hp
  intro x y co e
  have dy : y^2 ∣ 1 := (co.symm.pow 2 2).dvd_of_dvd_mul_right
    (by rw [e]; exact Nat.dvd_mul_left _ _)
  rw [Nat.eq_one_of_dvd_one dy,Nat.mul_one,Nat.one_mul] at e
  exact hn x e.symm

/-- Distinct positive squarefree dilations avoiding the norm remain in
different rational square classes even after multiplying one by D. -/
theorem squarefree_separate {s t D : Nat} (_hs : 0 < s) (ht : 0 < t) (_hd : 0 < D)
    (fs : Conic.Squarefree s) (ft : Conic.Squarefree t)
    (cs : s.Coprime D) (ct : t.Coprime D) (ne : s ≠ t) :
    Separate ((s : Int)*D) t := by
  rw [← Int.natCast_mul]
  apply reduce (u := s*D) ht
  intro x y co e
  have dx : x^2 ∣ t := (co.pow 2 2).dvd_of_dvd_mul_right
    (by rw [← e]; exact Nat.dvd_mul_left _ _)
  rw [ft x (by rwa [← Nat.pow_two]),Nat.one_pow,Nat.mul_one] at e
  have cy : s.Coprime y := by
    apply Nat.gcd_eq_one_iff.mpr
    intro k ks ky
    apply fs
    rw [← Nat.pow_two]
    apply ((cs.coprime_dvd_left ks).pow_left 2).dvd_of_dvd_mul_right
    rw [e,Nat.pow_two,Nat.pow_two]
    exact Nat.dvd_trans (Nat.mul_dvd_mul ky ky) (Nat.dvd_mul_left _ _)
  apply ne
  exact Nat.dvd_antisymm ((cy.pow_right 2).dvd_of_dvd_mul_right
      (by rw [← e]; exact Nat.dvd_mul_right _ _))
    (ct.dvd_of_dvd_mul_right (by rw [e]; exact Nat.dvd_mul_right _ _))

theorem frequency_bound {s t D : Nat} (hs : 0 < s) (ht : 0 < t) (hd : 0 < D)
    (hn : ∀ n : Nat, D ≠ n^2) (fs : Conic.Squarefree s) (ft : Conic.Squarefree t)
    (cs : s.Coprime D) (ct : t.Coprime D) (ne : s ≠ t)
    (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    1 ≤ (obstruction D s t a b c d).natAbs := by
  have h := squarefree_separate hs ht (by decide : 0 < 1) fs ft (by simp) (by simp) ne
  simp only [Int.natCast_one,Int.mul_one] at h
  exact norm_lower (nonsquare hd hn) h (squarefree_separate hs ht hd fs ft cs ct ne) nz

end Erdos1206.WindowRotation
