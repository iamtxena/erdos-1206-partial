import Erdos1206.Finite
import Erdos1206.Selection

/-!
Numerical optimization for a family of forbidden triples and quadruples.
We allow up to ND triples and NLD quadruples. We use both the elementary
divisor count L = N and the sharper bound from the conics.
-/
namespace Erdos1206.Alteration
open Selection

abbrev Covers (N D : Nat) := FewDivisors (2*N^3) D

theorem floor_root (t : Nat) (ht : 0 < t) (M : Nat) :
    ∃ r : Nat, r^t ≤ M ∧ M < (r+1)^t := by
  induction M with
  | zero =>
    exact ⟨0, by rw [Nat.zero_pow ht]; omega, by simp⟩
  | succ M ih =>
    obtain ⟨r, hr, hrs⟩ := ih
    by_cases h : M+1 < (r+1)^t
    · exact ⟨r, by omega, h⟩
    · have := Nat.pow_lt_pow_left (show r+1 < r+1+1 by omega) (Nat.ne_of_gt ht)
      exact ⟨r+1, by omega, by omega⟩

theorem uniform (t : Nat) (ht : 0 < t) (B : Nat) (hn : 0 < B) :
    ∃ D, 0 < D ∧ D^t ≤ (t^t)^(2^t-2)*B ∧ FewDivisors B D := by
  obtain ⟨D,hd,hu⟩ := floor_root t ht ((t^t)^(2^t-2)*B)
  refine ⟨D, ?_, hd, ?_⟩
  · have := Nat.mul_pos (Nat.pow_pos (n := 2^t-2) (Nat.pow_pos (n := t) ht))
      hn
    apply Nat.lt_of_not_ge
    intro he
    rw [show D = 0 by omega, Nat.zero_add, Nat.one_pow] at hu
    omega
  · intro s hs hs'
    obtain ⟨l,hl,hdiv⟩ := Divisors.cover t ht s hs
    refine ⟨l,?_,hdiv⟩
    have := Nat.le_trans hl (Nat.mul_le_mul_left _ hs')
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_left (show D+1 ≤ l.length by omega) t
    omega

private theorem choice (N D : Nat) (hn : 0 < N) (hd : 0 < D) :
    ∃ m : Nat, 0 < m ∧ 4*N*D ≤ m^3 ∧ m^3 ≤ 32*N*D := by
  obtain ⟨r,hr,hu⟩ := floor_root 3 (by decide) (4*N*D)
  have hpos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hn) hd
  have hr' : 0 < r := by
    apply Nat.lt_of_not_ge
    intro h
    rw [show r = 0 by omega] at hu
    omega
  have h := Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 3
  rw [Nat.mul_pow] at h
  refine ⟨r+1, by omega, by omega, ?_⟩
  grind

/-- Rounding the sample gives N³ ≤ 256 L D |A|³. -/
private theorem general (N D L : Nat) (hn : 0 < N) (hd : 0 < D) (hlp : 0 < L)
    (hlb : L = N ∨ 6*D ≤ L)
    (P : List Nat → Prop) (h1 : P [1])
    (h : ∀ m : Nat, 0 < m → Enforce m (N*(L*D) + N*(D*m)) P) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ P A ∧
      N^3 ≤ 256*L*D*A.length^3 := by
  obtain ⟨m,hm,hl,hu⟩ := choice L D hlp hd
  suffices ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ P A ∧
      N ≤ 2*m*A.length by
    obtain ⟨A,ha,hb,hp,hsize⟩ := this
    refine ⟨A,ha,hb,hp,?_⟩
    have h2 := Nat.pow_le_pow_left hsize 3
    rw [Nat.mul_pow, Nat.mul_pow] at h2
    have h3 := Nat.mul_le_mul_right (A.length^3) hu
    grind
  by_cases hmn : N ≤ m
  · exact ⟨[1], by decide, by simp; omega, h1, by simp; omega⟩
  have hml : m ≤ L := by
    rcases hlb with h | h
    · omega
    apply Nat.le_of_not_gt
    intro hlt
    have h1 := Nat.pow_le_pow_left h 2
    have h2 := Nat.pow_le_pow_right hd (show 1 ≤ 2 by decide)
    have h3 := Nat.mul_le_mul_left L (show 32*D ≤ L^2 by
      rw [Nat.mul_pow] at h1
      rw [Nat.pow_one] at h2
      omega)
    have h4 := Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
    grind
  obtain ⟨A,ha,hs,hp,hcnt⟩ := (h m hm).select hm (List.range' 1 N) List.nodup_range'
  rw [List.length_range'] at hcnt
  refine ⟨A,ha,?_,hp,?_⟩
  · intro a ha'
    have := List.mem_range'_1.mp (hs ha')
    omega
  · have h2 := Nat.mul_le_mul_left (N*D) hml
    have h3 := Nat.mul_le_mul_left N hl
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3) hm)
    grind

theorem optimize (N D : Nat) (hn : 0 < N) (hd : 0 < D)
    (P : List Nat → Prop) (h1 : P [1])
    (h : ∀ m : Nat, 0 < m → Enforce m (N*(N*D) + N*(D*m)) P) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ P A ∧
      N^2 ≤ 256*D*A.length^3 := by
  obtain ⟨A,ha,hb,hp,hs⟩ := general N D N hn hd hn (Or.inl rfl) P h1 h
  exact ⟨A,ha,hb,hp,Nat.le_of_mul_le_mul_left (by grind) hn⟩

def constant (t : Nat) := 256^t * (t^t)^(2^t-2) * 2

/-- An exponent of 2/3 − 1/t with an explicit constant. -/
theorem bound (t : Nat) (ht : 2 ≤ t) (N : Nat) (hn : 0 < N)
    (P : List Nat → Prop) (h1 : P [1])
    (h : ∀ D, Covers N D → ∀ m : Nat, 0 < m → Enforce m (N*(N*D) + N*(D*m)) P) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ P A ∧
      N^(2*t-3) ≤ constant t * A.length^(3*t) := by
  obtain ⟨D,hd,hsize,hcov⟩ := uniform t (by omega) (2*N^3)
    (Nat.mul_pos (by decide) (Nat.pow_pos hn))
  obtain ⟨A,ha,hb,hp,hcnt⟩ := optimize N D hn hd P h1 (h D hcov)
  refine ⟨A,ha,hb,hp,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 3) hn)⟩
  rw [← Nat.pow_add, show 3+(2*t-3) = 2*t by omega]
  have h2 := Nat.pow_le_pow_left hcnt t
  rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at h2
  have h3 := Nat.mul_le_mul_right (A.length^(3*t)) (Nat.mul_le_mul_left (256^t) hsize)
  unfold constant
  exact Nat.le_trans h2 (Nat.le_trans h3 (by grind))

def scale := 1536^3 * 32

/-- Finite optimization for the bound from the three conics. -/
theorem conic_optimize (N D : Nat) (hn : 0 < N) (hd : 0 < D)
    (P : List Nat → Prop) (h1 : P [1])
    (h : ∀ R, (2*N)^2 ≤ R^3 → ∀ m : Nat, 0 < m →
      Enforce m (6*N*R*D^4 + N*(D*m)) P) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ P A ∧
      N^7 ≤ scale*D^12*A.length^9 := by
  obtain ⟨R,hr,hl,hu⟩ := choice N N hn hn
  have hr' : (2*N)^2 ≤ R^3 := by grind
  let L := 6*R*D^3
  have hL : 6*D ≤ L := by
    have h2 := Nat.pow_le_pow_right hd (show 1 ≤ 3 by decide)
    rw [Nat.pow_one] at h2
    have h3 := Nat.le_mul_of_pos_left (D^3) hr
    unfold L
    grind
  have h' (m : Nat) (hm : 0 < m) : Enforce m (N*(L*D)+N*(D*m)) P := by
    rw [show N*(L*D) = 6*N*R*D^4 by unfold L; grind]
    exact h R hr' m hm
  obtain ⟨A,ha,hb,hp,hs⟩ := general N D L hn hd (by omega) (Or.inr hL) P h1 h'
  refine ⟨A,ha,hb,hp,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 2) hn)⟩
  have h2 : N^3 ≤ 1536*R*D^4*A.length^3 := by unfold L at hs; grind
  have h3 := Nat.pow_le_pow_left h2 3
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h3
  have h4 := Nat.mul_le_mul_right (1536^3*D^12*A.length^9) hu
  unfold scale
  grind

def conicConstant (t : Nat) := scale^t * ((t^t)^(2^t-2)*576)^12

theorem conic_bound (t : Nat) (ht : 7 ≤ t) (N : Nat) (hn : 0 < N)
    (P : List Nat → Prop) (h1 : P [1])
    (h : ∀ D, FewDivisors (576*N^4) D → ∀ R, (2*N)^2 ≤ R^3 →
      ∀ m : Nat, 0 < m → Enforce m (6*N*R*D^4 + N*(D*m)) P) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ P A ∧
      N^(7*t-48) ≤ conicConstant t * A.length^(9*t) := by
  obtain ⟨D,hd,hsize,hcov⟩ := uniform t (by omega) (576*N^4)
    (Nat.mul_pos (by decide) (Nat.pow_pos hn))
  obtain ⟨A,ha,hb,hp,hcnt⟩ := conic_optimize N D hn hd P h1 (h D hcov)
  refine ⟨A,ha,hb,hp,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 48) hn)⟩
  rw [← Nat.pow_add, show 48+(7*t-48) = 7*t by omega]
  have h2 := Nat.pow_le_pow_left hcnt t
  rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul D, Nat.mul_comm 12 t,
      Nat.pow_mul D, ← Nat.pow_mul A.length] at h2
  rw [← Nat.mul_assoc] at hsize
  have h3 := Nat.pow_le_pow_left hsize 12
  rw [Nat.mul_pow, ← Nat.pow_mul N] at h3
  have h4 := Nat.mul_le_mul_right (A.length^(9*t)) (Nat.mul_le_mul_left (scale^t) h3)
  unfold conicConstant
  exact Nat.le_trans h2 (Nat.le_trans h4 (by grind))

def slopeScale := (256*6912)^3 * 128

/-- Optimization for the reduced-slope count of all nontrivial collisions. -/
theorem slope_optimize (N D : Nat) (hn : 0 < N) (hd : 0 < D)
    (P : List Nat → Prop) (h1 : P [1])
    (h : ∀ R, 16*N ≤ R^3 → ∀ m : Nat, 0 < m →
      Enforce m (6912*N*R*D^6 + N*(D*m)) P) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ P A ∧
      N^8 ≤ slopeScale*D^18*A.length^9 := by
  obtain ⟨R,hr,hl,hu⟩ := choice N 4 hn (by decide)
  let L := 6912*R*D^5
  have hL : 6*D ≤ L := by
    have h2 := Nat.pow_le_pow_right hd (show 1 ≤ 5 by decide)
    rw [Nat.pow_one] at h2
    have h3 := Nat.le_mul_of_pos_left (D^5) hr
    unfold L
    grind
  have h' (m : Nat) (hm : 0 < m) : Enforce m (N*(L*D)+N*(D*m)) P := by
    rw [show N*(L*D) = 6912*N*R*D^6 by unfold L; grind]
    exact h R (by omega) m hm
  obtain ⟨A,ha,hb,hp,hs⟩ := general N D L hn hd (by omega) (Or.inr hL) P h1 h'
  refine ⟨A,ha,hb,hp,Nat.le_of_mul_le_mul_left ?_ hn⟩
  have h2 : N^3 ≤ (256*6912)*R*D^6*A.length^3 := by unfold L at hs; grind
  have h3 := Nat.pow_le_pow_left h2 3
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h3
  have h4 := Nat.mul_le_mul_right ((256*6912)^3*D^18*A.length^9) hu
  unfold slopeScale
  grind

def slopeConstant (t : Nat) := slopeScale^t * ((t^t)^(2^t-2)*4^12)^18

theorem slope_bound (t : Nat) (ht : 27 ≤ t) (N : Nat) (hn : 0 < N)
    (P : List Nat → Prop) (h1 : P [1])
    (h : ∀ D, FewDivisors ((4*N)^12) D → ∀ R, 16*N ≤ R^3 →
      ∀ m : Nat, 0 < m → Enforce m (6912*N*R*D^6 + N*(D*m)) P) :
    ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ P A ∧
      N^(8*t-216) ≤ slopeConstant t * A.length^(9*t) := by
  obtain ⟨D,hd,hsize,hcov⟩ := uniform t (by omega) ((4*N)^12)
    (Nat.pow_pos (Nat.mul_pos (by decide) hn))
  obtain ⟨A,ha,hb,hp,hcnt⟩ := slope_optimize N D hn hd P h1 (h D hcov)
  refine ⟨A,ha,hb,hp,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 216) hn)⟩
  rw [← Nat.pow_add, show 216+(8*t-216) = 8*t by omega]
  have h2 := Nat.pow_le_pow_left hcnt t
  rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul D, Nat.mul_comm 18 t,
      Nat.pow_mul D, ← Nat.pow_mul A.length] at h2
  rw [Nat.mul_pow,← Nat.mul_assoc] at hsize
  have h3 := Nat.pow_le_pow_left hsize 18
  rw [Nat.mul_pow, ← Nat.pow_mul N] at h3
  have h4 := Nat.mul_le_mul_right (A.length^(9*t)) (Nat.mul_le_mul_left (slopeScale^t) h3)
  unfold slopeConstant
  exact Nat.le_trans h2 (Nat.le_trans h4 (by grind))

end Erdos1206.Alteration
