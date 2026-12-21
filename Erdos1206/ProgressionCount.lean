import Erdos1206.ProgressionUnit
import Erdos1206.Collisions

/-!
Count collisions across *all* reduced residue classes of one step m.
If the height is m²H, two positive parameters n and J are bounded by
H/2 and H²/2. Each fibre injects into a single inhomogeneous Pell equation.
The count includes imprimitive collisions.
-/

namespace Erdos1206.ProgressionCount
open Collisions

def Reduced (m : Nat) (q : Quad) : Prop :=
  m.Coprime q.a ∧ q.a % m = q.b % m ∧ q.a % m = q.c % m ∧ q.a % m = q.d % m

/-- Keep the unscaled differences, so the injection uses no division. -/
structure Label (m n J : Nat) (q : Quad) : Prop where
  gap : q.c + q.d = q.a + q.b + 2*m^2*n
  rem : (q.b-q.a)^2 = (q.d-q.c)^2 + 2*m^2*n*(q.c+q.d) + 2*m^4*J
  conic : 3*J*(q.b-q.a)^2 =
    3*(J+2*n^2)*(q.d-q.c)^2 + (8*n^4+12*J*n^2+6*J^2)*m^4

theorem label_of_parameters {a b c d m n J x y : Nat}
    (hx : b-a = m*x) (hy : d-c = m*y) (hk : c+d = a+b+2*m^2*n)
    (e : x^2 = y^2+2*n*(a+b)+4*n^2*m^2+2*m^2*J)
    (f : 3*(a+b)*J = n*(4*n^2*m^2+3*y^2)) : Label m n J ⟨a,b,c,d⟩ := by
  constructor
  · exact hk
  · simp only [hx,hy,hk,Nat.mul_pow,e]
    grind
  · have h1 := congrArg (3*J * ·) e
    have h2 := congrArg (2*n * ·) f
    have h3 : 3*J*x^2 = 3*(J+2*n^2)*y^2 + (8*n^4+12*J*n^2+6*J^2)*m^2 := by grind
    have h4 := congrArg (m^2 * ·) h3
    simp only [hx,hy]
    grind

variable {N m l j H T : Nat} {q : Quad}

theorem Label.size (e : Label m l j q) (h : Good N q) (hm : 0 < m) (hn : N ≤ m^2*H) :
    l ≤ H/2 ∧ j ≤ H^2/2 := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  have hg := e.gap
  have hh := e.rem
  have h1 := Nat.pow_le_pow_left (show q.b-q.a ≤ m^2*H by omega) 2
  rw [Nat.mul_pow, ← Nat.pow_mul] at h1
  change (q.b-q.a)^2 ≤ m^4*H^2 at h1
  constructor
  · have h : m^2*(2*l) ≤ m^2*H := by rw [Nat.mul_left_comm,← Nat.mul_assoc]; omega
    have := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (n := 2) hm)
    omega
  · have h : m^4*(2*j) ≤ m^4*H^2 := by rw [Nat.mul_left_comm,← Nat.mul_assoc]; omega
    have := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (n := 4) hm)
    omega

def point (j : Nat) (q : Quad) : Conic.Pair :=
  (3*j*(q.b-q.a),q.d-q.c)

theorem Label.injective {q' : Quad} (e : Label m l j q) (f : Label m l j q')
    (h : Good N q) (h' : Good N q') (hm : 0 < m) (hl : 0 < l) (hj : 0 < j)
    (he : point j q = point j q') : q = q' := by
  obtain ⟨dx,dy⟩ := Prod.mk.inj he
  have hx := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 3) hj) dx
  have hr := e.rem
  rw [hx,dy] at hr
  have hs : q.c+q.d = q'.c+q'.d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2)
      (Nat.pow_pos (n := 2) hm)) hl)
    have := f.rem
    omega
  have hg := e.gap
  have hg' := f.gap
  cases q
  cases q'
  simp only [Good] at h h'
  simp only at hx dy hs hg hg'
  congr 1 <;> omega

/-- One Pell equation per pair of labels. -/
theorem fibre (ht : FewDivisors ((3*H^2*N)^2) T)
    (hm : 0 < m) (hl : 0 < l) (hj : 0 < j) (hb : j ≤ H^2/2) :
    Count (fun q => Good N q ∧ Label m l j q) (T*(T*T)) := by
  let D := 3*j*(3*(j+2*l^2))
  let M := 3*j*((8*l^4+12*j*l^2+6*j^2)*m^4)
  have he (q : Quad) (hq : Good N q ∧ Label m l j q) :
      Conic.Eqn D M (point j q) ∧ (point j q).1^2 ≤ (3*H^2*N)^2 := by
    constructor
    · have h := congrArg (3*j * ·) hq.2.conic
      unfold Conic.Eqn D M point
      simp only
      grind
    · apply Nat.pow_le_pow_left
      exact Nat.mul_le_mul (by omega : 3*j ≤ 3*H^2)
        (Nat.le_trans (Nat.sub_le _ _) hq.1.2.2.2.2.1)
  by_cases hh : ∃ q, Good N q ∧ Label m l j q
  case neg => exact Count.empty fun q h => hh ⟨q,h⟩
  obtain ⟨q,hq⟩ := hh
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) hj) (Nat.mul_pos
    (Nat.add_pos_right _ (Nat.mul_pos (by decide) (Nat.pow_pos hj))) (Nat.pow_pos hm))
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) hj)
    (Nat.mul_pos (by decide) (Nat.add_pos_left hj _))
  have hu := (he q hq).2
  rw [(he q hq).1] at hu
  apply (Conic.count ht hM (by omega) D hD).pull (point j) he
  exact fun _ a _ b => a.2.injective b.2 a.1 b.1 hm hl hj

theorem count (ht : FewDivisors ((3*H^2*N)^2) T) (hm : 0 < m) (hn : N ≤ m^2*H)
    (extract : ∀ q, Good N q → Reduced m q → ∃ l j, 0 < l ∧ 0 < j ∧ Label m l j q) :
    Count (fun q => Good N q ∧ Reduced m q) (H/2*(H^2/2*(T*(T*T)))) := by
  apply (Count.interval (H/2)).index (fun l q => 0 < l ∧ ∃ j, 0 < j ∧ Label m l j q)
  · intro q h
    obtain ⟨l,j,hl,hj,e⟩ := extract q h.1 h.2
    exact ⟨l,⟨hl,(e.size h.1 hm hn).1⟩,hl,j,hj,e⟩
  intro l hl
  apply (Count.interval (H^2/2)).index (fun j q => Label m l j q)
  · rintro q ⟨⟨h,_⟩,_,j,hj,e⟩
    exact ⟨j,⟨hj,(e.size h hm hn).2⟩,e⟩
  intro j hj
  exact (fibre ht hm hl.1 hj.1 hj.2).mono fun _ h => ⟨h.1.1.1,h.2⟩


/-- The product of the first two conic coefficients, up to a square,
has a representative in [1,D]. This includes every split conic. -/
def SmallPart (D n J : Nat) := ∃ d, (0 < d ∧ d ≤ D) ∧ ∃ v, J*(J+2*n^2) = d*v^2

/-- At fixed n the labels with small squarefree part satisfy a second
Pell equation. The bound also holds when D grows with the height. -/
theorem small_labels {D : Nat} (ht : FewDivisors ((3*H^2*N)^2) T)
    (hN : 0 < N) (hn : 0 < l) (hl : l ≤ H/2) :
    Count (fun j => (0 < j ∧ j ≤ H^2/2) ∧ SmallPart D l j) (D*(T*(T*T))) := by
  apply (Count.interval D).index (fun d j => ∃ v, j*(j+2*l^2) = d*v^2)
  · exact fun _ h => h.2
  intro d hd
  have hh : l^2 ≤ H^2 := Nat.pow_le_pow_left (by omega) _
  have h1 := Nat.le_mul_of_pos_right (3*H^2) hN
  have h2 : l^4 ≤ (3*H^2*N)^2 := by
    have := Nat.pow_le_pow_left (show l^2 ≤ 3*H^2*N by omega) 2
    rwa [← Nat.pow_mul] at this
  obtain ⟨cover,hc,mem⟩ := Conic.count ht (Nat.pow_pos hn) h2 d hd.1
  refine ⟨cover.map (fun p => p.1-l^2),by simpa,?_⟩
  rintro j ⟨⟨⟨_,hj⟩,_⟩,v,hv⟩
  refine List.mem_map.mpr ⟨(j+l^2,v),mem _ ⟨?_,?_⟩,Nat.add_sub_cancel _ _⟩
  · change (j+l^2)^2 = d*v^2 + l^4
    grind
  · exact Nat.pow_le_pow_left (show j+l^2 ≤ 3*H^2*N by omega) _

/-- At height m²H the H³ label count falls to H D for these rows.
The same result applies at m=1, with no restriction on the bases. -/
theorem small_count {D : Nat} (ht : FewDivisors ((3*H^2*N)^2) T)
    (hm : 0 < m) (hN : 0 < N) (hn : N ≤ m^2*H) :
    Count (fun q => Good N q ∧ ∃ l j, 0 < l ∧ 0 < j ∧ Label m l j q ∧ SmallPart D l j)
      (H/2*(D*T^6)) := by
  rw [show D*T^6 = D*(T*(T*T))*(T*(T*T)) by grind]
  apply (Count.interval (H/2)).index (fun l q => ∃ j, 0 < j ∧ Label m l j q ∧ SmallPart D l j)
  · rintro q ⟨h,l,j,hl,hj,e,hp⟩
    exact ⟨l,⟨hl,(e.size h hm hn).1⟩,j,hj,e,hp⟩
  intro l hl
  apply (small_labels (D := D) ht hN hl.1 hl.2).index (fun j q => Label m l j q)
  · rintro q ⟨⟨h,_⟩,j,hj,e,hp⟩
    exact ⟨j,⟨⟨hj,(e.size h hm hn).2⟩,hp⟩,e⟩
  intro j hj
  exact (fibre ht hm hl.1 hj.1.1 hj.1.2).mono fun _ h => ⟨h.1.1.1,h.2⟩

end Erdos1206.ProgressionCount
