import Erdos1206.ProgressionShift
import Erdos1206.ExactSlopes

/-!
Comparison between the slope gcd G and the multiplier u = n/gcd(n,J)
in a shifted lcm. The upper bound u | G needs only the balance. The
reverse G | 4u uses the full step, including the factor 2 in taking
the two halves. Multiplying the three upper bounds gives exponent 7/3.
-/
namespace Erdos1206.ProgressionScores
open ProgressionRays ProgressionShift ProgressionMaximal Collisions

variable {N W s m n J x y k j δ : Nat}

def mult (n J : Nat) := n / Nat.gcd n J

private theorem three : Sieve.Prime 3 := by
  refine ⟨by decide,fun t h => ?_⟩
  have sm : ∀ i, i < 4 → i ∣ 3 → i = 1 ∨ i = 3 := by decide
  exact sm _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)) h

private theorem split3 (f : 3*s*J = n*(4*n^2*m^2+3*y^2)) : 3 ∣ n ∨ 3 ∣ m := by
  have d : 3 ∣ n*(4*n^2*m^2+3*y^2) := by rw [← f,Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  rcases three.split d with h|h
  · exact Or.inl h
  have := (Nat.dvd_add_iff_left (Nat.dvd_mul_right 3 (y^2))).mpr h
  rw [Nat.pow_two,Nat.pow_two] at this
  rcases three.split this with h|h
  · rcases three.split h with h|h
    · exact False.elim ((by decide : ¬3 ∣ 4) h)
    exact Or.inl ((three.split h).elim id id)
  exact Or.inr ((three.split h).elim id id)

/-- Valid for any arrangement and any reduced step. -/
theorem mult_dvd (hn : 0 < n) (f : 3*s*J = n*(4*n^2*m^2+3*y^2)) :
    mult n J ∣ Nat.gcd s (2*m^2*n) := by
  let d := Nat.gcd n J
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have nd : d*mult n J = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have jd : d*(J/d) = J := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have co : (mult n J).Coprime (J/d) := Nat.coprime_div_gcd_div_gcd dp
  have de : 3 ∣ 4*n^2*m^2 := by
    rcases split3 f with ⟨a,e⟩|⟨a,e⟩
    · exact ⟨4*a*n*m^2,by rw [e]; grind⟩
    · exact ⟨4*n^2*a*m,by rw [e]; grind⟩
  obtain ⟨a,ea⟩ := de
  refine Nat.dvd_gcd (co.dvd_of_dvd_mul_right ?_) (Nat.dvd_trans
    (show mult n J ∣ n from ⟨d,by rw [Nat.mul_comm,nd]⟩) (Nat.dvd_mul_left _ _))
  refine ⟨a+y^2,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 3) dp) ?_⟩
  rw [ea] at f
  rw [show 3*d*(s*(J/d)) = 3*s*(d*(J/d)) by grind,jd,f,
    show 3*d*(mult n J*(a+y^2)) = 3*(d*mult n J)*(a+y^2) by grind,nd]
  grind

theorem gcd_sq (a b : Nat) : Nat.gcd (a^2) (b^2) = (Nat.gcd a b)^2 := by
  by_cases zero : a = 0
  · subst a; simp
  let g := Nat.gcd a b
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero zero)
  have ha : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g*(b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have co : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd gp
  calc
    _ = Nat.gcd ((g*(a/g))^2) ((g*(b/g))^2) := by rw [ha,hb]
    _ = _ := by rw [Nat.mul_pow,Nat.mul_pow,Nat.gcd_mul_left,
                  ((co.pow_left 2).pow_right 2).gcd_eq_one,Nat.mul_one]

/-- At the full step the slope gcd determines the multiplier up to a
factor 1, 2 or 4. All variables here are nonnegative even for signed pairs. -/
theorem gcd_dvd (hn : 0 < n) (f : 3*s*J = n*(4*n^2*m^2+3*y^2))
    (e : x^2 = y^2+2*n*(s+2*m^2*n)+2*m^2*J)
    (red : Nat.gcd s m ∣ 2) (full : Nat.gcd x (Nat.gcd y (2*m*n)) ∣ 2) :
    Nat.gcd s (2*m^2*n) ∣ 4*mult n J := by
  let G := Nat.gcd s (2*m^2*n)
  let d := Nat.gcd n J
  let u := mult n J
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have nd : d*u = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have jd : d*(J/d) = J := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ds : G ∣ s := Nat.gcd_dvd_left _ _
  have dk : G ∣ 2*m^2*n := Nat.gcd_dvd_right _ _
  have ff : 3*s*(J/d) = u*(4*n^2*m^2+3*y^2) := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [← Nat.mul_assoc d u,nd,Nat.mul_left_comm d (3*s),jd,f]
  have dy : G ∣ u*y^2 := by
    have lhs : G ∣ 3*s*(J/d) := Nat.dvd_trans (Nat.dvd_trans ds
        (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
    have h3 : G ∣ 3*(u*y^2) := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_trans dk (Nat.dvd_mul_right _ (2*n*u)))).mpr
      rw [ff] at lhs
      rw [show 2*m^2*n*(2*n*u)+3*(u*y^2) = u*(4*n^2*m^2+3*y^2) by grind]
      exact lhs
    rcases split3 f with ⟨r,er⟩|hm
    · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      apply (Nat.dvd_add_iff_right (Nat.mul_dvd_mul (Nat.dvd_refl 3)
        (Nat.dvd_trans dk (Nat.dvd_mul_right _ (2*r*u))))).mpr
      rw [show 3*(2*m^2*n*(2*r*u))+3*(u*y^2) = u*(4*n^2*m^2+3*y^2) by rw [er]; grind,
        ← ff]
      exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl _) ds) (Nat.dvd_mul_right _ _)
    · have co : G.Coprime 3 := by
        apply Nat.gcd_eq_one_iff.mpr
        intro i hi h3
        rcases three.2 i h3 with h|h
        · exact h
        rw [h] at hi
        exact False.elim ((by decide : ¬3 ∣ 2) (Nat.dvd_trans (Nat.dvd_gcd
          (Nat.dvd_trans hi ds) hm) red))
      exact co.dvd_of_dvd_mul_left h3
  have dx : G ∣ u*x^2 := by
    rw [e,Nat.mul_add,Nat.mul_add u (y^2)]
    refine Nat.dvd_add (Nat.dvd_add dy (Nat.dvd_trans (Nat.dvd_add ds dk)
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)))) (Nat.dvd_trans dk ?_)
    refine ⟨J/d,?_⟩
    rw [show 2*m^2*n*(J/d) = 2*m^2*u*(d*(J/d)) by rw [← nd]; grind,jd]
    grind
  have dz : G ∣ u*(2*m*n)^2 := Nat.dvd_trans dk ⟨2*n*u,by grind⟩
  have he := Nat.dvd_gcd dx (Nat.dvd_gcd dy dz)
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,gcd_sq,gcd_sq] at he
  rw [Nat.mul_comm 4]
  apply Nat.dvd_trans he
  rw [Nat.pow_two]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.mul_dvd_mul full full)

/-- For the ordinary arrangement the full-step and reduction hypotheses
of gcd_dvd follow from the collision itself. -/
theorem full_comparison {w : Quad} (h : On N W n J (m,w))
    (hs : m = step w) (hn : 0 < n) :
    mult n J ∣ Nat.gcd (w.c+w.d) (w.a+w.b) ∧
    Nat.gcd (w.c+w.d) (w.a+w.b) ∣ 4*mult n J := by
  let x := (coord (m,w)).x
  let y := (coord (m,w)).y
  have hm : 0 < m := h.pos
  have hx : w.b-w.a = m*x := h.diffs.1
  have hy : w.d-w.c = m*y := h.diffs.2
  have hw : Good N w := h.good
  unfold Good at hw
  have hg : w.c+w.d = w.a+w.b+2*m^2*n := h.label.gap
  have f : 3*(w.a+w.b)*J = n*(4*n^2*m^2+3*y^2) := h.balance hn
  rw [hg,Nat.add_comm (w.a+w.b),Nat.gcd_add_self_left,Nat.gcd_comm]
  refine ⟨mult_dvd hn f,gcd_dvd (x := x) hn f ?_ ?_ ?_⟩
  · have eq : (w.b-w.a)^2 = (w.d-w.c)^2+2*m^2*n*(w.c+w.d)+2*m^4*J := h.label.rem
    rw [hx,hy,hg] at eq
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hm)
    grind
  · let t := Nat.gcd (w.a+w.b) m
    have d : t ∣ m := Nat.gcd_dvd_right _ _
    have co : t.Coprime w.a := h.red.1.coprime_dvd_left d
    apply co.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_iff_left (Nat.dvd_trans d (Nat.dvd_mul_right _ x))).mpr
    rw [show 2*w.a+m*x = w.a+w.b by omega]
    exact Nat.gcd_dvd_left _ _
  · let r := Nat.gcd x (Nat.gcd y (2*m*n))
    have dx : r ∣ x := Nat.gcd_dvd_left _ _
    have dy : r ∣ y := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have dz : r ∣ 2*m*n := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have db : m*r ∣ w.b-w.a := by rw [hx]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) dx
    have de : m*r ∣ w.d-w.c := by rw [hy]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) dy
    have dk : m*r ∣ 2*m^2*n := by
      rw [show 2*m^2*n = m*(2*m*n) by grind]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) dz
    have dc : m*r ∣ 2*(w.c-w.a) := by
      apply (Nat.dvd_add_iff_left de).mpr
      rw [show 2*(w.c-w.a)+(w.d-w.c) = (w.b-w.a)+2*m^2*n by omega]
      exact Nat.dvd_add db dk
    have dd : m*r ∣ 2*(w.d-w.a) := by
      rw [show 2*(w.d-w.a) = 2*(w.c-w.a)+2*(w.d-w.c) by omega]
      exact Nat.dvd_add dc (Nat.dvd_trans de (Nat.dvd_mul_left _ _))
    have dr := Nat.dvd_gcd (Nat.dvd_trans db (Nat.dvd_mul_left _ 2)) (Nat.dvd_gcd dc dd)
    rw [Nat.gcd_mul_left,Nat.gcd_mul_left] at dr
    change m*r ∣ 2*step w at dr
    rw [← hs,Nat.mul_comm 2] at dr
    exact Nat.dvd_of_mul_dvd_mul_left hm dr

/-- Recover the lcm from the unshifted multiplier. The conclusion
includes distance zero and does not require the full step. -/
theorem lcm_eq (hn : 0 < n) (hd : Dist j 1 n J δ) :
    Nat.lcm n δ = mult n J * δ := by
  let D := Nat.gcd n J
  have dp : 0 < D := Nat.gcd_pos_of_pos_left _ hn
  have nd : D*(n/D) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have jd : D*(J/D) = J := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  simp only [Dist,Nat.one_mul] at hd
  have ds : D ∣ j*n^2 := Nat.dvd_trans (Nat.gcd_dvd_left _ _)
    ⟨j*n,by grind⟩
  have dd : D ∣ δ := by
    rcases hd with h|h
    · exact (Nat.dvd_add_iff_right ds).mpr (by rw [← h]; exact Nat.gcd_dvd_right _ _)
    · exact (Nat.dvd_add_iff_right (show D ∣ J from Nat.gcd_dvd_right _ _)).mpr (by rwa [h])
  let w := Nat.gcd D (δ/D)
  have wd : w*(D/w) = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have wv : w*(δ/D/w) = δ/D := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  obtain ⟨_,_,_,_,_,_,_,hδ,hl⟩ := ShiftDecomp.decomp hn hd rfl nd.symm jd.symm
    (Nat.mul_div_cancel' dd).symm rfl wd.symm wv.symm
  change Nat.lcm n δ = (n/D)*δ
  rw [hl]
  conv => rhs; rw [hδ]
  ac_rfl

/-- The factor 4 also gives a lower bound for every integer shift. -/
theorem score_lower {w : Quad} (h : On N W n J (m,w))
    (hs : m = step w) (hn : 0 < n) (hd : Dist j 1 n J δ) :
    Nat.gcd (w.c+w.d) (w.a+w.b) * δ ≤ 4 * Nat.lcm n δ := by
  have up : 0 < mult n J := Nat.pos_of_mul_pos_left (show 0 < Nat.gcd n J * mult n J by
    unfold mult
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)])
  rw [lcm_eq hn hd,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos (by decide) up)
    (full_comparison h hs hn).2)

/-- Use the floor as one permitted integral shift. A nearest integer
only improves this bound. -/
def score (n J : Nat) := max n (Nat.lcm n (J % n^2))

theorem score_bound (hm : 0 < m) (hn : 0 < n) (f : 3*s*J = n*(4*n^2*m^2+3*y^2)) :
    score n J ≤ Nat.gcd s (2*m^2*n)*n^2 := by
  have hd : Dist (J/n^2) 1 n J (J%n^2) := Or.inl (by
    rw [Nat.one_mul,Nat.mul_comm (J/n^2),Nat.div_add_mod])
  have np := Nat.pow_pos (n := 2) hn
  have hp : 0 < Nat.gcd s (2*m^2*n) := by
    exact Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm)) hn)
  unfold score
  rw [lcm_eq hn hd]
  apply Nat.max_le.mpr
  exact ⟨Nat.le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hn)
    (Nat.le_mul_of_pos_left _ hp),Nat.mul_le_mul (Nat.le_of_dvd hp (mult_dvd hn f))
    (Nat.le_of_lt (Nat.mod_lt _ np))⟩

/-- Only the gap and balance are needed on each of the three charts. -/
def Chart (s k Y m n J : Nat) :=
  0 < m ∧ 0 < n ∧ 0 < J ∧ k = 2*m^2*n ∧ ∃ y, Y = m*y ∧ 3*s*J = n*(4*n^2*m^2+3*y^2)

theorem Chart.bound {Y : Nat} (h : Chart s k Y m n J) :
    4*m^4*score n J ≤ Nat.gcd s k*k^2 := by
  obtain ⟨hm,hn,_,rfl,y,_,f⟩ := h
  have := Nat.mul_le_mul_left (4*m^4) (score_bound hm hn f)
  grind

/-- Product over one choice of step per arrangement. In particular
the minimum score is ≤ k^(7/3)/4 even using just step one. -/
theorem product {w : Quad} (hw : Good N w) (prim : Rotation.gcd w = 1)
    {m₁ m₂ m₃ n₁ n₂ n₃ J₁ J₂ J₃ : Nat} (hk : k = w.c+w.d-(w.a+w.b))
    (h₁ : Chart (w.a+w.b) k (w.d-w.c) m₁ n₁ J₁)
    (h₂ : Chart (w.b-w.d) k (w.c+w.a) m₂ n₂ J₂)
    (h₃ : Chart (w.b-w.c) k (w.d+w.a) m₃ n₃ J₃) :
    64*(m₁*m₂*m₃)^4*(score n₁ J₁ * score n₂ J₂ * score n₃ J₃) ≤ k^7 := by
  obtain ⟨_,ac,cd,db,_,he⟩ := hw
  have g := gap ac cd db he
  have eq := SlopeProduct.gcd_product ac cd db he prim
  rw [← hk,show w.c+w.d = k+(w.a+w.b) by omega,show w.c-w.a = k+(w.b-w.d) by omega,
    show w.d-w.a = k+(w.b-w.c) by omega,Nat.gcd_add_self_left,Nat.gcd_add_self_left,
    Nat.gcd_add_self_left,Nat.gcd_comm k,Nat.gcd_comm k,Nat.gcd_comm k] at eq
  have hb := Nat.mul_le_mul (Nat.mul_le_mul h₁.bound h₂.bound) h₃.bound
  calc
    _ ≤ _ := Nat.le_trans (Nat.le_of_eq (by
      show 64*(m₁*m₂*m₃)^4*(score n₁ J₁ * score n₂ J₂ * score n₃ J₃) =
        4*m₁^4*score n₁ J₁ * (4*m₂^4*score n₂ J₂) * (4*m₃^4*score n₃ J₃)
      grind)) hb
    _ = _ := by
      rw [show Nat.gcd (w.a+w.b) k*k^2*(Nat.gcd (w.b-w.d) k*k^2)*
        (Nat.gcd (w.b-w.c) k*k^2) =
        (Nat.gcd (w.a+w.b) k * Nat.gcd (w.b-w.d) k * Nat.gcd (w.b-w.c) k)*k^6 by grind,eq]
      grind

end Erdos1206.ProgressionScores
