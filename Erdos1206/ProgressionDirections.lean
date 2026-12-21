import Erdos1206.ProgressionDual

/-!
Arbitrary prescribed rational values of J/(2n²). At the full step
each direction has only a divisor's worth of labels. A split at
n ≍ √A gives the fourth-root dependence on the number A of directions.
-/
namespace Erdos1206.ProgressionDirections
open Collisions ProgressionRays ProgressionCount ProgressionHeight ProgressionMaximal
open ProgressionAverage

variable {N W T n J q h K A V : Nat} {w : Quad} {S : Nat × Nat → Prop}

/-- A test on the row itself, without reference to a step. -/
def Hit (S : Nat × Nat → Prop) (w : Quad) : Prop :=
  let k := w.c+w.d-(w.a+w.b)
  ∃ q h, S (q,h) ∧ 0 < h ∧ q.Coprime h ∧
    h*(3*(w.d-w.c)^2+k^2) = 3*k*(w.a+w.b)*q

theorem hit_iff {m : Nat} (a : On N W n J (m,w)) (hn : 0 < n) :
    Hit S w ↔ ∃ q h, S (q,h) ∧ 0 < h ∧ q.Coprime h ∧ h*J = 2*n^2*q := by
  have gap : w.c+w.d-(w.a+w.b) = 2*m^2*n := by rw [a.label.gap,Nat.add_sub_cancel_left]
  have bal : 3*(w.a+w.b)*J = n*(4*n^2*m^2+3*(coord (m,w)).y^2) := a.balance hn
  have eq (h : Nat) :
      n*(h*(3*(w.d-w.c)^2+(2*m^2*n)^2)) = (3*m^2*(w.a+w.b))*(h*J) := by
    rw [a.diffs.2,show 3*m^2*(w.a+w.b)*(h*J) = m^2*h*(3*(w.a+w.b)*J) by grind,bal]
    grind
  have eq' (q : Nat) : n*(3*(2*m^2*n)*(w.a+w.b)*q) = (3*m^2*(w.a+w.b))*(2*n^2*q) := by grind
  unfold Hit
  simp only [gap]
  constructor
  · rintro ⟨q,h,s,hp,co,e⟩
    refine ⟨q,h,s,hp,co,?_⟩
    have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) (Nat.pow_pos (n := 2) a.pos))
      (Nat.add_pos_left a.good.1 w.b)
    exact Nat.eq_of_mul_eq_mul_left pos (by rw [← eq,← eq',e])
  · rintro ⟨q,h,s,hp,co,e⟩
    exact ⟨q,h,s,hp,co,Nat.eq_of_mul_eq_mul_left hn (by rw [eq,eq',e])⟩

/-- At the full step the denominator h is a multiple of n. -/
theorem dvd_den (a : On N W n J (step w,w)) (hn : 0 < n)
    (e : h*J = 2*n^2*q) : n ∣ h := by
  have d1 : 2*n^2 ∣ h*J := ⟨q,e⟩
  have d2 := Nat.dvd_gcd (Nat.dvd_add d1 (Nat.dvd_mul_left _ h)) d1
  rw [← Nat.mul_add,Nat.gcd_mul_left] at d2
  have d3 := Nat.dvd_trans d2 (Nat.mul_dvd_mul (Nat.dvd_refl h) (small_gcd a rfl hn))
  rw [show 2*n^2 = n*(2*n) by grind] at d3
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos (by decide) hn) d3

def Labels (N : Nat) (S : Nat × Nat → Prop) (z : Nat × Nat) :=
  ∃ q h, S (q,h) ∧ 0 < h ∧ h ≤ limit N ∧ z.1 ∣ h ∧ h*z.2 = 2*z.1^2*q

theorem labels (ht : FewDivisors (limit N) T) (test : Count S A) :
    Count (Labels N S) (A*T) := by
  apply test.index (fun z i => 0 < z.2 ∧ z.2 ≤ limit N ∧ i.1 ∣ z.2 ∧ z.2*i.2 = 2*i.1^2*z.1)
  · rintro i ⟨q,h,t,e⟩
    exact ⟨(q,h),t,e⟩
  rintro ⟨q,h⟩ _
  by_cases b : 0 < h ∧ h ≤ limit N
  case neg => exact Count.empty fun _ x => b ⟨x.2.1,x.2.2.1⟩
  apply (ht h b.1 b.2).pull Prod.fst (fun _ x => x.2.2.2.1)
  intro x hx y hy e
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_left b.1 (by
    rw [hx.2.2.2.2,hy.2.2.2.2,e]))

theorem covered (ex : Extract N) (hw : Good N w) (prim : Rotation.gcd w = 1) (hit : Hit S w) :
    ∃ n J, 0 < n ∧ 0 < J ∧ Labels N S (n,J) ∧ On N N n J (step w,w) := by
  obtain ⟨hm,red⟩ := reduced hw prim
  obtain ⟨n,J,hn,hj,hl⟩ := ex _ hm _ hw red
  have a := on_of_label hm hw red hl
  obtain ⟨q,h,mem,hp,co,e⟩ := (hit_iff a hn).mp hit
  have d : h ∣ 2*n^2 := co.symm.dvd_of_dvd_mul_right ⟨J,e.symm⟩
  have le : h ≤ limit N := by
    have := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pow_pos hn)) d
    have size := hl.size hw hm (Nat.le_mul_of_pos_left N (Nat.pow_pos (n := 2) hm))
    have np : 0 < N := by omega
    have : n^2 ≤ N^(4*3) := Nat.le_trans (Nat.pow_le_pow_left (by omega) 2)
      (Nat.pow_le_pow_right np (by decide : 2 ≤ 4*3))
    unfold limit
    rw [Nat.mul_pow,← Nat.pow_mul]
    omega
  exact ⟨n,J,hn,hj,⟨q,h,mem,hp,le,dvd_den a hn e,e⟩,a⟩

/-- With K = ⌈√A⌉ and V = ⌈√(1536 N K)⌉, the two costs before
divisor factors are A and √N A^(1/4), uniformly in the chosen slopes. -/
theorem count (ex : Extract N) (hN : 0 < N) (ht : FewDivisors (limit N) T)
    (hT : 0 < T) (ha : 0 < A) (hk : A ≤ K^2)
    (hv : 1536*N*K ≤ V^2) (hv' : V ≤ limit N) (test : Count S A) :
    Count (fun w => Good N w ∧ Rotation.gcd w = 1 ∧ Hit S w)
      ((2*A+V)*T^5 + V*T^8) := by
  have lbl := labels ht test
  let R := V/A+1
  have kp : 0 < K := by
    by_cases h : K = 0
    · simp [h] at hk; omega
    · omega
  have large : 1536*N ≤ K^3*R^2 := by
    have vr : V ≤ A*R := Nat.le_of_lt (Nat.lt_mul_div_succ _ ha)
    have := Nat.le_trans hv (Nat.pow_le_pow_left (Nat.le_trans vr (Nat.mul_le_mul_right R hk)) 2)
    apply Nat.le_of_mul_le_mul_right _ kp
    grind
  have big : Count (fun i : Entry => i.1 = step i.2 ∧
      ∃ n J, K ≤ n ∧ 0 < J ∧ Labels N S (n,J) ∧ On N N n J i) (A*T*(T^4*R)) := by
    apply lbl.index (fun z i => K ≤ z.1 ∧ 0 < z.2 ∧ On N N z.1 z.2 i)
    · rintro i ⟨_,n,J,hn,hj,hp,h⟩
      exact ⟨(n,J),hp,hn,hj,h⟩
    rintro ⟨n,J⟩ _
    by_cases ok : ∃ w, K ≤ n ∧ 0 < J ∧ On N N n J (step w,w)
    case neg =>
      apply Count.empty
      rintro ⟨m,w⟩ ⟨⟨eq,_⟩,a,b,c⟩
      change m = step w at eq
      subst m
      exact ok ⟨w,a,b,c⟩
    obtain ⟨w,hn,hj,h⟩ := ok
    have np := Nat.lt_of_lt_of_le kp hn
    have hR := Nat.le_trans large (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3))
    exact (by_first_full hN ht np hj (Nat.succ_pos _) hR (small_gcd h rfl np)).mono
      (fun _ h => h.2.2.2)
  have both := (ProgressionHeight.count hN ht hT hv hv' lbl).union big
  apply (both.le ?_).pull (fun w => (step w,w)) _ (fun _ _ _ _ e => (Prod.mk.inj e).2)
  · have ar : A*R ≤ V+A := by
      unfold R
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    have := Nat.mul_le_mul_right (T^5) ar
    grind
  · rintro w ⟨hw,pr,hit⟩
    obtain ⟨n,J,hn,hj,hp,h⟩ := covered ex hw pr hit
    rcases Nat.le_total n K with le|le
    · exact Or.inl ⟨n,J,hn,hj,hp,Or.inl (Nat.mul_le_mul le
        (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)),h⟩
    exact Or.inr ⟨rfl,n,J,le,hj,hp,h⟩

/-- Allow an arbitrary family of rational directions in each shell. -/
def Few (t B : Nat) (P : Quad → Prop) : Prop :=
  ∀ U : Nat, 0 < U → ∃ S : Nat × Nat → Prop, Count S (B*(2*U)^(3*t-2)) ∧
    ∀ w, Good ((2*U)^(3*t)) w → U^(3*t) ≤ w.b → P w → Rotation.gcd w = 1 ∧ Hit S w

theorem sparse {P : Quad → Prop} {t B : Nat}
    (ex : ∀ N, Extract N) (hs : Few t B P) : Sparse t B P := by
  intro U T hu hT ht
  obtain ⟨S,hs,inc⟩ := hs U hu
  refine ⟨_,(labels ht hs).le (Nat.mul_le_mul_left _
    (by simpa using Nat.pow_le_pow_right hT (by decide : 1 ≤ 4))),?_⟩
  intro w hw hb p
  obtain ⟨prim,hit⟩ := inc w hw hb p
  obtain ⟨n,J,hn,hj,hp,h⟩ := covered (ex _) hw prim hit
  exact ⟨prim,n,J,hn,hj,hp,h.label⟩

/-- Directions of bounded height q+h. -/
def Low (t : Nat) (w : Quad) : Prop :=
  Rotation.gcd w = 1 ∧ Hit (fun z => 0 < z.1 ∧ (z.1+z.2)^(6*t) ≤ w.b^(3*t-2)) w

theorem low_few {t : Nat} (ht : 3 ≤ t) : Few t 1 (Low t) := by
  intro U hu
  let R := (2*U)^(3*t-2)
  let M := Nat.sqrt R
  let S := fun z : Nat × Nat => (0 < z.1 ∧ z.1 ≤ M) ∧ (0 < z.2 ∧ z.2 ≤ M)
  have size : Count S (M*M) := by
    apply (Count.interval M).index (fun i z => z.1 = i)
    · exact fun _ h => ⟨_,h.1,rfl⟩
    intro i _
    exact (Count.interval M).pull Prod.snd (fun _ h => h.1.2)
      (fun _ a _ b e => Prod.ext (a.2.trans b.2.symm) e)
  refine ⟨S,size.le (by rw [Nat.one_mul]; exact Nat.sqrt_le R),?_⟩
  rintro w hw _ ⟨pr,q,h,⟨qp,bd⟩,hp,co,e⟩
  have sq : (q+h)^2 ≤ R := by
    apply (Nat.pow_le_pow_iff_left (by omega : 3*t ≠ 0)).mp
    have := Nat.le_trans bd (Nat.pow_le_pow_left hw.2.2.2.2.1 (3*t-2))
    unfold R
    rw [← Nat.pow_mul,← Nat.pow_mul,show 2*(3*t)=6*t by omega,Nat.mul_comm (3*t-2)]
    rwa [← Nat.pow_mul (2*U)] at this
  have le : q+h ≤ M := by
    have : R < (M+1)^2 := by rw [Nat.pow_two]; exact Nat.lt_succ_sqrt _
    exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2) sq) this
  exact ⟨pr,q,h,⟨⟨qp,by omega⟩,hp,by omega⟩,hp,co,e⟩

end Erdos1206.ProgressionDirections
