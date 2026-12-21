import Erdos1206.ProgressionChoice
import Erdos1206.Density

/-!
If lcm(n,J) ≤ b^(1−δ) for fixed δ > 0, the reciprocal heights are
summable even counting a height separately for each collision.
For δ = 4/(3t) this applies whenever the reduced step is at least
b^(1/3 + 1/(3t)).
-/

namespace Erdos1206.ProgressionTail
open Collisions ProgressionAverage ProgressionCount

def Large (t : Nat) (q : Quad) :=
  ∃ m, 0 < m ∧ Reduced m q ∧ q.b^(t+1) ≤ m^(3*t)

variable {t U N : Nat}

/-- A positive label with least common multiple below a fixed power
of the height. No restriction on the size of the reduced step. -/
def Short (t : Nat) (q : Quad) :=
  ∃ m n J, 0 < m ∧ 0 < n ∧ 0 < J ∧ Reduced m q ∧ Label m n J q ∧
    (Nat.lcm n J)^(3*t) ≤ q.b^(3*t-4)

private theorem label_bounds {m n J B : Nat} {q : Quad} (hm : 0 < m)
    (hn : 0 < n) (hj : 0 < J) (hq : Good B q) (hl : Label m n J q) :
    n ≤ B ∧ J ≤ B^2/2 ∧ m^6*Nat.lcm n J ≤ B^3 := by
  have hp := Nat.pow_pos (n := 2) hm
  have a := hl.size hq hm (Nat.le_mul_of_pos_left B hp)
  refine ⟨by omega,a.2,?_⟩
  have he := hl.gap
  have hs := hl.rem
  obtain ⟨_,_,_,hd,hb,_⟩ := hq
  have h1 : m^2*n ≤ B := by rw [Nat.mul_assoc 2] at he; omega
  have h2 : m^4*J ≤ B^2 := by
    have := Nat.pow_le_pow_left (show q.b-q.a ≤ B by omega) 2
    rw [Nat.mul_assoc 2 (m^4)] at hs
    omega
  have ht := Nat.mul_le_mul h1 h2
  have hu := Nat.mul_le_mul_left (m^6) (Nat.lcm_le_mul hn hj)
  grind

/-- The large-step condition implies the lcm condition. -/
theorem large_step {q : Quad} (ex : Extract q.b) (ht : 3 ≤ t)
    (hq : Good q.b q) (h : Large t q) : Short t q := by
  obtain ⟨m,hm,hr,hb⟩ := h
  obtain ⟨n,J,hn,hj,hl⟩ := ex _ hm _ hq hr
  refine ⟨m,n,J,hm,hn,hj,hr,hl,?_⟩
  have bp : 0 < q.b := by unfold Good at hq; omega
  have h1 := Nat.pow_le_pow_left (label_bounds hm hn hj hq hl).2.2 (3*t)
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm 6,Nat.pow_mul,← Nat.pow_mul q.b] at h1
  have h2 := Nat.mul_le_mul_right ((Nat.lcm n J)^(3*t)) (Nat.pow_le_pow_left hb 6)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 6) (Nat.pow_pos (n := t+1) bp))
  refine Nat.le_trans (Nat.le_trans h2 h1) ?_
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right bp (by omega)

def Bounded (R : Nat) (z : Nat × Nat) :=
  0 < z.1 ∧ 0 < z.2 ∧ Nat.lcm z.1 z.2 ≤ R

theorem labels {R T : Nat} (ht : FewDivisors R T) :
    Count (Bounded R) (R*(T*T)) := by
  apply (Count.interval R).index (fun v i => Nat.lcm i.1 i.2 = v)
  · exact fun _ h => ⟨_,⟨Nat.lcm_pos h.1 h.2.1,h.2.2⟩,rfl⟩
  intro v hv
  have tv := ht v hv.1 hv.2
  apply tv.index (fun n i => i.1 = n)
  · rintro i ⟨_,rfl⟩
    exact ⟨_,Nat.dvd_lcm_left _ _,rfl⟩
  intro n _
  apply tv.pull Prod.snd
  · rintro i ⟨⟨_,rfl⟩,_⟩
    exact Nat.dvd_lcm_right _ _
  exact fun _ h _ k e => Prod.ext (h.2.trans k.2.symm) e

/-- Use the individual Pell bound up to step M and the joint ray
bound from step M onwards. -/
theorem short_count {M R W T : Nat} (hp : 0 < N) (hm : 0 < M) (hr : R ≤ N)
    (hw : N ≤ M*W) (hw' : W ≤ N) (ht : FewDivisors (limit N) T) (hT : 0 < T) :
    Count (fun q => Good N q ∧ ∃ m n J, 0 < m ∧ Reduced m q ∧ Label m n J q ∧ Bounded R (n,J))
      (M*(R*(T*T)*(T*(T*T))) + (R*(T*T)*T^4 + 10*W*T^8)) := by
  have ht1 : (3*N^2*N)^2 ≤ limit N := by
    have := Nat.pow_le_pow_right hp (show 6 ≤ 12 by decide)
    unfold limit
    grind
  have hn := Nat.pow_le_pow_right hp (show 1 ≤ 6 by decide)
  rw [Nat.pow_one] at hn
  have hb : R ≤ limit N := Nat.le_trans (by grind) ht1
  have hc := labels (R := R) (T := T) (fun i a b => ht i a (Nat.le_trans b hb))
  have small : Count (fun q => Good N q ∧ ∃ m n J, (0 < m ∧ m ≤ M) ∧
      Label m n J q ∧ Bounded R (n,J)) (M*(R*(T*T)*(T*(T*T)))) := by
    apply (Count.interval M).index (fun m q => ∃ n J, Label m n J q ∧ Bounded R (n,J))
    · rintro q ⟨_,m,n,J,h,he⟩
      exact ⟨m,h,n,J,he⟩
    intro m hm
    apply hc.index (fun z q => Label m z.1 z.2 q)
    · rintro q ⟨_,n,J,he,hb⟩
      exact ⟨(n,J),hb,he⟩
    rintro ⟨n,J⟩ hz
    by_cases hj : J ≤ N^2/2
    · apply (fibre (N := N) (H := N) (T := T)
        (fun i a b => ht i a (Nat.le_trans b ht1)) hm.1 hz.1 hz.2.1 hj).mono
      exact fun _ h => ⟨h.1.1.1,h.2⟩
    exact Count.empty fun _ h => hj (label_bounds hm.1 hz.1 hz.2.1 h.1.1.1 h.2).2.1
  have hbud := budget_le hp (Nat.le_refl N) hw'
  obtain ⟨l,hl,hmem⟩ := count_by_labels (N := N) (T := T)
    (fun i a b => ht i a (Nat.le_trans b hbud)) hT hc
  have big : Count (fun q => Good N q ∧ ∃ m n J, M ≤ m ∧ Reduced m q ∧
      Label m n J q ∧ Bounded R (n,J)) (R*(T*T)*T^4+10*W*T^8) := by
    refine ⟨l.map Prod.snd,by simpa,?_⟩
    rintro q ⟨hq,m,n,J,h,hd,he,hb⟩
    have mp := Nat.lt_of_lt_of_le hm h
    have hh := label_bounds mp hb.1 hb.2.1 hq he
    have w : (q.b-q.a)/m ≤ W := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul mp).mpr
      rw [Nat.mul_comm,Nat.mul_succ]
      have := Nat.mul_le_mul_right W h
      have := hq.2.2.2.2.1
      omega
    exact List.mem_map.mpr ⟨(m,q),hmem _ ⟨n,J,⟨hb.1,hh.1⟩,⟨hb.2.1,by omega⟩,
      hb,mp,w,hq,hd,he⟩,rfl⟩
  apply (small.union big).mono
  rintro q ⟨hq,m,n,J,h,hd,he,hb⟩
  rcases Nat.le_total m M with h' | h'
  · exact Or.inl ⟨hq,m,n,J,⟨h,h'⟩,he,hb⟩
  · exact Or.inr ⟨hq,m,n,J,h',hd,he,hb⟩

-- T^8 costs at most one power of U when the height is (2U)^(3t).
theorem subpower (ht : 3 ≤ t) :
    ∃ K : Nat, ∀ U : Nat, 0 < U →
      ∃ T : Nat, 0 < T ∧ T^8 ≤ K*U ∧ FewDivisors (limit ((2*U)^(3*t))) T := by
  let a := 36*t
  let s := 8*a
  have ha : 0 < a := by unfold a; omega
  have hs : 0 < s := Nat.mul_pos (by decide) ha
  let K := (s^s)^(2^s-2)*(32^3*2^a)
  have kp : 0 < K := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hs))
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  refine ⟨K,fun U hu => ?_⟩
  have h : limit ((2*U)^(3*t)) = 32^3*2^a*U^a := by
    unfold limit
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,show 3*t*(4*3) = a by unfold a; omega,
      Nat.mul_pow,Nat.mul_assoc]
  obtain ⟨T,hT,hb,hc⟩ := Alteration.uniform s hs (limit ((2*U)^(3*t)))
    (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide) hu)))))
  refine ⟨T,hT,?_,hc⟩
  rw [h,← Nat.mul_assoc] at hb
  have hp := Nat.pow_le_pow_right kp (show 1 ≤ a from ha)
  rw [Nat.pow_one] at hp
  apply Nat.le_of_not_gt
  intro hi
  have h1 := Nat.pow_lt_pow_left hi (Nat.ne_of_gt ha)
  rw [Nat.mul_pow,← Nat.pow_mul] at h1
  exact Nat.not_lt_of_ge (Nat.le_trans hb (Nat.mul_le_mul_right _ hp)) h1

private theorem scale_bound {K T R W : Nat} (hu : 0 < U)
    (hT : 0 < T) (hk : T^8 ≤ K*U) (F : Nat)
    (hr : U^2*R = W) (hw : U^2*W = F*U^(3*t)) :
    U*(U^2*(R*(T*T)*(T*(T*T))) + (R*(T*T)*T^4+10*W*T^8)) ≤
      12*F*K*U^(3*t) := by
  have h5 := Nat.pow_le_pow_right hT (by decide : 5 ≤ 8)
  have h6 := Nat.pow_le_pow_right hT (by decide : 6 ≤ 8)
  have rw' := Nat.le_trans (Nat.le_mul_of_pos_left R (Nat.pow_pos (n := 2) hu)) (Nat.le_of_eq hr)
  have h1 := Nat.mul_le_mul_left W h5
  have h2 := Nat.mul_le_mul rw' h6
  have h3 := Nat.mul_le_mul_left (U*12*W) hk
  have hs : U^2*(R*(T*T)*(T*(T*T))) + (R*(T*T)*T^4+10*W*T^8) ≤
      12*W*T^8 := by
    rw [show U^2*(R*(T*T)*(T*(T*T))) = U^2*R*T^5 by grind,hr]
    grind
  have := Nat.mul_le_mul_left U hs
  have := Nat.mul_le_mul_right (12*K) (Nat.le_of_eq hw)
  grind

/-- Power saving on each geometric interval. The constant depends only on t. -/
theorem scales (ht : 3 ≤ t) :
    ∃ K : Nat, ∀ U : Nat, 0 < U → ∃ A,
      Count (fun q => Good ((2*U)^(3*t)) q ∧ U^(3*t) ≤ q.b ∧ Short t q) A ∧
        U*A ≤ K*U^(3*t) := by
  obtain ⟨K,hK⟩ := subpower ht
  let F := 2^(3*t)
  refine ⟨12*F*K,fun U hu => ?_⟩
  let R := F*U^(3*t-4)
  let W := F*U^(3*t-2)
  let B := (2*U)^(3*t)
  have up : 0 < U^2 := Nat.pow_pos hu
  have bp : 0 < B := Nat.pow_pos (Nat.mul_pos (by decide) hu)
  have hr : U^2*R = W := by
    unfold R W
    rw [Nat.mul_left_comm,← Nat.pow_add,show 2+(3*t-4) = 3*t-2 by omega]
  have hw : U^2*W = F*U^(3*t) := by
    unfold W
    rw [Nat.mul_left_comm,← Nat.pow_add,show 2+(3*t-2) = 3*t by omega]
  have hw' : U^2*W = B := by rw [hw]; exact (Nat.mul_pow _ _ _).symm
  have wle : W ≤ B := Nat.le_trans (Nat.le_mul_of_pos_left W up) (Nat.le_of_eq hw')
  have rle : R ≤ B := Nat.le_trans (Nat.le_mul_of_pos_left R up) (Nat.le_trans (Nat.le_of_eq hr) wle)
  obtain ⟨T,hT,hk,hcov⟩ := hK U hu
  refine ⟨_,(short_count bp up rle (Nat.le_of_eq hw'.symm) wle hcov hT).mono ?_,scale_bound hu hT hk F hr hw⟩
  rintro q ⟨hq,_,m,n,J,hm,hn,hj,hd,he,hb⟩
  have hs : Nat.lcm n J ≤ (2*U)^(3*t-4) := by
    apply (Nat.pow_le_pow_iff_left (by omega : 3*t ≠ 0)).mp
    have := Nat.le_trans hb (Nat.pow_le_pow_left hq.2.2.2.2.1 (3*t-4))
    rw [← Nat.pow_mul,Nat.mul_comm (3*t-4),Nat.pow_mul (2*U) (3*t) (3*t-4)]
    exact this
  rw [Nat.mul_pow] at hs
  exact ⟨hq,m,n,J,hm,hd,he,hn,hj,Nat.le_trans hs (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)))⟩

def weight (N : Nat) (l : List Quad) := (l.map fun q => N/q.b).sum

private theorem floor_sum (B N : Nat) (l : List Quad) (hb : ∀ q ∈ l, B ≤ q.b) :
    B*weight N l ≤ l.length*N := by
  induction l with
  | nil => simp [weight]
  | cons q l ih =>
    have h := ih (fun q' h => hb q' (List.mem_cons_of_mem _ h))
    have h1 := Nat.le_trans (Nat.mul_le_mul_right (N/q.b) (hb q (.head _))) (Nat.mul_div_le N q.b)
    simp only [weight,List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul] at h ⊢
    omega

/-- Count all dilations, with a quantitative estimate on the tail.
No primitivity requirement on the rows in the covering list. -/
theorem summable_of_scales {P : Quad → Prop} (ht : 3 ≤ t)
    (hs : ∃ K : Nat, ∀ U : Nat, 0 < U → ∃ A,
      Count (fun q => Good ((2*U)^(3*t)) q ∧ U^(3*t) ≤ q.b ∧ P q) A ∧
        U*A ≤ K*U^(3*t)) :
    ∃ C : Nat, ∀ U N : Nat, 0 < U → ∃ l : List Quad,
      (∀ q, Good N q → U^(3*t) ≤ q.b → P q → q ∈ l) ∧ U*weight N l ≤ C*N := by
  obtain ⟨K,hK⟩ := hs
  refine ⟨2*K,fun U N hu => ?_⟩
  suffices ∀ j U : Nat, 0 < U → N < 2^j*U → ∃ l : List Quad,
      (∀ q, Good N q → U^(3*t) ≤ q.b → P q → q ∈ l) ∧
        U*weight N l ≤ 2*K*N by
    exact this N U hu (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ hu))
  intro j
  induction j with
  | zero =>
    intro V hv hN
    rw [Nat.pow_zero,Nat.one_mul] at hN
    have hh := Nat.pow_le_pow_right hv (show 1 ≤ 3*t by omega)
    rw [Nat.pow_one] at hh
    exact ⟨[],fun q hq hb _ => by have := hq.2.2.2.2.1; omega,by simp [weight]⟩
  | succ j ih =>
    intro V hv hN
    rw [Nat.pow_succ,Nat.mul_assoc] at hN
    obtain ⟨l,hl,hw⟩ := ih (2*V) (by omega) hN
    obtain ⟨A,⟨rows,hr,hmem⟩,ha⟩ := hK V hv
    let r := rows.filter fun q => decide (V^(3*t) ≤ q.b)
    have hlen : r.length ≤ A := Nat.le_trans (List.length_filter_le _ _) hr
    have h1 := floor_sum (V^(3*t)) N r (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have h2 := Nat.mul_le_mul_left V (Nat.le_trans h1 (Nat.mul_le_mul_right N hlen))
    have h3 := Nat.mul_le_mul_right N ha
    have h4 : V*weight N r ≤ K*N := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3*t) hv)
      grind
    refine ⟨r++l,?_,?_⟩
    · intro q hq hb he
      apply List.mem_append.mpr
      rcases Nat.le_total ((2*V)^(3*t)) q.b with h | h
      · exact Or.inr (hl q hq h he)
      · obtain ⟨a,b,c,d,_,eq⟩ := hq
        exact Or.inl (List.mem_filter.mpr ⟨hmem _ ⟨⟨a,b,c,d,h,eq⟩,hb,he⟩,decide_eq_true hb⟩)
    · rw [show weight N (r++l) = weight N r + weight N l by simp [weight]]
      grind

theorem summable (ht : 3 ≤ t) :
    ∃ C : Nat, ∀ U N : Nat, 0 < U → ∃ l : List Quad,
      (∀ q, Good N q → U^(3*t) ≤ q.b → Short t q → q ∈ l) ∧ U*weight N l ≤ C*N :=
  summable_of_scales ht (scales ht)

/-- Exclude every multiple of every height with a short label, at positive lower
density simultaneously on all prefixes. -/
theorem dense_of_summable {P : Quad → Prop}
    (hs : ∃ C : Nat, ∀ U N : Nat, 0 < U → ∃ l : List Quad,
      (∀ q, Good N q → U^(3*t) ≤ q.b → P q → q ∈ l) ∧ U*weight N l ≤ C*N) :
    Density.Dense (Density.Free (fun b => ∃ q, Good b q ∧ q.b = b ∧ P q)) := by
  let B (b : Nat) := ∃ q, Good b q ∧ q.b = b ∧ P q
  obtain ⟨C,hC⟩ := hs
  have pos (b : Nat) (hb : B b) : 1 < b := by
    obtain ⟨q,⟨ha,hc,hcd,hd,hb,_⟩,_⟩ := hb
    omega
  have cost : Density.Budget B C := by
    intro N _
    obtain ⟨l,mem,hw⟩ := hC 1 N (by decide)
    rw [Nat.one_mul] at hw
    refine ⟨l.map Quad.b,?_,by simpa only [Density.weight,List.map_map,Function.comp_def,weight]⟩
    rintro b ⟨q,⟨a,c,d,e,h,eq⟩,rfl,he⟩ hb
    exact List.mem_map.mpr ⟨q,mem _ ⟨a,c,d,e,hb,eq⟩ (by rw [Nat.one_pow]; omega) he,rfl⟩
  have free : Density.Free B 1 := fun b h hd => Nat.not_lt_of_ge
    (Nat.le_of_dvd Nat.zero_lt_one hd) (pos b h)
  simpa only [Nat.one_mul] using Density.free_dense cost Nat.zero_lt_one free
    (fun b h => Nat.lt_trans Nat.zero_lt_one (pos b h))

theorem dense (ht : 3 ≤ t) :
    Density.Dense (Density.Free (fun b => ∃ q, Good b q ∧ q.b = b ∧ Short t q)) :=
  dense_of_summable (summable ht)

end Erdos1206.ProgressionTail
