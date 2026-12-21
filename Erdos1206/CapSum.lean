import Erdos1206.Dilation
import Erdos1206.Slopes
import Erdos1206.ProgressionTail

/-! A summation lemma for arbitrary integer charges on cube collisions.
The scale condition corresponds to decay h^(-(t+2)/(3t)) in primitive
height h. No primitivity or multiplicity assumptions on counting covers
are needed. -/
namespace Erdos1206.CapSum
open Collisions

def ht (q : Quad) := q.b / Rotation.gcd q

theorem height_bounds {N : Nat} {q : Quad} (g : Good N q) :
    0 < ht q ∧ ht q ≤ N ∧ Rotation.gcd q * ht q = q.b := by
  have he : Rotation.gcd q * ht q = q.b :=
    congrArg Quad.b (Dilation.restore (q := q) rfl)
  have hl := g.2.2.2.2.1
  have hb : 0 < q.b := by unfold Good at g; omega
  refine ⟨?_,Nat.le_trans (Nat.div_le_self _ _) hl,he⟩
  exact Nat.pos_of_mul_pos_left (he.symm ▸ hb : 0 < Rotation.gcd q * ht q)

private theorem band {N B H R : Nat} (pb : 0 < B) (pool : Count (Good H) R) :
    Count (fun q => Good N q ∧ B ≤ ht q ∧ ht q ≤ H) (N / B * R) := by
  apply (Count.interval (N/B)).index (fun d q => Rotation.gcd q = d)
  · rintro q ⟨g,lo,_⟩
    have le := Nat.le_trans (Nat.mul_le_mul_left (Rotation.gcd q) lo)
      (Nat.le_trans (Nat.le_of_eq (height_bounds g).2.2) g.2.2.2.2.1)
    exact ⟨_,⟨Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ g.1),
      (Nat.le_div_iff_mul_le pb).mpr le⟩,rfl⟩
  intro d hd
  apply pool.pull (Dilation.divide d)
  · rintro q ⟨⟨g,_,hi⟩,eq⟩
    have r := (Dilation.dilate_iff hd.1 N (Dilation.divide d q)).mp
      (by rw [Dilation.restore eq]; exact ⟨g,eq⟩)
    unfold ht at hi
    rw [eq] at hi
    obtain ⟨a,b,c,e,_,f⟩ := r.1
    exact ⟨a,b,c,e,hi,f⟩
  · intro q h q' h' e
    have eq := congrArg (Narrow.dil d) e
    rwa [Dilation.restore h.2,Dilation.restore h'.2] at eq

/-- On heights U^(3t) through (2U)^(3t) the number of rows including
all dilations is at most C N U^(t+1). -/
theorem scales {t : Nat} (pt : 3 ≤ t) :
    ∃ C : Nat, ∀ U N : Nat, 0 < U →
      Count (fun q => Good N q ∧ U^(3*t) ≤ ht q ∧ ht q ≤ (2*U)^(3*t))
        (C*N*U^(t+1)) := by
  obtain ⟨K,hK⟩ := ProgressionTail.subpower pt
  refine ⟨6912 * 2^(3*t) * 3 * 2^t * K * 2,fun U N hu => ?_⟩
  let H := (2*U)^(3*t)
  let R := 3*(2*U)^t
  have ph : 0 < H := Nat.pow_pos (by omega : 0 < 2*U)
  obtain ⟨T,pt',hk,div⟩ := hK (2*U) (by omega)
  have big : 4*H ≤ (2*(2*U))^(3*t) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 3*t by omega)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ h
  have cmp : Slopes.bound (2*H) ≤ ProgressionAverage.limit ((2*(2*U))^(3*t)) := by
    let X := (2*(2*U))^(3*t)
    have h : X^12 ≤ (32*X^4)^3 := by
      rw [Nat.mul_pow 32,← Nat.pow_mul X 4]
      exact Nat.le_mul_of_pos_left _ (by decide : 0 < 32^3)
    rw [Slopes.bound,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.pow_le_pow_left big 12) h
  have hr : 16*H ≤ R^3 := by
    unfold R H
    rw [Nat.mul_pow 3,← Nat.pow_mul,Nat.mul_comm t]
    exact Nat.mul_le_mul_right _ (by decide)
  have count := Slopes.count ph (T := T) (fun n pn hn => div n pn (Nat.le_trans hn cmp)) hr
  apply (band (N := N) (Nat.pow_pos (n := 3*t) hu) count).le
  have small := Nat.le_trans (Nat.pow_le_pow_right pt' (by decide : 6 ≤ 8)) hk
  have a := Nat.mul_le_mul_left (N/U^(3*t) * (6912*H*R)) small
  have b := Nat.mul_le_mul_left (6912*2^(3*t)*3*2^t*K*2*U^(t+1))
    (Nat.div_mul_le_self N (U^(3*t)))
  rw [← Nat.mul_assoc]
  refine Nat.le_trans a (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans b (Nat.le_of_eq ?_)))
  · unfold H R
    rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_succ U t]
    grind
  · grind

def Charge (t N Z : Nat) (w : Quad → Nat) :=
  ∀ q, Good N q → ∀ U : Nat, 0 < U → U^(3*t) ≤ ht q → U^(t+2)*w q ≤ Z

private theorem sum_bound {a z : Nat} {w : Quad → Nat} {l : List Quad}
    (point : ∀ q ∈ l, a*w q ≤ z) : a*(l.map w).sum ≤ l.length*z := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun u h => point _ (List.mem_cons_of_mem _ h))) (point _ (.head _))

/-- The expected cost on the entire tail of primitive heights at least
U^(3t) is at most C N / U when charges have common denominator Z. -/
theorem tail {t : Nat} (pt : 3 ≤ t) :
    ∃ C : Nat, ∀ N Z : Nat, ∀ w : Quad → Nat, Charge t N Z w → ∀ U, 0 < U →
      ∃ l : List Quad, (∀ q ∈ l, Good N q ∧ U^(3*t) ≤ ht q) ∧
        (∀ q, Good N q → U^(3*t) ≤ ht q → q ∈ l) ∧ U*(l.map w).sum ≤ C*N*Z := by
  classical
  obtain ⟨K,hK⟩ := scales pt
  refine ⟨2*K,fun N Z w cap U hu => ?_⟩
  suffices ∀ j V : Nat, 0 < V → N < 2^j*V →
      ∃ l : List Quad, (∀ q ∈ l, Good N q ∧ V^(3*t) ≤ ht q) ∧
        (∀ q, Good N q → V^(3*t) ≤ ht q → q ∈ l) ∧ V*(l.map w).sum ≤ 2*K*N*Z by
    exact this N U hu (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ hu))
  intro j
  induction j with
  | zero =>
    intro V hv hN
    rw [Nat.pow_zero,Nat.one_mul] at hN
    refine ⟨[],by simp,fun q g low => ?_,by simp⟩
    have := (height_bounds g).2.1
    have := Nat.le_self_pow (show 3*t ≠ 0 by omega) V
    omega
  | succ j ih =>
    intro V hv hN
    rw [Nat.pow_succ,Nat.mul_assoc] at hN
    obtain ⟨l,valid,cover,upper⟩ := ih (2*V) (by omega) hN
    obtain ⟨pool,size,mem⟩ := hK V N hv
    let r := pool.filter fun q => decide (Good N q ∧ V^(3*t) ≤ ht q)
    have vr (q) (h : q ∈ r) : Good N q ∧ V^(3*t) ≤ ht q :=
      of_decide_eq_true (List.mem_filter.mp h).2
    have cost := sum_bound (l := r) (w := w)
      (fun q h => cap q (vr q h).1 V hv (vr q h).2)
    have len : r.length ≤ K*N*V^(t+1) := Nat.le_trans (List.length_filter_le _ _) size
    have low : V*(r.map w).sum ≤ K*N*Z := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := t+1) hv)
      rw [Nat.pow_succ V (t+1)] at cost
      have := Nat.le_trans cost (Nat.mul_le_mul_right Z len)
      grind
    refine ⟨r++l,?_,?_,?_⟩
    · intro q h
      rcases List.mem_append.mp h with h | h
      · exact vr q h
      exact ⟨(valid q h).1,Nat.le_trans (Nat.pow_le_pow_left (by omega : V ≤ 2*V) _)
        (valid q h).2⟩
    · intro q g b
      rcases Nat.le_total (ht q) ((2*V)^(3*t)) with le | le
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem q ⟨g,b,le⟩,decide_eq_true ⟨g,b⟩⟩)
      exact List.mem_append_right _ (cover q g le)
    · rw [List.map_append,List.sum_append,Nat.mul_add]
      grind

/-- In particular, probability at most D / sqrt(h) suffices. -/
theorem half {N Z D : Nat} {w : Quad → Nat}
    (cap : ∀ q, Good N q → ht q * (w q)^2 ≤ (D*Z)^2) : Charge 4 N (D*Z) w := by
  intro q g U _ b
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow,← Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ b) (cap q g)

end Erdos1206.CapSum
