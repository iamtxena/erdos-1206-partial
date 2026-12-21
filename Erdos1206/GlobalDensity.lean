import Erdos1206.Bounds

namespace Erdos1206
open Collisions

/-! ## Round 51. Global density and sampling by divisors -/

namespace GlobalDensity
open DivisorSampling

def InRange (N : Nat) (A : List Nat) :=
  A.Nodup ∧ ∀ x ∈ A, 1 ≤ x ∧ x ≤ N

/-- Upper bound a/b, uniformly from M onwards. -/
def Cap (a b M : Nat) :=
  ∀ N, M ≤ N → ∀ A, InRange N A → IsCubeSidon A → b*A.length ≤ a*N

def Vanishes := ∀ k : Nat, 0 < k → ∃ M, Cap 1 k M

/-- Every dense subset, for every fixed density and linear budget, has
more ordered collisions than the budget. Count permits any covering list. -/
def Superlinear :=
  ∀ k R : Nat, 0 < k → ∃ M, ∀ N, M ≤ N → ∀ A, InRange N A → N ≤ k*A.length →
    ¬ Count (fun q => Good N q ∧ QuadInside A q) (R*N)

theorem slice_with_map {N d : Nat} {A : List Nat} (hd : 0 < d)
    (ha : InRange N A) (hs : IsCubeSidon A) :
    ∃ B, InRange (N/d) B ∧ IsCubeSidon B ∧ B.length = (multiples A d).length ∧
      ∀ x ∈ B, d*x ∈ A := by
  let L := multiples A d
  have inv (x : Nat) (hx : x ∈ L) : d*(x/d) = x :=
    Nat.mul_div_cancel' (of_decide_eq_true (List.mem_filter.mp hx).2)
  have hl : L.Nodup := ha.1.sublist List.filter_sublist
  have back (x : Nat) (hx : x ∈ L.map (· / d)) : d*x ∈ A := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    rw [inv z hz]
    exact (List.mem_filter.mp hz).1
  refine ⟨L.map (· / d),⟨?_,?_⟩,?_,List.length_map _,back⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at he
    exact List.pairwise_iff_getElem.mp hl i j hi hj hij (by
      have hh := congrArg (d * ·) he
      rwa [inv _ (List.getElem_mem hi),inv _ (List.getElem_mem hj)] at hh)
  · intro x hx
    have := ha.2 _ (back x hx)
    exact ⟨Nat.pos_of_mul_pos_left this.1,(Nat.le_div_iff_mul_le hd).mpr
      (by rw [Nat.mul_comm]; exact this.2)⟩
  · intro x hx y hy z hz t ht hxy hzt e
    have sc := congrArg (d^3 * ·) e
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_pow,← Nat.mul_pow,← Nat.mul_pow,← Nat.mul_pow] at sc
    obtain ⟨l,r⟩ := hs _ (back x hx) _ (back y hy) _ (back z hz) _ (back t ht)
      (Nat.mul_le_mul_left d hxy) (Nat.mul_le_mul_left d hzt) sc
    exact ⟨Nat.eq_of_mul_eq_mul_left hd l,Nat.eq_of_mul_eq_mul_left hd r⟩

theorem slice {N d : Nat} {A : List Nat} (hd : 0 < d)
    (ha : InRange N A) (hs : IsCubeSidon A) :
    ∃ B, InRange (N/d) B ∧ IsCubeSidon B ∧ B.length = (multiples A d).length := by
  obtain ⟨B,hb,hc,he,_⟩ := slice_with_map hd ha hs
  exact ⟨B,hb,hc,he⟩

/-- Transfer a tail cap on Sidon density to an arbitrary test of a list.
D and the certificates can vary with N. No membership rule on A is required. -/
theorem sampling {N a b M H r K : Nat} {A D : List Nat} {T : Nat → Bool}
    (cap : Cap a b M) (ha : InRange N A) (hs : IsCubeSidon A)
    (hd : ∀ d ∈ D, 0 < d)
    (ht : Test D (List.range' 1 N) T r K)
    (hh : ∀ x ∈ List.range' 1 N, hits D x ≤ H) (k : Nat) :
    b * (H^k * (A.filter T).length) ≤ a * (H^k * ((List.range' 1 N).filter T).length) +
      a * (N*(r*K^k)) + b * short N M (draws D k) +
      b * (loss D A H k + A.length*(r*K^k)) := by
  have sub : A ⊆ List.range' 1 N := by
    intro x hx
    have := ha.2 x hx
    exact List.mem_range'_1.mpr (by omega)
  have bd (d : Nat) (h : d ∈ draws D k) :
      b * (multiples A d).length ≤ a * (multiples (List.range' 1 N) d).length +
        b * (if N/d < M then N/d else 0) := by
    have pos := draws_pos hd k d h
    obtain ⟨B,hb,hc,he⟩ := slice pos ha hs
    rw [← he]
    split
    · have hsub : B ⊆ List.range' 1 (N/d) := by
        intro x hx
        have := hb.2 x hx
        exact List.mem_range'_1.mpr (by omega)
      have := hb.1.length_le_of_subset hsub
      rw [List.length_range'] at this
      exact Nat.le_add_left_of_le (Nat.mul_le_mul_left _ this)
    · exact Nat.le_add_right_of_le (Nat.le_trans (cap _ (by omega) _ hb hc)
        (Nat.mul_le_mul_left _ (multiples_lower N d pos)))
  simpa only [List.length_range'] using transfer k sub ht hh bd

/-- Uniform thinning at rate 1/m inside the original arbitrary vertex list. -/
theorem thin {N R m : Nat} {A : List Nat} (ha : InRange N A) (hm : 0 < m)
    (hc : Count (fun q => Good N q ∧ QuadInside A q) (R*N)) :
    ∃ B, InRange N B ∧ B ⊆ A ∧ IsCubeSidon B ∧ m^3*A.length ≤ m^4*B.length + R*N := by
  classical
  obtain ⟨L,le,cover⟩ := hc
  let E := L.filter fun q => decide (Good N q)
  have valid (q : Quad) (hq : q ∈ E) := of_decide_eq_true (List.mem_filter.mp hq).2
  have complete (q : Quad) (hg : Good N q) (hi : QuadInside A q) : q ∈ E :=
    List.mem_filter.mpr ⟨cover _ ⟨hg,hi⟩,decide_eq_true hg⟩
  let w (_ : Nat) := 1
  obtain ⟨B,hb,sub,hs,bd⟩ := cubeSidon_weighted_selection ha.1 ha.2 E valid complete
    hm w (fun _ _ => hm)
  have hs₁ (U : List Nat) : (U.map w).sum = U.length := by
    induction U <;> simp [w] at * <;> omega
  have hs₂ (U : List Quad) : Moment.test U w = U.length := by
    induction U <;> simp [Moment.test,w] at * <;> omega
  rw [hs₁,hs₂] at bd
  have : E.length ≤ R*N := Nat.le_trans (List.length_filter_le _ L) le
  exact ⟨B,⟨hb,fun x hx => ha.2 x (sub hx)⟩,sub,hs,
    Nat.le_trans bd (Nat.add_le_add_left this _)⟩

/-- The sublinear extremal problem is equivalent to superlinear collision
counts at every fixed positive density, with no regularity assumptions. -/
theorem vanishes_iff_superlinear : Vanishes ↔ Superlinear := by
  constructor
  · intro hv k R hk
    let m := 2*k*R+1
    have hm : 0 < m := Nat.succ_pos _
    obtain ⟨M,cap⟩ := hv (2*k*m) (Nat.mul_pos (by omega) hm)
    refine ⟨M+1,fun N hn A ha hd hc => ?_⟩
    obtain ⟨B,hb,_,hs,le⟩ := thin ha hm hc
    have small := cap N (by omega) B hb hs
    rw [Nat.one_mul] at small
    have l := Nat.mul_le_mul_left (m^3) hd
    have u := Nat.mul_le_mul_left (2*k) le
    have t := Nat.mul_le_mul_left (m^3) small
    have high : 2*k*R*N < m^3*N := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)) (by omega)
    grind
  · intro h k hk
    obtain ⟨M,hM⟩ := h k 0 hk
    refine ⟨M,fun N hn A ha hs => ?_⟩
    rw [Nat.one_mul]
    apply Nat.le_of_not_gt
    intro gt
    apply hM _ hn A ha (Nat.le_of_lt gt)
    apply Count.empty
    rintro q ⟨⟨_,hac,hcd,hdb,_,e⟩,aa,ab,ac,ad⟩
    exact hs.no_crossing aa ab ac ad (by omega) hac (by omega) e

/-- The literal negation of the original existential follows from this
stronger little-o goal. The converse is not assumed. -/
theorem negation (h : Vanishes) :
    ¬ ∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧
        A.length * k ≥ N := by
  rintro ⟨k,hk,hk'⟩
  obtain ⟨M,cap⟩ := h (2*k) (by omega)
  obtain ⟨A,hd,hb,hs,hsize⟩ := hk' (M+1) (by omega)
  have := cap (M+1) (by omega) A ⟨hd,hb⟩ hs
  rw [Nat.mul_assoc,Nat.mul_comm k,Nat.one_mul] at this
  omega

/-- Sampling accuracy 1/b for the test T on this particular list A.
This condition does not use a density cap or a Sidon hypothesis. -/
def Accurate (N M b : Nat) (A : List Nat) (T : Nat → Bool) :=
  ∃ (D : List Nat) (H k r K : Nat), 0 < H ∧ (∀ d ∈ D, 0 < d) ∧
    Test D (List.range' 1 N) T r K ∧ (∀ x ∈ List.range' 1 N, hits D x ≤ H) ∧
    b * (2*(N*(r*K^k)) + short N M (draws D k) + loss D A H k) ≤ H^k * N

theorem Cap.test {a b M N : Nat} {A : List Nat} {T : Nat → Bool}
    (cap : Cap a b M) (h : a ≤ b) (ha : InRange N A) (hs : IsCubeSidon A)
    (ht : Accurate N M b A T) :
    b * (A.filter T).length ≤ a * ((List.range' 1 N).filter T).length + N := by
  obtain ⟨D,H,k,r,K,hH,hd,ht,hh,err⟩ := ht
  have sub : A ⊆ List.range' 1 N := by
    intro x hx
    have := ha.2 x hx
    exact List.mem_range'_1.mpr (by omega)
  have size := ha.1.length_le_of_subset sub
  rw [List.length_range'] at size
  have bd := sampling cap ha hs hd ht hh k
  have extra := Nat.mul_le_mul_right (N*(r*K^k)) h
  have extra' := Nat.mul_le_mul_left b (Nat.mul_le_mul_right (r*K^k) size)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) hH)
  grind

/-- It suffices that every candidate misses half its expected share on
some detectable part of relative size ≥ 1/J. The test can be adaptive.
Write T for the complement of that part. -/
def Deficit :=
  ∀ k : Nat, 0 < k → ∃ J : Nat, 0 < J ∧ ∀ M : Nat, ∃ U : Nat, ∀ N, U ≤ N →
    ∀ A, InRange N A → IsCubeSidon A → N ≤ k*A.length →
      ∃ T : Nat → Bool, Accurate N M (4*J*k) A T ∧
        N ≤ J*(N - ((List.range' 1 N).filter T).length) ∧
        2*k*(A.length - (A.filter T).length) ≤ N - ((List.range' 1 N).filter T).length

private theorem improve {k J a b n v x t : Nat} (hb : b = 4*J*k)
    (hl : 4*J ≤ a) (hv : v ≤ n) (ht : t ≤ x)
    (test : b*t ≤ (a+1)*v+n)
    (size : n ≤ J*(n-v)) (few : 2*k*(x-t) ≤ n-v) : b*x ≤ a*n := by
  have one := Nat.mul_le_mul_left (2*J) few
  have two := Nat.mul_le_mul_right (n-v) hl
  have m1 := Nat.add_sub_of_le ht
  have m2 := Nat.add_sub_of_le hv
  have s1 := congrArg (b * ·) m1
  have s2 := congrArg (a * ·) m2
  rw [Nat.mul_add] at s1 s2
  rw [← Nat.mul_assoc,show 2*J*(2*k) = b from by grind, Nat.mul_assoc 2 J] at one
  rw [Nat.mul_assoc 4 J] at two
  rw [Nat.succ_mul] at test
  omega

theorem vanishes_of_deficit (h : Deficit) : Vanishes := by
  intro k hk
  obtain ⟨J,hj,step⟩ := h k hk
  let b := 4*J*k
  have pos : 0 < 4*J := by omega
  have lo : 4*J ≤ b := Nat.le_mul_of_pos_right _ hk
  have descend (u : Nat) : ∀ a, 4*J ≤ a → a ≤ b → b ≤ a+u → ∃ M, Cap a b M := by
    induction u with
    | zero =>
      intro a _ ha hb
      have e : a = b := by omega
      refine ⟨0,fun N _ A hA _ => ?_⟩
      have sub : A ⊆ List.range' 1 N := by
        intro x hx
        have := hA.2 x hx
        exact List.mem_range'_1.mpr (by omega)
      have := hA.1.length_le_of_subset sub
      rw [List.length_range'] at this
      rw [e]
      exact Nat.mul_le_mul_left _ this
    | succ u ih =>
      intro a h1 h2 h3
      by_cases ha : a = b
      · exact ih a h1 h2 (by omega)
      obtain ⟨M,cap⟩ := ih (a+1) (by omega) (by omega) (by omega)
      obtain ⟨U,hu⟩ := step M
      refine ⟨U,fun N hn A hA hs => ?_⟩
      by_cases hden : N ≤ k*A.length
      · obtain ⟨T,ht,size,few⟩ := hu N hn A hA hs hden
        have tv := cap.test (by omega) hA hs ht
        have hv := List.length_filter_le T (List.range' 1 N)
        rw [List.length_range'] at hv
        exact improve (k := k) rfl h1 hv (List.length_filter_le T A) tv size few
      · have := Nat.mul_le_mul_left (4*J) (Nat.le_of_not_ge hden)
        rw [← Nat.mul_assoc] at this
        exact Nat.le_trans this (Nat.mul_le_mul_right _ h1)
  obtain ⟨M,cap⟩ := descend b (4*J) (Nat.le_refl _) lo (by omega)
  refine ⟨M,fun N hn A hA hs => ?_⟩
  have bd := cap N hn A hA hs
  unfold b at bd
  rw [Nat.mul_assoc] at bd
  rw [Nat.one_mul]
  exact Nat.le_of_mul_le_mul_left bd pos


/-- The selected set consists of numbers all of whose prime factors satisfy
p^r ≤ N. Compare integer powers directly to avoid roots and rounding. -/
def Smooth (N r n : Nat) := ∀ p, Sieve.Prime p → p ∣ n → p^r ≤ N

open Classical in
noncomputable def outside (N r n : Nat) : Bool := decide (¬ Smooth N r n)

theorem outside_iff {N r n : Nat} :
    outside N r n = true ↔ ∃ p, Sieve.Prime p ∧ p ∣ n ∧ N < p^r := by
  classical
  simp [outside,Smooth]

private theorem misses_count (D : List Nat) {q n : Nat} (h : q ∣ n) :
    misses D n q + D.count q ≤ hits D n := by
  induction D with
  | nil => simp [misses,hits]
  | cons d D ih =>
    unfold misses hits at *
    rw [List.count_cons]
    by_cases hd : d = q
    · subst d
      simp [h] at ih ⊢
      omega
    · by_cases he : d ∣ n <;> by_cases hf : q ∣ d <;> simp [hd,he,hf] at ih ⊢ <;> omega

/-- A single large prime witnesses failure of smoothness. The bound uses
only its multiplicity in the ticket list. -/
theorem outside_test {D : List Nat} {N r K H : Nat}
    (hh : ∀ x ∈ List.range' 1 N, hits D x ≤ H)
    (hp : ∀ p, Sieve.Prime p → p ≤ N → N < p^r → H ≤ D.count p + K) :
    Test D (List.range' 1 N) (outside N r) 1 K := by
  intro n hn
  by_cases h : outside N r n
  · obtain ⟨p,hp',hd,hl⟩ := outside_iff.mp h
    refine ⟨[p],Nat.le_refl _,?_,?_⟩
    · intro d _ hd'
      exact (outside_iff.mpr ⟨p,hp',hd' _ (.head _),hl⟩).trans h.symm
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      have hb := List.mem_range'_1.mp hn
      have := hp _ hp' (Nat.le_trans (Nat.le_of_dvd hb.1 hd) (by omega)) hl
      have := Nat.le_trans (misses_count D hd) (hh n hn)
      omega
  · refine ⟨[],by simp,?_,by simp⟩
    intro d hd _
    apply Bool.eq_iff_iff.mpr
    rw [outside_iff,outside_iff]
    exact ⟨fun ⟨p,hp',hp'',hl⟩ => ⟨p,hp',Nat.dvd_trans hp'' hd,hl⟩,
      fun he => False.elim (h (outside_iff.mpr he))⟩

/-- Arithmetic input only. It is independent of the cube equation. -/
def SmoothSamples :=
  ∀ r : Nat, 2 ≤ r → ∃ J : Nat, 0 < J ∧ ∀ b M : Nat, ∃ U : Nat, ∀ N, U ≤ N →
    N ≤ J*(N - ((List.range' 1 N).filter (outside N r)).length) ∧
    ∀ A, InRange N A → Accurate N M b A (outside N r)

/-- For each relative density choose one fixed smoothness cutoff.
Only a single nontrivial row is requested in the induced hypergraph. -/
def SmoothCollision :=
  ∀ k : Nat, 0 < k → ∃ r : Nat, 2 ≤ r ∧ ∃ U : Nat, ∀ N, U ≤ N →
    ∀ B, InRange N B → (∀ n ∈ B, Smooth N r n) →
      N - ((List.range' 1 N).filter (outside N r)).length ≤ k*B.length →
      ∃ q, Good N q ∧ QuadInside B q

private theorem complementary (T : Nat → Bool) (A : List Nat) :
    (A.filter (fun n => !(T n))).length + (A.filter T).length = A.length := by
  induction A with
  | nil => rfl
  | cons x A ih => cases h : T x <;> simp [h] <;> omega

/-- A dense-subset theorem on just the smooth population transfers to
global superlinear counts, given the separate arithmetic input. -/
theorem superlinear_of_smooth (ar : SmoothSamples) (force : SmoothCollision) : Superlinear := by
  apply vanishes_iff_superlinear.mp
  apply vanishes_of_deficit
  intro k hk
  obtain ⟨r,hr,W,hw⟩ := force (2*k) (by omega)
  obtain ⟨J,hj,hJ⟩ := ar r hr
  refine ⟨J,hj,fun M => ?_⟩
  obtain ⟨U,hu⟩ := hJ (4*J*k) M
  refine ⟨U+W,fun N hn A hA hs _ => ?_⟩
  obtain ⟨size,ok⟩ := hu N (by omega)
  refine ⟨outside N r,ok A hA,size,?_⟩
  let B := A.filter fun n => !(outside N r n)
  have he : B.length = A.length - (A.filter (outside N r)).length := by
    have := complementary (outside N r) A
    unfold B
    omega
  rw [← he]
  apply Nat.le_of_not_gt
  intro den
  have sub : B ⊆ A := fun _ h => (List.mem_filter.mp h).1
  have hb : InRange N B := ⟨hA.1.sublist List.filter_sublist,fun x hx => hA.2 x (sub hx)⟩
  have sm (n : Nat) (hn : n ∈ B) : Smooth N r n := by
    intro p hp hd
    apply Nat.le_of_not_gt
    intro hlt
    have := (List.mem_filter.mp hn).2
    have yes : outside N r n = true := outside_iff.mpr ⟨p,hp,hd,hlt⟩
    simp [yes] at this
  obtain ⟨q,⟨_,lt,le,gt,_,eq⟩,aa,ab,ac,ad⟩ := hw N (by omega) B hb sm (Nat.le_of_lt den)
  exact (hs.subset sub).no_crossing aa ab ac ad (by omega) lt (by omega) eq

/-- Round 52 (Claude). The smooth collision property at one fixed cutoff. -/
def SmoothCollisionAt (r k : Nat) :=
  ∃ U : Nat, ∀ N, U ≤ N →
    ∀ B, InRange N B → (∀ n ∈ B, Smooth N r n) →
      N - ((List.range' 1 N).filter (outside N r)).length ≤ k*B.length →
      ∃ q, Good N q ∧ QuadInside B q

/-- Converse direction: superlinear counts force a row inside every
relatively dense subset of the smooth population, for EVERY fixed cutoff r.
Only the positive-density half of SmoothSamples is used. -/
theorem smoothAt_of_superlinear (ar : SmoothSamples) (h : Superlinear)
    {r : Nat} (hr : 2 ≤ r) {k : Nat} (hk : 0 < k) : SmoothCollisionAt r k := by
  obtain ⟨J,hj,hJ⟩ := ar r hr
  obtain ⟨U,hu⟩ := hJ 0 0
  obtain ⟨M,hM⟩ := h (J*k) 0 (Nat.mul_pos hj hk)
  refine ⟨U+M,fun N hn B hb _ hk' => ?_⟩
  have size := (hu N (by omega)).1
  apply Classical.byContradiction
  intro hno
  apply hM N (by omega) B hb
  · calc N ≤ J*(N - ((List.range' 1 N).filter (outside N r)).length) := size
      _ ≤ J*(k*B.length) := Nat.mul_le_mul_left _ hk'
      _ = J*k*B.length := (Nat.mul_assoc _ _ _).symm
  · exact Count.empty fun q hq => hno ⟨q,hq⟩

/-- Given the arithmetic input, the smooth reduction is an exact
reformulation: SmoothCollision is equivalent to Superlinear (hence to
Vanishes), and the freedom to pick r gains nothing. Fixing ANY cutoff
r₀ ≥ 2 for all densities is already equivalent. -/
theorem smooth_iff_fixed (ar : SmoothSamples) {r₀ : Nat} (h₀ : 2 ≤ r₀) :
    (SmoothCollision ↔ Superlinear) ∧
    (SmoothCollision ↔ ∀ k, 0 < k → SmoothCollisionAt r₀ k) := by
  have fwd : SmoothCollision → Superlinear := superlinear_of_smooth ar
  have back : Superlinear → ∀ k, 0 < k → SmoothCollisionAt r₀ k :=
    fun h k hk => smoothAt_of_superlinear ar h h₀ hk
  have up : (∀ k, 0 < k → SmoothCollisionAt r₀ k) → SmoothCollision :=
    fun h k hk => ⟨r₀,h₀,h k hk⟩
  exact ⟨⟨fwd,fun h => up (back h)⟩,⟨fun h => back (fwd h),up⟩⟩

theorem vanishes_iff_smooth (ar : SmoothSamples) : Vanishes ↔ SmoothCollision :=
  vanishes_iff_superlinear.trans (smooth_iff_fixed ar (Nat.le_refl 2)).1.symm

/-! ## Round 53. Unconditional arithmetic transfer -/

/-- Both arithmetic inputs hold, for every fixed cutoff. -/
theorem smooth_samples : SmoothSamples := by
  intro r hr
  refine ⟨(2*(32*r))^(32*r),Nat.pow_pos (by omega),fun b M => ?_⟩
  obtain ⟨U,hu⟩ := LogTickets.accurate r b M (by omega)
  refine ⟨U+2^(16*r),fun N hn => ⟨?_,?_⟩⟩
  · have hs := LogTickets.size (r := r) (N := N) (by omega) (by omega)
    have he : Density.points (Smooth N r) N =
        (List.range' 1 N).filter (fun n => !(outside N r n)) := by
      classical
      unfold Density.points
      congr 1
      funext n
      simp [outside]
    have hh := complementary (outside N r) (List.range' 1 N)
    rw [List.length_range'] at hh
    have hh' : N - ((List.range' 1 N).filter (outside N r)).length =
        (Density.points (Smooth N r) N).length := by rw [he]; omega
    rw [hh']
    exact hs
  · obtain ⟨D,H,k,K,hH,hd,hh,hp,ht⟩ := hu N (Nat.le_trans (Nat.le_add_right _ _) hn)
    exact fun A ha => ⟨D,H,k,1,K,hH,hd,outside_test hh hp,hh,ht A ha.1 ha.2⟩

/-- The arithmetic hypothesis has been discharged. The remaining
assertion about dense subsets of smooth numbers is open. -/
theorem vanishes_iff_smooth_collision : Vanishes ↔ SmoothCollision :=
  vanishes_iff_smooth smooth_samples

theorem vanishes_iff_at {r : Nat} (hr : 2 ≤ r) :
    Vanishes ↔ ∀ k, 0 < k → SmoothCollisionAt r k :=
  vanishes_iff_smooth_collision.trans (smooth_iff_fixed smooth_samples hr).2

/-! ## Round 53. Bounded primitive heights -/

/-- Height of the primitive representative of a collision. -/
def height (q : Quad) := q.b / Rotation.gcd q

/-- At each density one finite list of primitive rows suffices, via
their dilations, on all sufficiently large prefixes. -/
def FiniteForcing :=
  ∀ k : Nat, 0 < k → ∃ H U : Nat, ∀ N, U ≤ N → ∀ A, InRange N A → N ≤ k*A.length →
    ∃ q, Good N q ∧ QuadInside A q ∧ height q ≤ H

/-- Only dilations of the finite family of primitive rows of heights in
(L,H] are counted. The upper endpoint can depend on k, L and R, never N. -/
def BandForcing :=
  ∀ k L R : Nat, 0 < k → ∃ H U : Nat, ∀ N, U ≤ N → ∀ A, InRange N A → N ≤ k*A.length →
    ¬ Count (fun q => Good N q ∧ QuadInside A q ∧ L < height q ∧ height q ≤ H) (R*N)

private theorem lifted {N H X d : Nat} {A B : List Nat} (hd : 0 < d)
    (hi : X ≤ H) (le : d*X ≤ N) (b : ∀ x ∈ B, 1 ≤ x ∧ x ≤ X ∧ d*x ∈ A)
    (no : ¬∃ q, Good N q ∧ QuadInside A q ∧ height q ≤ H) : IsCubeSidon B := by
  apply cubeSidon_of_avoids_collisions (N := X) (fun x hx => ⟨(b x hx).1,(b x hx).2.1⟩)
  rintro q ⟨hp,hac,hcd,hdb,hb,eq⟩ ⟨a,b',c,e⟩
  have hg : 0 < Rotation.gcd q := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hp)
  refine no ⟨dilate d q,⟨Nat.mul_pos hd hp,Nat.mul_lt_mul_of_pos_left hac hd,
    Nat.mul_le_mul_left d hcd,Nat.mul_lt_mul_of_pos_left hdb hd,
    Nat.le_trans (Nat.mul_le_mul_left d hb) le,?_⟩,
    ⟨(b _ a).2.2,(b _ b').2.2,(b _ c).2.2,(b _ e).2.2⟩,?_⟩
  · simp only [dilate,Nat.mul_pow,← Nat.mul_add,eq]
  · have hdiv : d ≤ d * Rotation.gcd q := Nat.le_mul_of_pos_right _ hg
    have hh := Nat.div_le_div_left (a := d*q.b) hdiv hd
    rw [Nat.mul_div_cancel_left _ hd] at hh
    simp only [height,dilate,Rotation.gcd,Nat.gcd_mul_left]
    exact Nat.le_trans hh (Nat.le_trans hb hi)

open LogTickets in
theorem Cap.on_smooth {a b M : Nat} (cap : Cap a b M) (h : a ≤ b) {r : Nat} (hr : 0 < r) :
    ∃ U, ∀ X, U ≤ X → ∀ Y : Nat, X ≤ Y^r → ∀ B, InRange X B → IsCubeSidon B →
      (∀ x ∈ B, SmallFactors Y x) →
      b*B.length ≤ a*(Density.points (SmallFactors Y) X).length + X := by
  classical
  obtain ⟨U,hu⟩ := LogTickets.accurate r b M hr
  refine ⟨U,fun X hx Y hy B hb hs sm => ?_⟩
  let T (x : Nat) := decide (SmallFactors Y x)
  obtain ⟨D,H,k,K,hd,pd,hh,hp,ht⟩ := hu X hx
  have test : Test D (List.range' 1 X) T 1 K := by
    intro x hxx
    by_cases ok : SmallFactors Y x
    · refine ⟨[],by simp,?_,by simp⟩
      intro d hd' _
      have hh' : SmallFactors Y d := fun p hp' dv => ok p hp' (Nat.dvd_trans dv hd')
      simp [T,ok,hh']
    unfold SmallFactors at ok
    obtain ⟨p,hp'⟩ := Classical.not_forall.mp ok
    obtain ⟨pr,hp'⟩ := Classical.not_imp.mp hp'
    obtain ⟨dv,large⟩ := Classical.not_imp.mp hp'
    refine ⟨[p],Nat.le_refl _,?_,?_⟩
    · intro d _ hd'
      have nx : ¬ SmallFactors Y x := fun h => large (h p pr dv)
      have nd : ¬ SmallFactors Y d := fun h => large (h p pr (hd' p (.head _)))
      simp [T,nx,nd]
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      have hv := List.mem_range'_1.mp hxx
      have lb := Nat.lt_of_le_of_lt hy (Nat.pow_lt_pow_left (Nat.lt_of_not_ge large) (Nat.ne_of_gt hr))
      have count := hp _ pr (Nat.le_trans (Nat.le_of_dvd hv.1 dv) (by omega)) lb
      have hit := Nat.le_trans (misses_count D dv) (hh x hxx)
      omega
  have r1 := cap.test h hb hs (T := T) ⟨D,H,k,1,K,hd,pd,test,hh,ht B hb.1 hb.2⟩
  rw [List.filter_eq_self.mpr (fun x hx => show T x from decide_eq_true (sm x hx))] at r1
  exact r1

/-- Every eventual cap transfers, with arbitrarily small additive loss,
to avoidance of finitely many primitive patterns and their dilations.
The parameter k controls the error, independently of the height H. -/
theorem Cap.finite {a b M k : Nat} (cap : Cap a b M) (h : a ≤ b) (hb : 0 < b) (hk : 0 < k) :
    ∃ H U : Nat, ∀ N, U ≤ N → ∀ A, InRange N A →
      (¬∃ q, Good N q ∧ QuadInside A q ∧ height q ≤ H) →
      8*k*b*A.length ≤ (8*k*a+5*b)*N := by
  let J := FiniteSlices.cost k
  have hJ : 0 < J := Nat.pow_pos (by change 0 < 2*(128*(8*k)); omega)
  have hc : Cap (J*(8*k*a)) (J*(8*k*b)) M := by
    intro N hn A ha hs
    rw [Nat.mul_assoc J, Nat.mul_assoc (8*k), Nat.mul_assoc J (8*k*a), Nat.mul_assoc (8*k) a]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cap N hn A ha hs))
  obtain ⟨V,hV⟩ := hc.on_smooth (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
    (show 0 < 8*(8*k) by omega)
  obtain ⟨H,U,_,hu⟩ := FiniteSlices.relative_slice hk a b V
  refine ⟨H,U,fun N hn A hA no => Nat.le_of_not_gt fun gt => ?_⟩
  obtain ⟨d,X,Y,hd,lo,hi,le,hu',size,B,nd,bnd,den⟩ := hu N hn A hA.1 hA.2 gt
  have sid := lifted hd hi le (B := B) (fun x hx =>
    ⟨(bnd x hx).1,(bnd x hx).2.1,(bnd x hx).2.2.1⟩) no
  have sm := hV X lo Y hu' B ⟨nd,fun x hx => ⟨(bnd x hx).1,(bnd x hx).2.1⟩⟩ sid
    (fun x hx => (bnd x hx).2.2.2)
  have large := Nat.mul_lt_mul_of_pos_left den hJ
  let v := (Density.points (LogTickets.SmallFactors Y) X).length
  have extra := Nat.le_trans size (Nat.mul_le_mul_left J (Nat.le_mul_of_pos_left v hb))
  rw [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc J (8*k*a),← Nat.mul_assoc J (8*k*b)] at large
  change X ≤ J*(b*(Density.points (LogTickets.SmallFactors Y) X).length) at extra
  omega

theorem finite_of_vanishes (hv : Vanishes) : FiniteForcing := by
  intro k hk
  let t := 8*k*FiniteSlices.cost k
  have ht : 0 < t := Nat.mul_pos (by omega) (Nat.pow_pos (by change 0 < 2*(128*(8*k)); omega))
  obtain ⟨M,cap⟩ := hv (2*t) (by omega)
  obtain ⟨H,U,hU⟩ := FiniteSlices.dense_slice hk (M+1)
  refine ⟨H,U,fun N hn A ha den => ?_⟩
  obtain ⟨d,X,hd,lo,hi,le,B,nd,b,bd⟩ := hU N hn A ha.1 ha.2 den
  have hB : InRange X B := ⟨nd,fun x hx => ⟨(b x hx).1,(b x hx).2.1⟩⟩
  apply Classical.byContradiction
  intro no
  have sid := lifted hd hi le b no
  have hc := cap X (by omega) B hB sid
  change X ≤ t*B.length at bd
  rw [Nat.mul_assoc,Nat.one_mul] at hc
  omega

/-- Thinning works with any extra restriction on the rows. -/
theorem thin_rows {N R m : Nat} {A : List Nat} (ha : InRange N A) (hm : 0 < m)
    (P : Quad → Prop) (hc : Count (fun q => Good N q ∧ QuadInside A q ∧ P q) (R*N)) :
    ∃ B, InRange N B ∧ B ⊆ A ∧ (∀ q, Good N q → QuadInside B q → ¬P q) ∧
      m^3*A.length ≤ m^4*B.length + R*N := by
  classical
  obtain ⟨L,le,cover⟩ := hc
  let E := L.filter fun q => decide (Good N q)
  let row (q : Quad) := [q.a,q.b,q.c,q.d]
  have ok (e) (he : e ∈ E.map row) : e.Nodup ∧ e.length = 4 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    have h : Good N q := of_decide_eq_true (List.mem_filter.mp hq).2
    exact ⟨h.nodup,rfl⟩
  obtain ⟨B,hb,sub,avoid,bd⟩ := Selection.four_uniform m 1 (by decide) hm A ha.1 _ ok
  refine ⟨B,⟨hb,fun x hx => ha.2 x (sub hx)⟩,sub,?_,?_⟩
  · rintro q hq ⟨a,b,c,d⟩ hp
    have he : q ∈ E := List.mem_filter.mpr
      ⟨cover _ ⟨hq,⟨sub a,sub b,sub c,sub d⟩,hp⟩,decide_eq_true hq⟩
    exact avoid _ (List.mem_map.mpr ⟨q,he,rfl⟩) (by simp [row,List.cons_subset,a,b,c,d])
  · have := Nat.le_trans (List.length_filter_le (fun q => decide (Good N q)) L) le
    simp only [Nat.mul_one,Nat.one_pow,Nat.one_mul,List.length_map] at bd
    unfold E at bd
    omega

private theorem finite_count (L N : Nat) :
    Count (fun q => Good N q ∧ height q ≤ L) (L^4*N) := by
  let V := List.range' 1 L
  let Q : List Quad := V.flatMap fun a => V.flatMap fun b =>
    V.flatMap fun c => V.map fun d => ⟨a,b,c,d⟩
  have const_length {α β : Type} (V : List α) (F : α → List β) (k : Nat)
      (h : ∀ a, (F a).length = k) : (V.flatMap F).length = V.length*k := by
    induction V with
    | nil => simp
    | cons a V ih =>
      rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  have size : Q.length = L^4 := by
    have vl : V.length = L := List.length_range'
    unfold Q
    rw [const_length _ _ (L*(L*L)) ?_,vl]
    · grind
    intro a
    rw [const_length _ _ (L*L) ?_,vl]
    intro b
    rw [const_length _ _ L ?_,vl]
    intro c
    rw [List.length_map,vl]
  refine ⟨Q.flatMap (fun p => (List.range' 1 N).map (fun i => dilate i p)),?_,?_⟩
  · rw [const_length _ _ N (by simp),size]; exact Nat.le_refl _
  rintro q ⟨hg,hh⟩
  let g := Rotation.gcd q
  let p := Dilation.divide g q
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hg.1)
  have eq : dilate g p = q := Dilation.restore (d := g) rfl
  have good : Good (N/g) p := ((Dilation.dilate_iff hp N p).mp
    (by change Good N (dilate g p) ∧ Rotation.gcd (dilate g p) = g; rw [eq]; exact ⟨hg,rfl⟩)).1
  obtain ⟨ha,hc,hd,hb,_,_⟩ := good
  change p.b ≤ L at hh
  have gb : g ≤ N := by
    have h := hg.2.2.2.2.1
    have e : g*p.b = q.b := congrArg Quad.b eq
    exact Nat.le_trans (Nat.le_mul_of_pos_right g (by omega : 0 < p.b)) (by omega)
  have mem : p ∈ Q := List.mem_flatMap.mpr ⟨p.a,List.mem_range'_1.mpr (by omega),
    List.mem_flatMap.mpr ⟨p.b,List.mem_range'_1.mpr (by omega),
    List.mem_flatMap.mpr ⟨p.c,List.mem_range'_1.mpr (by omega),
    List.mem_map.mpr ⟨p.d,List.mem_range'_1.mpr (by omega),rfl⟩⟩⟩⟩
  exact List.mem_flatMap.mpr ⟨p,mem,List.mem_map.mpr ⟨g,List.mem_range'_1.mpr (by omega),eq⟩⟩

theorem band_of_finite (force : FiniteForcing) : BandForcing := by
  intro k L R hk
  let S := R+L^4
  let m := 2*k*S+1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨H,U,hU⟩ := force (2*k*m) (Nat.mul_pos (by omega) hm)
  refine ⟨H,U+1,fun N hn A ha den hc => ?_⟩
  have count : Count (fun q => Good N q ∧ QuadInside A q ∧ height q ≤ H) (S*N) := by
    unfold S
    rw [Nat.add_mul]
    apply (hc.union (finite_count L N)).mono
    rintro q ⟨hg,hi,hb⟩
    rcases Nat.lt_or_ge L (height q) with h|h
    · exact Or.inl ⟨hg,hi,h,hb⟩
    · exact Or.inr ⟨hg,h⟩
  obtain ⟨B,hb,_,avoid,le⟩ := thin_rows ha hm (fun q => height q ≤ H) count
  have size : N ≤ 2*k*m*B.length := by
    have l := Nat.mul_le_mul_left (m^3) den
    have u := Nat.mul_le_mul_left k le
    have high : 2*k*S*N < m^3*N := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)) (by omega)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3) hm)
    grind
  obtain ⟨q,hg,hi,hh⟩ := hU N (by omega) B hb size
  exact avoid q hg hi hh

theorem vanishes_iff_finite : Vanishes ↔ FiniteForcing := by
  refine ⟨finite_of_vanishes,fun h => ?_⟩
  intro k hk
  obtain ⟨H,U,hU⟩ := h k hk
  refine ⟨U,fun N hn A ha hs => ?_⟩
  rw [Nat.one_mul]
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨q,⟨_,lt,le,gt',_,eq⟩,⟨a,b,c,d⟩,_⟩ := hU N hn A ha (Nat.le_of_lt gt)
  exact hs.no_crossing a b c d (by omega) lt (by omega) eq

theorem vanishes_iff_band : Vanishes ↔ BandForcing := by
  refine ⟨fun h => band_of_finite (finite_of_vanishes h),fun h => vanishes_iff_superlinear.mpr ?_⟩
  intro k R hk
  obtain ⟨H,U,hU⟩ := h k 0 R hk
  exact ⟨U,fun N hn A ha hd hc => hU N hn A ha hd (hc.mono fun _ h => ⟨h.1,h.2.1⟩)⟩

/-! A single matching chosen after the family of tests but before a choice
of any one test. B may be a bounded-radius ball in an auxiliary graph. -/
namespace Separated
open Simultaneous MinimalCover

def row (q : Quad) := [q.a,q.b,q.c,q.d]

theorem inside {q : Quad} {A : List Nat} : row q ⊆ A ↔ QuadInside A q := by
  simp [row,List.cons_subset,QuadInside]

def Allowed (N L H : Nat) (B : Balls) (e : List Nat) :=
  ∃ q, Good N q ∧ L < height q ∧ height q ≤ H ∧ Apart B (row q) ∧ row q = e

def Test :=
  ∀ k L R : Nat, 0 < k → 0 < R → ∃ H J U : Nat, 0 < J ∧ ∀ N, U ≤ N →
    ∀ B : Balls, (∀ x, (B x).length ≤ R) → (∀ x y, y ∈ B x → x ∈ B y) →
    (∀ x, x ∈ B x) → ∀ F : Rows, F.length ≤ 2^(N/J) →
    (∀ A ∈ F, InRange N A ∧ N ≤ k*A.length) →
    ∃ M : Rows, Matching M ∧ Spaced B M ∧ (∀ e ∈ M, Allowed N L H B e) ∧
      ∀ A ∈ F, N/J ≤ hits M A

private theorem density {k R N : Nat} {B : Balls} {A D : List Nat} (ha : InRange N A)
    (den : N ≤ k*A.length) (cost : 2*k*D.length ≤ N)
    (small : ∀ x, (B x).length ≤ R) (sym : ∀ x y, y ∈ B x → x ∈ B y)
    (self : ∀ x, x ∈ B x) :
    ∃ S : List Nat, InRange N S ∧ S ⊆ A ∧ (∀ x ∈ S, x ∉ D) ∧ Apart B S ∧
      N ≤ 2*k*R*S.length := by
  let f (x) := decide (x ∉ D)
  let V := A.filter f
  have sub : V ⊆ A := List.filter_sublist.subset
  have nd : V.Nodup := ha.1.filter _
  obtain ⟨S,ns,sv,ap,sz⟩ := Simultaneous.extract B R small sym self V nd
  refine ⟨S,⟨ns,fun x h => ha.2 x (sub (sv h))⟩,fun _ h => sub (sv h),
    fun _ h => of_decide_eq_true (List.mem_filter.mp (sv h)).2,ap,?_⟩
  have len : A.length ≤ V.length + D.length := by
    have le : (A.filter fun x => !f x).length ≤ D.length :=
      List.Nodup.length_le_of_subset (ha.1.filter _) (by
        intro x hx
        have := (List.mem_filter.mp hx).2
        simpa [f] using this)
    have : V.length + (A.filter fun x => !f x).length = A.length := filter_split f A
    omega
  have r := Nat.mul_le_mul_left (2*k) (Nat.le_trans len (Nat.add_le_add_right sz D.length))
  rw [Nat.mul_add,← Nat.mul_assoc (2*k),Nat.mul_assoc 2 k] at r
  omega

theorem of_band (force : BandForcing) : Test := by
  classical
  intro k L R hk hr
  obtain ⟨H,U,hit⟩ := force (2*k*R) L 1 (Nat.mul_pos (by omega) hr)
  let C := H^4+1
  let J := 2*k*(4*R)*(4*C)
  have hc : 0 < C := Nat.succ_pos _
  have hj : 0 < J := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨H,J,U+1,hj,?_⟩
  intro N hn B small sym self F few many
  obtain ⟨Q,cap,cov⟩ := finite_count H N
  let W := (Q.map row).filter (fun e => decide (Allowed N L H B e))
  have ok (e) (he : e ∈ W) : Allowed N L H B e := of_decide_eq_true (List.mem_filter.mp he).2
  have four (e) (he : e ∈ W) : e.length ≤ 4 := by
    obtain ⟨q,_,_,_,_,rfl⟩ := ok e he
    exact Nat.le_refl _
  have lim : W.length ≤ C*N := by
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    rw [List.length_map]
    exact Nat.le_trans cap (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have enough (D : List Nat) (hd : D.length ≤ 4*R*(4*C*(N/J))) (A) (ha : A ∈ F) :
      N ≤ hits (missed W D) A := by
    have cost : 2*k*D.length ≤ N := by
      apply Nat.le_trans (Nat.mul_le_mul_left (2*k) hd)
      rw [← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.mul_div_le N J
    obtain ⟨S,hs,sub,away,ap,den⟩ :=
      density (many A ha).1 (many A ha).2 cost small sym self
    apply Nat.le_of_not_gt
    intro low
    apply hit N (by omega) S hs den
    let T := (missed W D).filter (fun e => decide (e ⊆ A))
    have cover : Count (fun e => e ∈ T) (1*N) :=
      ⟨T,by rw [Nat.one_mul]; exact Nat.le_of_lt low,fun _ h => h⟩
    apply cover.pull row
    · rintro q ⟨g,i,l,h⟩
      have s := inside.mpr i
      have allowed : Allowed N L H B (row q) :=
        ⟨q,g,l,h,fun x hx y hy => ap x (s hx) y (s hy),rfl⟩
      have ew : row q ∈ W := List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨q,cov _ ⟨g,h⟩,rfl⟩,decide_eq_true allowed⟩
      exact List.mem_filter.mpr ⟨mem_missed.mpr ⟨ew,fun x hx => away x (s hx)⟩,
        decide_eq_true (fun _ hx => sub (s hx))⟩
    · rintro ⟨a,b,c,d⟩ _ ⟨a',b',c',d'⟩ _ e
      simp only [row,List.cons.injEq] at e
      grind
  obtain ⟨M,sub,sp,_,win⟩ := simultaneous (by omega : 0 < N) hc small four lim few enough
  exact ⟨M,sp.matching self,sp,fun e he => ok e (sub he),win⟩

theorem vanishes (h : Test) : Vanishes := by
  intro k hk
  obtain ⟨H,J,U,hj,hit⟩ := h k 0 1 hk (by decide)
  refine ⟨U+J,?_⟩
  intro N hn A ha sid
  rw [Nat.one_mul]
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨M,_,_,ok,win⟩ := hit N (by omega) (fun x => [x]) (by simp) (by simp)
    (by simp) [A] (by simp; exact Nat.pow_pos (by decide)) (by
      intro S h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨ha,Nat.le_of_lt gt⟩)
  have pos := Nat.lt_of_lt_of_le (Nat.div_pos (by omega : J ≤ N) hj) (win A (.head _))
  obtain ⟨e,he,eh⟩ := List.length_filter_pos_iff.mp pos
  obtain ⟨q,⟨_,ac,cd,db,_,eq⟩,_,_,_,rfl⟩ := ok e he
  obtain ⟨a,b,c,d⟩ := inside.mp (of_decide_eq_true eh)
  exact sid.no_crossing a b c d (by omega) ac (by omega) eq

end Separated

theorem vanishes_iff_separated : Vanishes ↔ Separated.Test :=
  ⟨fun h => Separated.of_band (vanishes_iff_band.mp h),Separated.vanishes⟩

/-! ## Exact cost of admitting one new prime -/
namespace PrimeLayers
open Density LogTickets Sieve

noncomputable def opt (V : List Nat) := (Classical.choose (cubeSidon_maximum V)).length

private theorem attain (V : List Nat) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ IsCubeSidon A ∧ A.length = opt V := by
  obtain ⟨hd,hs,hc,_⟩ := Classical.choose_spec (cubeSidon_maximum V)
  exact ⟨_,hd,hs,hc,rfl⟩

private theorem bound {V A : List Nat} (ha : A.Nodup) (hs : A ⊆ V) (hc : IsCubeSidon A) :
    A.length ≤ opt V := (Classical.choose_spec (cubeSidon_maximum V)).2.2.2 A ha hs hc

theorem mono {V W : List Nat} (h : V ⊆ W) : opt V ≤ opt W := by
  obtain ⟨A,hd,hs,hc,he⟩ := attain V
  rw [← he]
  exact bound hd (fun _ hx => h (hs hx)) hc

/-- Split by divisibility. Division by d is injective on the divisible
part and preserves the Sidon property. -/
theorem split {P Q R : Nat → Prop} {d : Nat} (hd : 0 < d) (X : Nat)
    (left : ∀ x, P x → ¬ d ∣ x → Q x) (right : ∀ x, P (d*x) → R x) :
    opt (points P X) ≤ opt (points Q X) + opt (points R (X/d)) := by
  obtain ⟨A,ha,hs,hc,he⟩ := attain (points P X)
  let V := DivisorSampling.multiples A d
  let W := A.filter (fun x => !(decide (d ∣ x)))
  have sw : W ⊆ A := fun _ h => (List.mem_filter.mp h).1
  have lw : W.length ≤ opt (points Q X) := by
    refine bound (ha.sublist List.filter_sublist) ?_ (hc.subset sw)
    intro x h
    obtain ⟨hl,hu,hp⟩ := Density.mem.mp (hs (sw h))
    have hn := (List.mem_filter.mp h).2
    exact Density.mem.mpr ⟨hl,hu,left x hp (by simpa using hn)⟩
  have hin : InRange X A := ⟨ha,fun x hx =>
    ⟨(Density.mem.mp (hs hx)).1,(Density.mem.mp (hs hx)).2.1⟩⟩
  obtain ⟨B,hb,sid,size,back⟩ := slice_with_map hd hin hc
  have lv : V.length ≤ opt (points R (X/d)) := by
    change (DivisorSampling.multiples A d).length ≤ _
    rw [← size]
    refine bound hb.1 ?_ sid
    intro x hx
    exact Density.mem.mpr ⟨(hb.2 x hx).1,(hb.2 x hx).2,
      right x (Density.mem.mp (hs (back x hx))).2.2⟩
  have hl : W.length + V.length = A.length := complementary (fun x => decide (d ∣ x)) A
  rw [← he,← hl]
  exact Nat.add_le_add lw lv

noncomputable def full (p X : Nat) := opt (points (SmallFactors p) X)
noncomputable def old (p X : Nat) := opt (points (SmallFactors (p-1)) X)
noncomputable def two (p X : Nat) :=
  opt (points (fun x => SmallFactors p x ∧ ¬ p*p ∣ x) X)

noncomputable def gap (p X : Nat) := old p X + full p (X/p) - full p X
noncomputable def gap₂ (p X : Nat) := old p X + old p (X/p) - two p X

variable {p : Nat}

private theorem lower {x : Nat} (hs : SmallFactors p x) (hd : ¬ p ∣ x) :
    SmallFactors (p-1) x := by
  intro q hq dv
  have := hs q hq dv
  have : q ≠ p := fun e => hd (e ▸ dv)
  omega

private theorem div_small {x d : Nat} (h : SmallFactors p (d*x)) : SmallFactors p x :=
  fun _ hq dv => h _ hq (Nat.dvd_trans dv (Nat.dvd_mul_left _ _))

theorem exact_gap (hp : Prime p) (X : Nat) :
    full p X + gap p X = old p X + full p (X/p) := by
  apply Nat.add_sub_of_le
  exact split (Nat.lt_trans Nat.zero_lt_one hp.1) X (fun _ => lower) (fun _ => div_small)

theorem exact_two (hp : Prime p) (X : Nat) :
    two p X + gap₂ p X = old p X + old p (X/p) := by
  apply Nat.add_sub_of_le
  apply split (Nat.lt_trans Nat.zero_lt_one hp.1) X
  · exact fun _ h => lower h.1
  · exact fun _ h => lower (div_small h.1) (fun dv =>
      h.2 (Nat.mul_dvd_mul (Nat.dvd_refl p) dv))

/-- The extra contribution of valuations ≥ 2 costs at most the entire
smooth optimum at X/p², in either direction. -/
theorem comparison (hp : Prime p) (X : Nat) :
    gap₂ p X ≤ old p (X/p) ∧ gap p X ≤ gap₂ p X + full p (X/(p*p)) ∧
    gap₂ p X ≤ gap p X + full p (X/(p*p)) := by
  have a : old p X ≤ two p X := by
    apply mono
    intro x h
    obtain ⟨hl,hu,hs⟩ := Density.mem.mp h
    exact Density.mem.mpr ⟨hl,hu,fun q hq hd => Nat.le_trans (hs q hq hd) (Nat.sub_le _ _),
      fun dv => by
        have := hs p hp (Nat.dvd_trans (Nat.dvd_mul_right _ _) dv)
        have := hp.1
        omega⟩
  have b : two p X ≤ full p X := by
    apply mono
    intro x h
    obtain ⟨hl,hu,hs⟩ := Density.mem.mp h
    exact Density.mem.mpr ⟨hl,hu,hs.1⟩
  have c : old p (X/p) ≤ full p (X/p) := by
    apply mono
    intro x h
    obtain ⟨hl,hu,hs⟩ := Density.mem.mp h
    exact Density.mem.mpr ⟨hl,hu,fun q hq hd => Nat.le_trans (hs q hq hd) (Nat.sub_le _ _)⟩
  have pos := Nat.lt_trans Nat.zero_lt_one hp.1
  have d : full p X ≤ two p X + full p (X/(p*p)) :=
    split (Nat.mul_pos pos pos) X (fun _ hs hd => ⟨hs,hd⟩) (fun _ => div_small)
  have e := exact_gap hp X
  have f := exact_two hp X
  have g := exact_gap hp (X/p)
  rw [Nat.div_div_eq_div_mul] at g
  omega

/-! ## Exact finite loss summed over rough parts -/

open FiniteSlices RoughSums Classical

/-- Optimize separately in every class indexed by the part on primes > y. -/
noncomputable def relaxed (y N : Nat) := total y (full y) N

noncomputable def lossAt (p N : Nat) := total (p-1) (gap p) N
noncomputable def loss₂ (p N : Nat) := total p (gap₂ p) N

private theorem full_zero (y : Nat) : full y 0 = 0 := by
  obtain ⟨hd,hs,_,_⟩ := Classical.choose_spec (cubeSidon_maximum (points (SmallFactors y) 0))
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (hd.length_le_of_subset hs) (by simp [points]))

private theorem flat (y : Nat) (h : ¬Prime (y+1)) (N : Nat) :
    relaxed (y+1) N = relaxed y N := by
  unfold relaxed RoughSums.total full
  rw [(unchanged h).1,(unchanged h).2]

theorem exact_step (hp : Prime p) (N : Nat) :
    relaxed p N + lossAt p N = relaxed (p-1) N := by
  have eq : total (p-1) (full p) N + lossAt p N =
      relaxed (p-1) N + total (p-1) (full p) (N/p) := by
    unfold relaxed lossAt
    rw [← RoughSums.add,← RoughSums.shift _ _ p _ (full_zero _),← RoughSums.add]
    exact congrArg (fun F => total (p-1) F N) (funext (exact_gap hp))
  rw [RoughSums.step hp] at eq
  unfold relaxed at *
  omega

theorem decreasing {a b : Nat} (h : a ≤ b) (N : Nat) :
    relaxed b N ≤ relaxed a N := by
  induction b with
  | zero => have : a = 0 := by omega
            simp [this]
  | succ b ih =>
    by_cases e : a = b+1
    · simp [e]
    have := ih (by omega)
    by_cases pr : Prime (b+1)
    · have eq := exact_step pr N
      simp only [Nat.add_sub_cancel] at eq
      omega
    · rwa [flat b pr]

theorem trivial_cut (N : Nat) : relaxed 0 N = N := by
  have top : points (RoughPart 0) N = List.range' 1 N := by
    apply List.filter_eq_self.mpr
    exact fun _ _ => decide_eq_true (fun q hq _ => Nat.lt_trans Nat.zero_lt_one hq.1)
  have one (X : Nat) (hx : 0 < X) : full 0 X = 1 := by
    let V := points (SmallFactors 0) X
    have sub : V ⊆ [1] := by
      intro x h
      obtain ⟨hl,_,hs⟩ := Density.mem.mp h
      rw [List.mem_singleton]
      by_cases h : 1 < x
      · obtain ⟨p,hp,dv⟩ := Representative.factor h
        have := hs p hp dv
        have := hp.1
        omega
      omega
    have back : [1] ⊆ V := by
      intro x h
      obtain rfl := List.mem_singleton.mp h
      refine Density.mem.mpr ⟨by decide,hx,fun p hp dv => ?_⟩
      have := Nat.le_of_dvd Nat.zero_lt_one dv
      have := hp.1
      omega
    obtain ⟨hd,hs,_,bound⟩ := Classical.choose_spec (cubeSidon_maximum V)
    exact Nat.le_antisymm (hd.length_le_of_subset (fun _ hm => sub (hs hm)))
      (bound [1] (by simp) back (by simp [IsCubeSidon]))
  unfold relaxed RoughSums.total
  rw [top,List.map_congr_left (g := fun _ => 1) (by
    intro d hd
    have hv := List.mem_range'_1.mp hd
    exact one _ ((Nat.le_div_iff_mul_le hv.1).mpr (by omega)))]
  suffices ∀ L : List Nat, (L.map fun _ => 1).sum = L.length by simp [this]
  intro L
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]

/-- At or above N all classes except the one indexed by 1 are empty. -/
theorem at_top {N y : Nat} (h : N ≤ y) :
    relaxed y N = opt (List.range' 1 N) := by
  have eq : points (SmallFactors y) N = List.range' 1 N := by
    apply List.filter_eq_self.mpr
    intro x hx
    have := List.mem_range'_1.mp hx
    exact decide_eq_true (fun p _ dv => Nat.le_trans (Nat.le_of_dvd this.1 dv) (by omega))
  unfold relaxed
  rw [final_index h (full_zero _),full,eq]

/-- Summing the two-layer deficits misses at most one unit per multiple
of p². This inequality holds on each finite prefix with no remainder. -/
theorem two_step (hp : Prime p) (N : Nat) :
    loss₂ p N ≤ lossAt p N ∧ lossAt p N ≤ loss₂ p N + N/(p*p) := by
  have eq : total p (two p) N + loss₂ p N + relaxed (p-1) (N/(p*p)) = relaxed (p-1) N := by
    have em : total p (two p) N + loss₂ p N =
        total p (old p) N + total p (old p) (N/p) := by
      unfold loss₂
      have hz : old p 0 = 0 := full_zero _
      rw [← RoughSums.add,← RoughSums.shift _ _ p _ hz,← RoughSums.add]
      exact congrArg (fun F => total p F N) (funext (exact_two hp))
    rw [em,← Nat.div_div_eq_div_mul]
    unfold relaxed old
    rw [RoughSums.step hp _ N,RoughSums.step hp _ (N/p),Nat.add_assoc]
    rfl
  have low : total p (two p) N ≤ relaxed p N := by
    apply RoughSums.mono
    intro X
    apply PrimeLayers.mono
    intro x hx
    obtain ⟨hl,hu,hs⟩ := Density.mem.mp hx
    exact Density.mem.mpr ⟨hl,hu,hs.1⟩
  have hi : relaxed p N ≤ total p (two p) N + relaxed p (N/(p*p)) := by
    unfold relaxed
    rw [← RoughSums.shift _ _ (p*p) _ (full_zero _),← RoughSums.add]
    apply RoughSums.mono
    intro X
    have pp := Nat.lt_trans Nat.zero_lt_one hp.1
    apply PrimeLayers.split (Nat.mul_pos pp pp) X
    · exact fun _ hs hd => ⟨hs,hd⟩
    · exact fun x hs q hq dv => hs q hq (Nat.dvd_trans dv (Nat.dvd_mul_left _ _))
  have small := decreasing (Nat.sub_le p 1) (N/(p*p))
  have size := decreasing (Nat.zero_le (p-1)) (N/(p*p))
  rw [trivial_cut] at size
  have := exact_step hp N
  omega

/-- Sum of the specified losses at primes in (y,z]. -/
noncomputable def paid (cost : Nat → Nat → Nat) (N y z : Nat) :=
  ((points (fun p => Prime p ∧ y < p) z).map (fun p => cost p N)).sum

private theorem empty_paid (cost : Nat → Nat → Nat) {N y z : Nat} (h : z ≤ y) :
    paid cost N y z = 0 := by
  have he : points (fun p => Prime p ∧ y < p) z = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨_,hu,_,lt⟩ := Density.mem.mp hx
    omega
  simp [paid,he]

private theorem next_paid (cost : Nat → Nat → Nat) {N y z : Nat} (h : y ≤ z) :
    paid cost N y (z+1) = paid cost N y z + if Prime (z+1) then cost (z+1) N else 0 := by
  unfold paid points
  rw [List.range'_1_concat,List.filter_append,List.map_append,List.sum_append,Nat.add_comm 1]
  by_cases pr : Prime (z+1) <;> simp [pr,show y < z+1 by omega]

/-- Every deletion needed on the full interval is charged to a prime
and a quotient. This identity includes the zero and unit prefixes. -/
theorem ledger {y z : Nat} (h : y ≤ z) (N : Nat) :
    relaxed z N + paid lossAt N y z = relaxed y N := by
  induction z with
  | zero =>
    have : y = 0 := by omega
    rw [empty_paid _ (Nat.zero_le y),this,Nat.add_zero]
  | succ z ih =>
    by_cases hz : y ≤ z
    · have eq := ih hz
      rw [next_paid _ hz]
      split
      · rename_i pr
        have := exact_step pr N
        simp only [Nat.add_sub_cancel] at this
        omega
      · rename_i pr
        rw [flat _ pr,Nat.add_zero,eq]
    · have : y = z+1 := by omega
      rw [empty_paid _ (show z+1 ≤ y by omega),this,Nat.add_zero]

theorem exact_interval (N : Nat) :
    opt (List.range' 1 N) + paid lossAt N 0 N = N := by
  simpa only [at_top (Nat.le_refl _),trivial_cut] using ledger (Nat.zero_le N) N

private theorem floor_error {z : Nat} (hz : 0 < z) (N : Nat) :
    N/((z+1)*(z+1)) + N/(z+1) ≤ N/z := by
  apply (Nat.le_div_iff_mul_le hz).mpr
  rw [← Nat.div_div_eq_div_mul,Nat.add_mul]
  have h := Nat.le_trans (Nat.mul_le_mul_left (N/(z+1)/(z+1)) (Nat.le_succ z))
    (Nat.div_mul_le_self (N/(z+1)) (z+1))
  have g := Nat.div_mul_le_self N (z+1)
  rw [Nat.mul_succ] at g
  omega

theorem ledger₂ {y z : Nat} (hy : 0 < y) (h : y ≤ z) (N : Nat) :
    relaxed z N + paid loss₂ N y z ≤ relaxed y N ∧
    relaxed y N + N/z ≤ relaxed z N + paid loss₂ N y z + N/y := by
  induction z with
  | zero => omega
  | succ z ih =>
    by_cases hz : y ≤ z
    · obtain ⟨lo,hi⟩ := ih hz
      have hf := floor_error (show 0 < z by omega) N
      rw [next_paid _ hz]
      split
      · rename_i pr
        have h1 := exact_step pr N
        have h2 := two_step pr N
        simp only [Nat.add_sub_cancel] at h1
        omega
      · rename_i pr
        rw [flat _ pr,Nat.add_zero]
        exact ⟨lo,Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_left _ _) hf) _) hi⟩
    · have : y = z+1 := by omega
      rw [empty_paid _ (show z+1 ≤ y by omega),this,Nat.add_zero]
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩

private noncomputable def best (y N d : Nat) :=
  Classical.choose (cubeSidon_maximum (points (SmallFactors y) (N/d)))

private theorem best_spec (y N d : Nat) :
    (best y N d).Nodup ∧ best y N d ⊆ points (SmallFactors y) (N/d) ∧
    IsCubeSidon (best y N d) := by
  obtain ⟨hd,hs,hc,_⟩ := Classical.choose_spec (cubeSidon_maximum (points (SmallFactors y) (N/d)))
  exact ⟨hd,hs,hc⟩

private noncomputable def joinBest (y N : Nat) (D : List Nat) :=
  D.flatMap fun d => (best y N d).map (d * ·)

private theorem unpack {y N x : Nat} {D : List Nat} (h : x ∈ joinBest y N D) :
    ∃ d ∈ D, ∃ u ∈ best y N d, d*u = x := by
  obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
  exact ⟨d,hd,List.mem_map.mp h⟩

private theorem join_nodup {y N : Nat} {D : List Nat} (hd : D.Nodup)
    (hs : D ⊆ points (RoughPart y) N) : (joinBest y N D).Nodup := by
  induction D with
  | nil => simp [joinBest]
  | cons d D ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp hd
    have hl := Density.mem.mp (hs (.head _))
    have tl : D ⊆ points (RoughPart y) N := fun _ h => hs (List.mem_cons_of_mem _ h)
    rw [joinBest,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨scale_nodup (best_spec y N d).1 hl.1,ih hd tl,?_⟩
    rintro a ha _ hb rfl
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,v,hv,eq⟩ := unpack (N := N) (y := y) hb
    have hl' := Density.mem.mp (tl he)
    have h := FiniteSlices.unique hl'.1 hl.1 hl'.2.2 hl.2.2
      (Density.mem.mp ((best_spec _ _ _).2.1 hv)).2.2
      (Density.mem.mp ((best_spec _ _ _).2.1 hu)).2.2 eq
    exact hne (h ▸ he)

/-- Simultaneous optima in all classes can be joined while avoiding
every row of primitive height ≤ y. No compatibility is imposed between
different classes. -/
theorem assemble (y N : Nat) :
    ∃ A, InRange N A ∧ A.length = relaxed y N ∧
      ¬∃ q, Good N q ∧ QuadInside A q ∧ height q ≤ y := by
  let D := points (RoughPart y) N
  let A := joinBest y N D
  have within (x) (hx : x ∈ A) : 1 ≤ x ∧ x ≤ N := by
    obtain ⟨d,hd,u,hu,rfl⟩ := unpack hx
    have hp := (Density.mem.mp hd).1
    have hl := Density.mem.mp ((best_spec _ _ _).2.1 hu)
    exact ⟨Nat.mul_pos hp hl.1,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hl.2.1⟩
  refine ⟨A,⟨join_nodup (nodup _ _) (fun _ h => h),within⟩,?_,?_⟩
  · simp only [A,D,joinBest,List.length_flatMap,List.length_map,relaxed,RoughSums.total]
    rfl
  rintro ⟨q,hg,hi,hh⟩
  let g := Rotation.gcd q
  let v := Dilation.divide g q
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hg.1)
  have eq : Narrow.dil g v = q := Dilation.restore (d := g) rfl
  have good : Good (N/g) v := ((Dilation.dilate_iff pg N v).mp
    (by rw [eq]; exact ⟨hg,rfl⟩)).1
  obtain ⟨h1,h2,h3,h4,_,he⟩ := good
  change v.b ≤ y at hh
  obtain ⟨d,u,du,rd,su⟩ := FiniteSlices.split y pg
  have dp : 0 < d := Nat.pos_of_mul_pos_right (du ▸ pg : 0 < d*u)
  have up : 0 < u := Nat.pos_of_mul_pos_left (du ▸ pg : 0 < d*u)
  have project (x : Nat) (hx : 0 < x) (le : x ≤ y) (mem : g*x ∈ A) :
      u*x ∈ best y N d := by
    obtain ⟨e,hm,w,hw,eq'⟩ := unpack mem
    rw [du,Nat.mul_assoc] at eq'
    obtain ⟨ep,_,re⟩ := Density.mem.mp hm
    have sw := (Density.mem.mp ((best_spec _ _ _).2.1 hw)).2.2
    have ux : SmallFactors y (u*x) := by rw [Nat.mul_comm]; exact small_mul hx le su
    have h := FiniteSlices.unique ep dp re rd sw ux eq'
    subst e
    rwa [← Nat.eq_of_mul_eq_mul_left dp eq']
  rw [← eq] at hi
  have ha := project v.a h1 (by omega) hi.1
  have hb := project v.b (by omega) hh hi.2.1
  have hc := project v.c (by omega) (by omega) hi.2.2.1
  have hd := project v.d (by omega) (by omega) hi.2.2.2
  exact (best_spec y N d).2.2.no_crossing ha hb hc hd
    (Nat.mul_le_mul_left u (by omega)) (Nat.mul_lt_mul_of_pos_left h2 up)
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le h2 h3) up) (by simp only [Nat.mul_pow,← Nat.mul_add,he])

/-- The sublinear target phrased solely in terms of two valuation
layers at finitely many consecutive primes and the starting optimum.
The cutoff z, including all primes tested, is independent of N. -/
def TwoLayerForcing : Prop :=
  ∀ k : Nat, 0 < k → ∃ z, k ≤ z ∧ ∃ U, ∀ N, U ≤ N →
    k * relaxed k N ≤ k * paid loss₂ N k z + 2*N

theorem vanishes_iff_two_layers : Vanishes ↔ TwoLayerForcing := by
  constructor
  · intro hv k hk
    obtain ⟨H,U,hU⟩ := vanishes_iff_finite.mp hv k hk
    refine ⟨k+H,by omega,U,fun N hn => ?_⟩
    obtain ⟨A,ha,sz,no⟩ := assemble (k+H) N
    have cap : k * relaxed (k+H) N < N := by
      rw [← sz]
      apply Nat.lt_of_not_ge
      intro h
      obtain ⟨q,hg,hi,hh⟩ := hU N hn A ha h
      exact no ⟨q,hg,hi,by omega⟩
    have le := Nat.mul_le_mul_left k (ledger₂ hk (Nat.le_add_right k H) N).2
    have rem := Nat.mul_div_le N k
    simp only [Nat.mul_add] at le
    omega
  · intro h k hk
    obtain ⟨z,hz,U,hU⟩ := h (2*k) (by omega)
    refine ⟨U,fun N hn A ha hs => ?_⟩
    have test := hU N hn
    have low := Nat.mul_le_mul_left (2*k) (ledger₂ (by omega) hz N).1
    have top := decreasing (Nat.le_max_right N z) N
    rw [at_top (Nat.le_max_left N z)] at top
    have sub : A ⊆ List.range' 1 N := by
      intro x hx
      have := ha.2 x hx
      exact List.mem_range'_1.mpr (by omega)
    have le : A.length ≤ opt (List.range' 1 N) :=
      (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 A ha.1 sub hs
    have bd := Nat.mul_le_mul_left (2*k) (Nat.le_trans le top)
    rw [Nat.mul_add] at low
    rw [Nat.mul_assoc] at bd
    rw [Nat.one_mul]
    omega

/-! ## Exact extension by single vertices -/

open PrimeLinks

/-- The only possible collisions after passing the individual tests. -/
theorem mixed_double {X : Nat} {A B : List Nat} (ha : IsCubeSidon A) (hb : IsCubeSidon B)
    (oa : ∀ a ∈ A, (1 ≤ a ∧ a ≤ X) ∧ ¬p ∣ a)
    (nb : ∀ b ∈ B, (1 ≤ b ∧ b ≤ X) ∧ p ∣ b)
    (compat : ∀ b ∈ B, IsCubeSidon (b::A)) :
    ∀ q, Good X q → QuadInside (A ++ B) q → multiplicity p q = 2 := by
  rintro q hg ⟨a,b,c,d⟩
  have hits := not_three hg p
  apply Classical.byContradiction
  intro bad
  have no {T : List Nat} (hs : IsCubeSidon T) (hi : QuadInside T q) : False := by
    obtain ⟨_,lt,le,gt,_,eq⟩ := hg
    exact hs.no_crossing hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 (by omega) lt (by omega) eq
  have choice (x) (hx : x ∈ A ++ B) :
      (x ∈ A ∧ ¬ p ∣ x) ∨ (x ∈ B ∧ p ∣ x) :=
    (List.mem_append.mp hx).imp (fun h => ⟨h,(oa _ h).2⟩) (fun h => ⟨h,(nb _ h).2⟩)
  rcases choice q.a a with ⟨aa,pa⟩|⟨aa,pa⟩ <;>
    rcases choice q.b b with ⟨bb,pb⟩|⟨bb,pb⟩ <;>
    rcases choice q.c c with ⟨cc,pc⟩|⟨cc,pc⟩ <;>
    rcases choice q.d d with ⟨dd,pd⟩|⟨dd,pd⟩ <;>
    simp [multiplicity,pa,pb,pc,pd] at hits bad
  · exact no ha ⟨aa,bb,cc,dd⟩
  · exact no (compat _ dd) (by simp [QuadInside,aa,bb,cc])
  · exact no (compat _ cc) (by simp [QuadInside,aa,bb,dd])
  · exact no (compat _ bb) (by simp [QuadInside,aa,cc,dd])
  · exact no (compat _ aa) (by simp [QuadInside,bb,cc,dd])
  · exact no hb ⟨aa,bb,cc,dd⟩

theorem join_iff {X : Nat} (hp : Prime p) (h5 : 5 ≤ p) (range : PrimeLinks.Range p X)
    {A B : List Nat} (ha : IsCubeSidon A) (hb : IsCubeSidon B)
    (oa : ∀ a ∈ A, (1 ≤ a ∧ a ≤ X) ∧ ¬p ∣ a)
    (nb : ∀ b ∈ B, (1 ≤ b ∧ b ≤ X) ∧ p ∣ b) :
    IsCubeSidon (A ++ B) ↔ ∀ b ∈ B, IsCubeSidon (b::A) := by
  constructor
  · intro h b hmem
    apply h.subset
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact List.mem_append.mpr (Or.inr hmem)
    · exact List.mem_append.mpr (Or.inl hx)
  intro compat
  apply cubeSidon_of_avoids_collisions (N := X)
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => (oa _ h).1) (fun h => (nb _ h).1)
  intro q hg hi
  have := mixed_double ha hb oa nb compat q hg hi
  have := one_or_all hp h5 range hg
  omega

/-- Single admissible vertices of valuation one, at their original scale. -/
noncomputable def links (p X : Nat) (A : List Nat) :=
  points (fun b => SmallFactors p b ∧ ¬p*p ∣ b ∧ p ∣ b ∧ IsCubeSidon (b::A)) X

/-- Finite comparison before (272). At every height the best separate
choice passing all single tests beats the joint optimum by at most the
number of rows with exactly two entries divisible by p. -/
theorem optimize_links_error {X b : Nat} (hp : Prime p)
    (cost : Count (fun q => Good X q ∧ multiplicity p q = 2) b) :
    let V := points (SmallFactors (p-1)) X
    (∀ A : List Nat, A.Nodup → A ⊆ V → IsCubeSidon A →
      A.length + opt (links p X A) ≤ two p X + b) ∧
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ IsCubeSidon A ∧
      two p X ≤ A.length + opt (links p X A) := by
  let V := points (SmallFactors (p-1)) X
  let W := points (fun x => SmallFactors p x ∧ ¬ p*p ∣ x) X
  have oa (a) (h : a ∈ V) : (1 ≤ a ∧ a ≤ X) ∧ ¬ p ∣ a := by
    obtain ⟨l,u,hs⟩ := Density.mem.mp h
    exact ⟨⟨l,u⟩,fun dv => by have := hs p hp dv; have := hp.1; omega⟩
  have upper (A : List Nat) (nd : A.Nodup) (hs : A ⊆ V) (hc : IsCubeSidon A) :
      A.length + opt (links p X A) ≤ two p X + b := by
    let B := Classical.choose (cubeSidon_maximum (links p X A))
    obtain ⟨hb,sb,cb,_⟩ := Classical.choose_spec (cubeSidon_maximum (links p X A))
    have nb (b) (h : b ∈ B) : (1 ≤ b ∧ b ≤ X) ∧ p ∣ b := by
      obtain ⟨l,u,_,_,dv,_⟩ := Density.mem.mp (sb h)
      exact ⟨⟨l,u⟩,dv⟩
    have dis : (A ++ B).Nodup := List.nodup_append.mpr ⟨nd,hb,by
      rintro a ha _ h rfl
      exact (oa _ (hs ha)).2 (nb _ h).2⟩
    have sub : A ++ B ⊆ W := by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨l,u,sm⟩ := Density.mem.mp (hs h)
        exact Density.mem.mpr ⟨l,u,fun q hq dv => Nat.le_trans (sm q hq dv) (Nat.sub_le _ _),
          fun dv => (oa _ (hs h)).2 (Nat.dvd_trans (Nat.dvd_mul_right _ _) dv)⟩
      · obtain ⟨l,u,sm,n,_⟩ := Density.mem.mp (sb h)
        exact Density.mem.mpr ⟨l,u,sm,n⟩
    obtain ⟨E,len,cover⟩ := cost
    let D := E.map Quad.a
    let C := (A ++ B).filter fun x => !(decide (x ∈ D))
    have sc : C ⊆ A ++ B := fun _ h => (List.mem_filter.mp h).1
    have sid : IsCubeSidon C := by
      apply cubeSidon_of_avoids_collisions (N := X)
      · intro x hx
        obtain ⟨l,u,_⟩ := Density.mem.mp (sub (sc hx))
        exact ⟨l,u⟩
      rintro q hg ⟨a,b',c,d⟩
      have mult := mixed_double hc cb (fun a h => oa a (hs h)) nb
        (fun _ h => (Density.mem.mp (sb h)).2.2.2.2.2)
        q hg ⟨sc a,sc b',sc c,sc d⟩
      have bad : q.a ∈ D := List.mem_map.mpr ⟨q,cover q ⟨hg,mult⟩,rfl⟩
      have : q.a ∉ D := by simpa using (List.mem_filter.mp a).2
      contradiction
    have size : C.length ≤ two p X :=
      bound (V := W) (dis.sublist List.filter_sublist) (fun _ h => sub (sc h)) sid
    have inc : A ++ B ⊆ C ++ D := by
      intro x hx
      by_cases h : x ∈ D
      · exact List.mem_append.mpr (Or.inr h)
      · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hx,by simp [h]⟩))
    have n := dis.length_le_of_subset inc
    rw [List.length_append,List.length_append,show D.length = E.length from List.length_map _] at n
    exact Nat.le_trans n (Nat.add_le_add size len)
  refine ⟨upper,?_⟩
  let C := Classical.choose (cubeSidon_maximum W)
  obtain ⟨hd,hs,hc,_⟩ := Classical.choose_spec (cubeSidon_maximum W)
  let A := C.filter fun x => !(decide (p ∣ x))
  let B := C.filter fun x => decide (p ∣ x)
  have sa : A ⊆ C := fun _ h => (List.mem_filter.mp h).1
  have sb : B ⊆ C := fun _ h => (List.mem_filter.mp h).1
  have sub : A ⊆ V := by
    intro x hx
    obtain ⟨l,u,sm,_⟩ := Density.mem.mp (hs (sa hx))
    refine Density.mem.mpr ⟨l,u,fun q hq dv => ?_⟩
    have := sm q hq dv
    have nd : ¬ p ∣ x := by simpa using (List.mem_filter.mp hx).2
    have : q ≠ p := fun e => nd (e ▸ dv)
    omega
  have link : B ⊆ links p X A := by
    intro x hx
    obtain ⟨l,u,sm,n⟩ := Density.mem.mp (hs (sb hx))
    refine Density.mem.mpr ⟨l,u,sm,n,of_decide_eq_true (List.mem_filter.mp hx).2,hc.subset ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact sb hx
    · exact sa h
  have nd : A.Nodup := hd.sublist List.filter_sublist
  have le : B.length ≤ opt (links p X A) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 B (hd.sublist List.filter_sublist) link (hc.subset sb)
  refine ⟨A,nd,sub,hc.subset sa,?_⟩
  have size : C.length ≤ A.length+B.length := by
    rw [← List.length_append]
    apply hd.length_le_of_subset
    intro x hx
    by_cases h : p ∣ x <;> simp [A,B,h] <;> exact hx
  exact Nat.le_trans size (Nat.add_le_add_left le _)

/-- Loss for an old list A is measured against an optimal Sidon subset
of its individually admissible new vertices. Reoptimization of A matters. -/
theorem optimize_links {X : Nat} (hp : Prime p) (h5 : 5 ≤ p) (range : PrimeLinks.Range p X) :
    let V := points (SmallFactors (p-1)) X
    (∀ A : List Nat, A.Nodup → A ⊆ V → IsCubeSidon A →
      A.length + opt (links p X A) ≤ two p X) ∧
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V ∧ IsCubeSidon A ∧
      A.length + opt (links p X A) = two p X := by
  have cost : Count (fun q => Good X q ∧ multiplicity p q = 2) 0 := by
    apply Count.empty
    rintro q ⟨hg,h⟩
    have := one_or_all hp h5 range hg
    omega
  obtain ⟨upper,A,nd,hs,hc,le⟩ := optimize_links_error hp cost
  exact ⟨upper,A,nd,hs,hc,Nat.le_antisymm (upper A nd hs hc) le⟩

/-- If the row budget is b, the threshold tested against every old list
lies between the actual deficit minus b and the actual deficit. -/
theorem gap_links_error {X b t : Nat} (hp : Prime p)
    (cost : Count (fun q => Good X q ∧ multiplicity p q = 2) b) :
    let test := ∀ A : List Nat, A.Nodup → A ⊆ points (SmallFactors (p-1)) X → IsCubeSidon A →
        t + A.length + opt (links p X A) ≤ old p X + old p (X/p)
    (t + b ≤ gap₂ p X → test) ∧ (test → t ≤ gap₂ p X) := by
  obtain ⟨upper,A,nd,hs,hc,le⟩ := optimize_links_error hp cost
  have := exact_two hp X
  constructor
  · intro ht C hd ss sc
    have := upper C hd ss sc
    omega
  · intro h
    have := h A nd hs hc
    omega

/-- Exactly the robustness needed of the one-vertex obstruction. The
first term allows the old optimum to lose some vertices and free links. -/
theorem gap_iff_links {X t : Nat} (hp : Prime p) (h5 : 5 ≤ p) (range : PrimeLinks.Range p X) :
    t ≤ gap₂ p X ↔
      ∀ A : List Nat, A.Nodup → A ⊆ points (SmallFactors (p-1)) X → IsCubeSidon A →
        t + A.length + opt (links p X A) ≤ old p X + old p (X/p) := by
  obtain ⟨le,A,hd,hs,hc,eq⟩ := optimize_links hp h5 range
  have h := exact_two hp X
  constructor
  · intro ht B hb sb cb
    have := le B hb sb cb
    omega
  · intro test
    have := test A hd hs hc
    omega

/-! ## One old set for a whole band of large primes -/

private theorem no_square {N x : Nat} (hp : N < p*p) (hx : 0 < x) (hb : x ≤ N) :
    ¬p*p ∣ x := fun dv => Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_dvd hx dv) hb) hp

private theorem two_full {N : Nat} (hp : N < p*p) : two p N = full p N := by
  apply Nat.le_antisymm
  · apply PrimeLayers.mono
    intro x h
    obtain ⟨hl,hu,hs,_⟩ := Density.mem.mp h
    exact Density.mem.mpr ⟨hl,hu,hs⟩
  · apply PrimeLayers.mono
    intro x h
    obtain ⟨hl,hu,hs⟩ := Density.mem.mp h
    exact Density.mem.mpr ⟨hl,hu,hs,no_square hp hl hu⟩

noncomputable def capacity (p N : Nat) := old p (N/p)
noncomputable def available (A : List Nat) (p N : Nat) := opt (links p N A)

/-- Only valuation 0 or 1 is possible above sqrt N. -/
theorem high_sum {N y z : Nat} (hy : N < (y+1)*(y+1)) (h : y ≤ z) :
    full z N + paid gap₂ N y z = full y N + paid capacity N y z := by
  induction z with
  | zero =>
    have : y = 0 := by omega
    rw [empty_paid _ (Nat.zero_le y),empty_paid _ (Nat.zero_le y),this]
  | succ z ih =>
    by_cases hz : y ≤ z
    · have eq := ih hz
      rw [next_paid _ hz,next_paid _ hz]
      by_cases pr : Prime (z+1)
      · have ns := Nat.lt_of_lt_of_le hy (Nat.mul_self_le_mul_self (Nat.succ_le_succ hz))
        have step := exact_two pr N
        rw [two_full ns] at step
        change full (z+1) N + gap₂ (z+1) N = full z N + capacity (z+1) N at step
        rw [ite_eq_left pr,ite_eq_left pr]
        omega
      · have e : full (z+1) N = full z N := by unfold full; rw [(RoughSums.unchanged pr).2]
        rw [ite_eq_right pr,ite_eq_right pr,e,Nat.add_zero,Nat.add_zero,eq]
    · have : y = z+1 := by omega
      rw [empty_paid _ (show z+1 ≤ y by omega),empty_paid _ (show z+1 ≤ y by omega),this]

private theorem restrict_band {N y z : Nat} (hy : N < (y+1)*(y+1)) (h : y ≤ z)
    (B : List Nat) (hd : B.Nodup) (hs : B ⊆ points (SmallFactors z) N) (hc : IsCubeSidon B) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ B ∧ A ⊆ points (SmallFactors y) N ∧
      (∀ x ∈ B, SmallFactors y x → x ∈ A) ∧
      B.length ≤ A.length + paid (available A) N y z := by
  induction z generalizing B with
  | zero =>
    have : y = 0 := by omega
    subst y
    exact ⟨B,hd,fun _ h => h,hs,fun _ h _ => h,Nat.le_add_right _ _⟩
  | succ z ih =>
    by_cases hz : y ≤ z
    · by_cases pr : Prime (z+1)
      · let p := z+1
        have ns : N < p*p := Nat.lt_of_lt_of_le hy (Nat.mul_self_le_mul_self (Nat.succ_le_succ hz))
        let C := B.filter fun x => !(decide (p ∣ x))
        let D := B.filter fun x => decide (p ∣ x)
        have sc : C ⊆ B := fun _ h => (List.mem_filter.mp h).1
        have sd : D ⊆ B := fun _ h => (List.mem_filter.mp h).1
        have sub : C ⊆ points (SmallFactors z) N := by
          intro x hx
          obtain ⟨hl,hu,sm⟩ := Density.mem.mp (hs (sc hx))
          have hnd : ¬ p ∣ x := by simpa using (List.mem_filter.mp hx).2
          exact Density.mem.mpr ⟨hl,hu,lower sm hnd⟩
        obtain ⟨A,nd,sa,ha,all,le⟩ := ih hz C (hd.sublist List.filter_sublist) sub (hc.subset sc)
        have ab : A ⊆ B := fun _ h => sc (sa h)
        have link : D ⊆ links p N A := by
          intro x hx
          obtain ⟨hl,hu,sm⟩ := Density.mem.mp (hs (sd hx))
          refine Density.mem.mpr ⟨hl,hu,sm,no_square ns hl hu,
            of_decide_eq_true (List.mem_filter.mp hx).2,hc.subset ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact sd hx
          · exact ab ht
        have dl : D.length ≤ available A p N :=
          (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 D
            (hd.sublist List.filter_sublist) link (hc.subset sd)
        have len : B.length ≤ C.length+D.length := by
          rw [← List.length_append]
          apply hd.length_le_of_subset
          intro x hx
          by_cases h : p ∣ x <;> simp [C,D,h,hx]
        have incl (x) (hx : x ∈ B) (sm : SmallFactors y x) : x ∈ A := by
          apply all x _ sm
          have hn : ¬ p ∣ x := fun dv => by
            have := sm p pr dv
            unfold p at this
            omega
          exact List.mem_filter.mpr ⟨hx,by simp [hn]⟩
        refine ⟨A,nd,ab,ha,incl,?_⟩
        rw [next_paid _ hz,ite_eq_left pr,← Nat.add_assoc]
        exact Nat.le_trans len (Nat.add_le_add le dl)
      · rw [(RoughSums.unchanged pr).2] at hs
        obtain ⟨A,nd,sa,ha,all,le⟩ := ih hz B hd hs hc
        exact ⟨A,nd,sa,ha,all,by rw [next_paid _ hz,ite_eq_right pr,Nat.add_zero]; exact le⟩
    · have : y = z+1 := by omega
      rw [this]
      exact ⟨B,hd,fun _ h => h,hs,fun _ h _ => h,Nat.le_add_right _ _⟩

/-- Simultaneous link control on the exact restriction of *any*
maximizer at the upper cutoff. -/
theorem optimizer_links {N y z : Nat} (hy : N < (y+1)*(y+1)) (h : y ≤ z)
    (B : List Nat) (hd : B.Nodup) (hs : B ⊆ points (SmallFactors z) N)
    (hc : IsCubeSidon B) (optimum : B.length = full z N) :
    ∃ A : List Nat, A.Nodup ∧ (∀ x, x ∈ A ↔ x ∈ B ∧ SmallFactors y x) ∧
      full y N + paid capacity N y z ≤
        A.length + paid (available A) N y z + paid gap₂ N y z := by
  obtain ⟨A,nd,sa,ha,all,le⟩ := restrict_band hy h B hd hs hc
  refine ⟨A,nd,fun x => ⟨fun hx => ⟨sa hx,(Density.mem.mp (ha hx)).2.2⟩,
    fun hx => all x hx.1 hx.2⟩,?_⟩
  rw [← high_sum hy h,← optimum]
  exact Nat.add_le_add_right le _

/-- All links on the right refer to the SAME A, which may be chosen
inside any optimizer at the upper cutoff. The deviation from optimality
of A plus its aggregate link shortfall is bounded by the local gaps. -/
theorem common_links {N y z : Nat} (hy : N < (y+1)*(y+1)) (h : y ≤ z) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ points (SmallFactors y) N ∧ IsCubeSidon A ∧
      full y N + paid capacity N y z ≤
        A.length + paid (available A) N y z + paid gap₂ N y z := by
  obtain ⟨hd,hs,hc,_⟩ := Classical.choose_spec (cubeSidon_maximum (points (SmallFactors z) N))
  obtain ⟨A,nd,sa,ha,_,le⟩ := restrict_band hy h _ hd hs hc
  refine ⟨A,nd,ha,hc.subset sa,?_⟩
  rw [← high_sum hy h]
  exact Nat.add_le_add_right le _

/-- The single-vertex test cannot simply be extended to X < p². -/
theorem obstruction37 :
    962 < 37*37 ∧ Prime 37 ∧
    (∀ x ∈ [39,575], ¬37 ∣ x) ∧ (∀ x ∈ [888,962], 37 ∣ x) ∧
    IsCubeSidon [39,575] ∧ IsCubeSidon [888,962] ∧
    (∀ x ∈ [888,962], IsCubeSidon (x::[39,575])) ∧
    ¬ IsCubeSidon ([39,575] ++ [888,962]) := by
  have pr : Prime 37 := by
    refine ⟨by decide,fun d hd => ?_⟩
    have := Nat.le_of_dvd (by decide : 0 < 37) hd
    exact (by decide : ∀ i, i < 38 → i ∣ 37 → i = 1 ∨ i = 37) d (by omega) hd
  refine ⟨by decide,pr,by decide,by decide,?_,?_,?_,?_⟩
  · unfold IsCubeSidon; decide
  · unfold IsCubeSidon; decide
  · unfold IsCubeSidon; decide
  · intro hs
    exact hs.no_crossing (a := 39) (b := 962) (c := 575) (d := 888)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem link_capacity (hp : Prime p) (A : List Nat) (N : Nat) :
    available A p N ≤ capacity p N := by
  let V := links p N A
  obtain ⟨hd,hs,hc,_⟩ := Classical.choose_spec (cubeSidon_maximum V)
  let B := Classical.choose (cubeSidon_maximum V)
  have rg : InRange N B := ⟨hd,fun _ h =>
    ⟨(Density.mem.mp (hs h)).1,(Density.mem.mp (hs h)).2.1⟩⟩
  obtain ⟨C,hb,sid,sz,back⟩ := slice_with_map (Nat.lt_trans Nat.zero_lt_one hp.1) rg hc
  have eq : DivisorSampling.multiples B p = B := List.filter_eq_self.mpr fun _ h =>
    decide_eq_true (Density.mem.mp (hs h)).2.2.2.2.1
  have sub : C ⊆ points (SmallFactors (p-1)) (N/p) := by
    intro x h
    obtain ⟨_,_,sm,ns,_⟩ := Density.mem.mp (hs (back x h))
    refine Density.mem.mpr ⟨(hb.2 x h).1,(hb.2 x h).2,lower ?_ (fun dv =>
      ns (Nat.mul_dvd_mul (Nat.dvd_refl p) dv))⟩
    exact fun q hq dv => sm q hq (Nat.dvd_trans dv (Nat.dvd_mul_left _ _))
  change C.length = (DivisorSampling.multiples B p).length at sz
  rw [eq] at sz
  change B.length ≤ _
  rw [← sz]
  exact (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 C hb.1 sub sid

theorem capacity_eq {N : Nat} (h : N < p*p) :
    capacity p N = opt (List.range' 1 (N/p)) := by
  have pp : 0 < p := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le N) h)
  have l := (Nat.div_lt_iff_lt_mul pp).mpr h
  have eq : points (SmallFactors (p-1)) (N/p) = List.range' 1 (N/p) := by
    apply List.filter_eq_self.mpr
    intro x hx
    have := List.mem_range'_1.mp hx
    exact decide_eq_true (fun q _ dv => Nat.le_trans (Nat.le_of_dvd this.1 dv) (by omega))
  unfold capacity old
  rw [eq]

/-! ## Round 54 (Claude): finite core of the dyadic bound (206)

Holding the cutoff y fixed with N < (y+1)², the separate optimum
`full y N + Σ_{y<p≤z} capacity p N` is 1-Lipschitz in N, because each
new integer lies in at most one class. Combined with `high_sum` this gives
G_M ≥ G_N - (N - M) for the aggregate two-layer deficit. -/

/-- Adding one integer raises an optimum by at most one, and not at all
if it fails the predicate. -/
theorem opt_succ (P : Nat → Prop) (X : Nat) :
    opt (points P (X+1)) ≤ opt (points P X) + (if P (X+1) then 1 else 0) := by
  by_cases hP : P (X+1)
  · rw [ite_eq_left hP]
    obtain ⟨A,hd,hs,hc,he⟩ := attain (points P (X+1))
    have sub : A.erase (X+1) ⊆ points P X := by
      intro x hx
      obtain ⟨ne,hm⟩ := (List.Nodup.mem_erase_iff hd).mp hx
      obtain ⟨h1,h2,h3⟩ := Density.mem.mp (hs hm)
      exact Density.mem.mpr ⟨h1,by omega,h3⟩
    have le := bound (hd.erase (X+1)) sub (hc.subset List.erase_subset)
    rw [← he]
    by_cases m : X+1 ∈ A
    · have := List.length_erase_of_mem m
      omega
    · rw [List.erase_of_not_mem m] at le
      omega
  · rw [ite_eq_right hP]
    have : points P (X+1) = points P X := by
      unfold points
      rw [List.range'_1_concat,List.filter_append]
      simp [show 1 + X = X + 1 by omega,hP]
    rw [this]
    omega

theorem capacity_succ (X : Nat) :
    capacity p (X+1) ≤ capacity p X + (if p ∣ X+1 then 1 else 0) := by
  unfold capacity old
  rw [Nat.succ_div]
  by_cases h : p ∣ X+1
  · simp only [ite_eq_left h]
    have := opt_succ (SmallFactors (p-1)) (X/p)
    split at this <;> omega
  · simp [ite_eq_right h]

private theorem sum_le {L : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ L, g x ≤ f x) :
    (L.map g).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (.head _)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem sum_one {L : List Nat} (nd : L.Nodup) {f g : Nat → Nat} {P : Nat → Prop}
    (h1 : ∀ x ∈ L, g x ≤ f x + 1) (h2 : ∀ x ∈ L, ¬ P x → g x ≤ f x)
    (uniq : ∀ a ∈ L, ∀ b ∈ L, P a → P b → a = b) :
    (L.map g).sum ≤ (L.map f).sum + 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    by_cases pa : P a
    · have ha := h1 a (.head _)
      have rest : (L.map g).sum ≤ (L.map f).sum := by
        apply sum_le
        intro x hx
        by_cases px : P x
        · exact absurd (uniq a (.head _) x (List.mem_cons_of_mem _ hx) pa px ▸ hx) na
        · exact h2 x (List.mem_cons_of_mem _ hx) px
      omega
    · have ha := h2 a (.head _) pa
      have := ih nd (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
        (fun a ha b hb => uniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      omega

/-- Two distinct primes above y cannot both divide n < (y+1)². -/
theorem unique_large {n y q r : Nat} (hn : n < (y+1)*(y+1)) (hq : Prime q) (hr : Prime r)
    (yq : y < q) (yr : y < r) (dq : q ∣ n) (dr : r ∣ n) (pos : 0 < n) : q = r := by
  apply Classical.byContradiction
  intro ne
  have cop : Nat.gcd q r = 1 := by
    rcases hq.2 _ (Nat.gcd_dvd_left q r) with h|h
    · exact h
    · have dv : q ∣ r := h ▸ Nat.gcd_dvd_right q r
      rcases hr.2 _ dv with h'|h'
      · have := hq.1; omega
      · exact absurd h' ne
  have := Nat.le_of_dvd pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd cop dq dr)
  have := Nat.mul_le_mul (show y+1 ≤ q by omega) (show y+1 ≤ r by omega)
  omega

/-- One new integer raises the separate optimum by at most one. -/
theorem separate_succ {X y z : Nat} (hy : X+1 < (y+1)*(y+1)) :
    full y (X+1) + paid capacity (X+1) y z ≤ full y X + paid capacity X y z + 1 := by
  unfold paid
  have hf := opt_succ (SmallFactors y) X
  change full y (X+1) ≤ full y X + _ at hf
  by_cases sm : SmallFactors y (X+1)
  · rw [ite_eq_left sm] at hf
    have : ((points (fun p => Prime p ∧ y < p) z).map (fun p => capacity p (X+1))).sum ≤
        ((points (fun p => Prime p ∧ y < p) z).map (fun p => capacity p X)).sum := by
      apply sum_le
      intro q hq
      obtain ⟨_,_,pr,lt⟩ := Density.mem.mp hq
      have c := capacity_succ (p := q) X
      have nd : ¬ q ∣ X+1 := fun dv => by have := sm q pr dv; omega
      rwa [ite_eq_right nd,Nat.add_zero] at c
    omega
  · rw [ite_eq_right sm,Nat.add_zero] at hf
    have : ((points (fun p => Prime p ∧ y < p) z).map (fun p => capacity p (X+1))).sum ≤
        ((points (fun p => Prime p ∧ y < p) z).map (fun p => capacity p X)).sum + 1 := by
      apply sum_one (Density.nodup _ _) (P := fun q => q ∣ X+1)
      · intro q _
        have c := capacity_succ (p := q) X
        split at c <;> omega
      · intro q _ nd
        have c := capacity_succ (p := q) X
        rwa [ite_eq_right nd,Nat.add_zero] at c
      · intro a ha b hb da db
        obtain ⟨_,_,pa,la⟩ := Density.mem.mp ha
        obtain ⟨_,_,pb,lb⟩ := Density.mem.mp hb
        exact unique_large hy pa pb la lb da db (by omega)
    omega

/-- The separate optimum above a fixed cutoff y is 1-Lipschitz below (y+1)². -/
theorem separate_lipschitz {M N y z : Nat} (hy : N < (y+1)*(y+1)) (h : M ≤ N) :
    full y N + paid capacity N y z ≤ full y M + paid capacity M y z + (N - M) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have step := separate_succ (X := M+d) (z := z) (by omega : M+d+1 < (y+1)*(y+1))
    have := ih (by omega) (by omega)
    rw [show M + (d+1) = M+d+1 by omega]
    omega

private theorem full_mono {y M N : Nat} (h : M ≤ N) : full y M ≤ full y N := by
  apply mono
  intro x hx
  obtain ⟨h1,h2,h3⟩ := Density.mem.mp hx
  exact Density.mem.mpr ⟨h1,by omega,h3⟩

/-- Finite core of (206): with y fixed, the aggregate two-layer deficit
G = Σ_{y<p} gap₂ p · drops by at most N - M from N to M. -/
theorem deficit_drop {M N y : Nat} (hy : N < (y+1)*(y+1)) (hyN : y ≤ N) (h : M ≤ N) :
    paid gap₂ N y N ≤ paid gap₂ M y N + (N - M) := by
  have a := high_sum hy hyN
  have b := high_sum (Nat.lt_of_le_of_lt h hy) hyN
  have c := separate_lipschitz (z := N) hy h
  have d : full N M ≤ full N N := full_mono h
  omega

/-- Primes above the height contribute no two-layer deficit. -/
theorem paid_tail {M N y : Nat} (hyM : y ≤ M) (h : M ≤ N) :
    paid gap₂ M y N = paid gap₂ M y M := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show M + (d+1) = (M+d)+1 by omega,next_paid _ (by omega),ih (by omega)]
    split
    · rename_i pr
      have := (comparison pr M).1
      rw [Nat.div_eq_of_lt (by omega : M < M+d+1)] at this
      have z : old (M+d+1) 0 = 0 := full_zero _
      omega
    · rfl

/-- Lowering the cutoff only adds nonnegative terms. -/
theorem paid_cutoff (cost : Nat → Nat → Nat) {N y y' z : Nat} (h : y' ≤ y) :
    paid cost N y z ≤ paid cost N y' z := by
  induction z with
  | zero => rw [empty_paid _ (Nat.zero_le y)]; exact Nat.zero_le _
  | succ z ih =>
    by_cases hz : y ≤ z
    · rw [next_paid _ hz,next_paid _ (Nat.le_trans h hz)]
      exact Nat.add_le_add_right ih _
    · rw [empty_paid _ (show z+1 ≤ y by omega)]
      exact Nat.zero_le _

/-- Dyadic step of (206), with each height using its own cutoff y' ≤ y. -/
theorem deficit_drop' {M N y y' : Nat} (hy : N < (y+1)*(y+1)) (hyy : y' ≤ y) (hyM : y ≤ M)
    (h : M ≤ N) : paid gap₂ N y N ≤ paid gap₂ M y' M + (N - M) := by
  have a := deficit_drop hy (Nat.le_trans hyM h) h
  rw [paid_tail hyM h] at a
  have := paid_cutoff gap₂ (N := M) (z := M) hyy
  omega

/-! ## Round 55. Uniform finite bounds for both series in (206) -/

open RoughFrequency DeficitSeries

private theorem series_aux (cut : Nat → Nat) (F : Nat → Nat → Nat)
    (low : ∀ p, Prime p → cut p ≤ p)
    (bound : ∀ p, Prime p → ∀ N, RoughSums.total (cut p) (F p) N ≤ lossAt p N)
    (K Q : Nat) (w : Nat → Nat → Nat)
    (cost : ∀ p, Prime p → p ≤ K → ∀ x, 0 < x → x ≤ K →
      ((cut p).log2+1)*(x*(x+1))*w p x ≤ Q*F p x) :
    RoughFrequency.mass (fun x => paid w x 0 K) (List.range' 1 K) ≤ 1026*Q := by
  obtain ⟨N,pn,_,h⟩ := ready K
  let L := List.range' 1 K
  let P := points (fun p => Prime p ∧ 0 < p) K
  have b : N*RoughFrequency.mass (fun p => RoughFrequency.mass (w p) L) P ≤
      1026*Q*paid lossAt N 0 K := by
    change _ ≤ 1026*Q*RoughFrequency.mass (fun p => lossAt p N) P
    rw [← mass_mul,← mass_mul]
    apply mass_mono
    intro p hp
    obtain ⟨_,le,pr,_⟩ := Density.mem.mp hp
    exact Nat.le_trans (local_bound (L := L) (Q := Q) h
      (Nat.le_trans (low p pr) le) List.nodup_range'
      (fun x hx => by have := List.mem_range'_1.mp hx; omega) (F p) (w p) (fun x hx => by
        have := List.mem_range'_1.mp hx; exact cost p pr le x (by omega) (by omega)))
      (Nat.mul_le_mul_left _ (bound p pr N))
  have bd : paid lossAt N 0 K ≤ N := by
    have := ledger (Nat.zero_le K) N
    rw [trivial_cut] at this
    omega
  rw [transpose P L w] at b
  apply Nat.le_of_mul_le_mul_left _ pn
  exact Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_left _ bd) (Nat.le_of_eq (Nat.mul_comm _ _)))

/-- Finite double series over all two-layer deficits. The logarithm is
evaluated at p. Q is an arbitrary common denominator. -/
theorem prime_series (K Q : Nat) (w : Nat → Nat → Nat)
    (cost : ∀ p, Prime p → p ≤ K → ∀ x, 0 < x → x ≤ K →
      (p.log2+1)*(x*(x+1))*w p x ≤ Q*gap₂ p x) :
    RoughFrequency.mass (fun x => paid w x 0 K) (List.range' 1 K) ≤ 1026*Q :=
  series_aux id gap₂ (fun _ _ => Nat.le_refl _) (fun _ pr N => (two_step pr N).1) K Q w cost

/-- The version with every valuation layer included at the prime step.
The logarithm now uses p-1 since this is the rough-part cutoff. -/
theorem full_prime_series (K Q : Nat) (w : Nat → Nat → Nat)
    (cost : ∀ p, Prime p → p ≤ K → ∀ x, 0 < x → x ≤ K →
      ((p-1).log2+1)*(x*(x+1))*w p x ≤ Q*gap p x) :
    RoughFrequency.mass (fun x => paid w x 0 K) (List.range' 1 K) ≤ 1026*Q :=
  series_aux (· - 1) gap (fun p _ => Nat.sub_le p 1) (fun _ _ _ => Nat.le_refl _) K Q w cost

/-- The diagonal cutoff for a common old part in (205). -/
noncomputable def G (x : Nat) := paid gap₂ x x.sqrt x

theorem G_linear : Linear G 1026 := by
  intro K Q w cost
  obtain ⟨D,pd,dv⟩ := denominator K
  let v (p x : Nat) := if p ≤ x then D/den x * Q * gap₂ p x else 0
  have e (x) (hx : 0 < x) (le : x ≤ K) : den x * (D/den x * Q) = D*Q := by
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' (dv x hx le)]
  have sum := prime_series K (D*Q) v (by
    intro p pr hp x hx hu
    unfold v
    split
    · rename_i h
      rw [← e x hx hu, Nat.mul_assoc (den x)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.succ_le_succ (log_mono (Nat.lt_trans Nat.zero_lt_one pr.1) h)))
    · simp)
  have sub (x) (hu : x ≤ K) : paid v x 0 x ≤ paid v x 0 K := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
    unfold paid points
    rw [← List.range'_append,List.filter_append,List.map_append,List.sum_append]
    exact Nat.le_add_right _ _
  have one (x) (h : x ∈ List.range' 1 K) : D*w x ≤ paid v x 0 K := by
    obtain ⟨hx,hu⟩ := List.mem_range'_1.mp h
    have le : x ≤ K := by omega
    refine Nat.le_trans ?_ (sub x le)
    have eq : paid v x 0 x = D/den x * Q * paid gap₂ x 0 x := by
      unfold paid
      rw [List.map_congr_left (g := fun p => D/den x * Q * gap₂ p x) (by
        intro p hp; exact ite_eq_left (Density.mem.mp hp).2.1)]
      exact mass_mul _ _ _
    rw [eq]
    have hi := paid_cutoff gap₂ (N := x) (z := x) (Nat.zero_le x.sqrt)
    apply Nat.le_of_mul_le_mul_left _ (den_pos hx)
    rw [← Nat.mul_assoc (den x) (D/den x*Q),e x hx le,Nat.mul_left_comm,
      Nat.mul_assoc D]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (cost x hx le) (Nat.mul_le_mul_left _ hi))
  have b := mass_mono one
  rw [mass_mul] at b
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans b (Nat.le_trans sum (Nat.le_of_eq (by grind)))) pd

theorem G_le (n : Nat) : G n ≤ n := by
  have le : n.sqrt ≤ n := by
    by_cases h : 0 < n.sqrt
    · exact Nat.le_trans (Nat.le_mul_of_pos_left _ h) (Nat.sqrt_le _)
    · omega
  have c := deficit_drop (Nat.lt_succ_sqrt n) le (Nat.zero_le n)
  have z : opt (List.range' 1 0) = 0 := by
    obtain ⟨hd,hs,_,_⟩ := Classical.choose_spec (cubeSidon_maximum (List.range' 1 0))
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (hd.length_le_of_subset hs) (by simp))
  have b : paid gap₂ 0 n.sqrt n = 0 := by
    unfold paid
    rw [List.map_congr_left (g := fun _ => 0) (by
      intro p hp
      obtain ⟨pp,_,pr,_⟩ := Density.mem.mp hp
      have u : gap₂ p 0 ≤ capacity p 0 := (comparison pr 0).1
      rwa [capacity_eq (Nat.mul_pos pp pp),Nat.zero_div,z,Nat.le_zero] at u)]
    exact (mass_const _ 0).trans (Nat.mul_zero _)
  rw [b] at c
  exact Nat.le_trans c (by omega)

theorem G_drop (a i : Nat) (lo : a < i) (hi : i ≤ a+a) :
    G (a+a) ≤ G i + (a+a-i) := by
  apply deficit_drop' (Nat.lt_succ_sqrt _) _ _ hi
  · apply Nat.le_of_not_gt
    intro gt
    have := Nat.mul_self_le_mul_self gt
    have := Nat.lt_succ_sqrt (a+a)
    have := Nat.sqrt_le i
    omega
  · apply Nat.le_of_not_gt
    intro gt
    have := Nat.mul_self_le_mul_self (show a+1 ≤ (a+a).sqrt by omega)
    rw [Nat.succ_mul,Nat.mul_succ] at this
    have := Nat.sqrt_le (a+a)
    omega

/-- Uniform rational partial sums for Σ_j (G(2^j)/2^j)² / j. -/
theorem G_squares : Squares G 16416 :=
  dyadic G_linear G_le G_drop

/-! ## Round 55. Exchange inequalities for the old optimum and simultaneous links -/

/-- All members of B can be added individually. -/
def FreeFor (B A : List Nat) := ∀ b ∈ B, IsCubeSidon (b::A)

/-- A list of forbidden old subsets, typically triples. Repetitions
give integer weights. Any new side can be used, with its own blockers. -/
def Tests (B : List Nat) (E : List (List Nat)) :=
  ∀ T ∈ E, ∃ b ∈ B, ¬IsCubeSidon (b::T)

private theorem split_filter {α : Type} (P : α → Bool) (L : List α) :
    (L.filter (fun x => !(P x))).length + (L.filter P).length = L.length := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : P a <;> simp [h] <;> omega

def load (E : List (List Nat)) (x : Nat) := (E.filter (fun T => decide (x ∈ T))).length

private theorem covers {A B W : List Nat} {E : List (List Nat)}
    (fr : FreeFor B A) (rows : Tests B E) (inside : ∀ T ∈ E, T ⊆ W) :
    E.length ≤ ((W.filter (fun v => decide (v ∉ A))).map (load E)).sum := by
  let D := W.filter (fun v => decide (v ∉ A))
  have hit (T) (ht : T ∈ E) : ∃ v ∈ D, v ∈ T := by
    obtain ⟨b,hb,h⟩ := rows T ht
    apply Classical.byContradiction
    intro no
    apply h
    apply (fr b hb).subset
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .head _
    · apply List.mem_cons_of_mem
      exact Classical.byContradiction fun hn =>
        no ⟨x,List.mem_filter.mpr ⟨inside T ht hx,decide_eq_true hn⟩,hx⟩
  suffices ∀ L : List Nat, ∀ P : List (List Nat), (∀ T ∈ P, ∃ v ∈ L, v ∈ T) →
      P.length ≤ (L.map (load P)).sum from this D E hit
  intro L P good
  induction L generalizing P with
  | nil =>
    have : P = [] := List.eq_nil_iff_forall_not_mem.mpr fun t ht => by
      obtain ⟨_,h,_⟩ := good t ht
      contradiction
    simp [this]
  | cons a L ih =>
    let R := P.filter (fun T => !(decide (a ∈ T)))
    have tail : R.length ≤ (L.map (load R)).sum := by
      apply ih
      intro T ht
      obtain ⟨m,n⟩ := List.mem_filter.mp ht
      obtain ⟨v,hv,h⟩ := good T m
      rcases List.mem_cons.mp hv with rfl|hv
      · simp [h] at n
      · exact ⟨v,hv,h⟩
    have le : (L.map (load R)).sum ≤ (L.map (load P)).sum := by
      apply RoughFrequency.mass_mono
      exact fun _ _ => ((List.filter_sublist (p := fun T => !(decide (a ∈ T)))).filter _).length_le
    have eq : R.length + load P a = P.length := split_filter (fun T => decide (a ∈ T)) P
    rw [List.map_cons,List.sum_cons]
    omega

/-- The maximal weighted saving K can be computed without enforcing
any mixed rows. Its use allows unrelated old maximizers. -/
theorem weighted_free {A B V : List Nat} {E : List (List Nat)} {Q K : Nat}
    (nd : A.Nodup) (sub : A ⊆ V) (sid : IsCubeSidon A)
    (fr : FreeFor B A) (rows : Tests B E) (inside : ∀ T ∈ E, T ⊆ V)
    (price : ∀ C : List Nat, C.Nodup → C ⊆ V → IsCubeSidon C →
      ((V.filter (fun v => decide (v ∉ C))).map (load E)).sum + Q*C.length ≤ K + Q*opt V) :
    E.length + Q*A.length ≤ K + Q*opt V :=
  Nat.le_trans (Nat.add_le_add_right (covers fr rows inside) _) (price A nd sub sid)

/-- Fractional packing on W with explicit cost of reoptimization in V∖W. -/
theorem free_packing {A B V W : List Nat} {E : List (List Nat)} {Q : Nat}
    (nd : A.Nodup) (sub : A ⊆ V) (sid : IsCubeSidon A)
    (fr : FreeFor B A) (rows : Tests B E) (inside : ∀ T ∈ E, T ⊆ W)
    (cap : ∀ v ∈ W, load E v ≤ Q) :
    E.length + Q*A.length ≤ Q*(W.length + opt (V.filter (fun v => decide (v ∉ W)))) := by
  let D := W.filter (fun v => decide (v ∉ A))
  let C := A.filter (fun v => decide (v ∉ W))
  let U := V.filter (fun v => decide (v ∉ W))
  have h : E.length ≤ Q*D.length := by
    have u := RoughFrequency.mass_mono (L := D) (f := load E) (g := fun _ => Q)
      (fun v hv => cap v (List.mem_filter.mp hv).1)
    rw [RoughFrequency.mass_const,Nat.mul_comm] at u
    exact Nat.le_trans (covers fr rows inside) u
  have b : C.length ≤ opt U := by
    refine (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 C (nd.sublist List.filter_sublist)
      ?_ (sid.subset (fun _ hx => (List.mem_filter.mp hx).1))
    exact fun _ hx => List.mem_filter.mpr ⟨sub (List.mem_filter.mp hx).1,(List.mem_filter.mp hx).2⟩
  let H := W.filter (fun v => !(decide (v ∉ A)))
  have inc : A ⊆ H ++ C := by
    intro x hx
    by_cases h : x ∈ W <;> simp [H,C,h,hx]
  have eq : H.length + D.length = W.length := split_filter (fun v => decide (v ∉ A)) W
  have g := nd.length_le_of_subset inc
  rw [List.length_append] at g
  refine Nat.le_trans (Nat.add_le_add_right h _) ?_
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  change _ ≤ W.length + opt U
  omega

/-- U is a set of outsiders priced at one. Pay individually for the
members of U still in the link, and optimize the complement separately. -/
noncomputable def quote (U : Nat → Prop) (A : List Nat) (p N : Nat) :=
  ((links p N A).filter (fun b => decide (U b))).length +
  opt (points (fun b => p ∣ b ∧ ¬ U b) N)

/-- Reoptimization on the complement is charged in full. -/
theorem quote_bound (U : Nat → Prop) (A : List Nat) (p N : Nat) :
    available A p N ≤ quote U A p N := by
  let V := links p N A
  let B := Classical.choose (cubeSidon_maximum V)
  obtain ⟨hd,hs,hc,_⟩ := Classical.choose_spec (cubeSidon_maximum V)
  let W := B.filter (fun b => !(decide (U b)))
  let T := B.filter (fun b => decide (U b))
  have sub : W ⊆ B := fun _ h => (List.mem_filter.mp h).1
  have inc : W ⊆ points (fun b => p ∣ b ∧ ¬ U b) N := by
    intro b hb
    obtain ⟨lo,hi,_,_,dv,_⟩ := Density.mem.mp (hs (sub hb))
    exact Density.mem.mpr ⟨lo,hi,dv,by simpa using (List.mem_filter.mp hb).2⟩
  have bw := (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _ (hd.sublist List.filter_sublist)
    inc (hc.subset sub)
  have st : T ⊆ V.filter (fun b => decide (U b)) := fun b h =>
    List.mem_filter.mpr ⟨hs (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
  have bt := (hd.sublist List.filter_sublist).length_le_of_subset st
  have all : B ⊆ T ++ W := by
    intro b h
    by_cases u : U b <;> simp [T,W,u,h]
  have sz := hd.length_le_of_subset all
  rw [List.length_append] at sz
  exact Nat.le_trans sz (Nat.add_le_add bt bw)

theorem simultaneous_quotes (N : Nat) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ points (SmallFactors N.sqrt) N ∧ IsCubeSidon A ∧
      ∀ U : Nat → Prop, full N.sqrt N + paid capacity N N.sqrt N ≤
        A.length + paid (quote U A) N N.sqrt N + G N := by
  have le : N.sqrt ≤ N := by
    by_cases h : 0 < N.sqrt
    · exact Nat.le_trans (Nat.le_mul_of_pos_left _ h) (Nat.sqrt_le _)
    · omega
  obtain ⟨A,hd,hs,hc,bd⟩ := common_links (Nat.lt_succ_sqrt N) le
  refine ⟨A,hd,hs,hc,fun U => ?_⟩
  exact Nat.le_trans bd (Nat.add_le_add_right
    (Nat.add_le_add_left (RoughFrequency.mass_mono (fun p _ => quote_bound U A p N)) _) _)

/-- Test as many price sets as desired, with repetitions for rational
weights. A single old list has to pass all tests. -/
theorem price_certificate {N t : Nat} (W : List (Nat → Prop))
    (h : ∀ A : List Nat, A.Nodup → A ⊆ points (SmallFactors N.sqrt) N → IsCubeSidon A →
      W.length*A.length + (W.map (fun U => paid (quote U A) N N.sqrt N)).sum + t ≤
      W.length*(full N.sqrt N + paid capacity N N.sqrt N)) :
    t ≤ W.length*G N := by
  obtain ⟨A,hd,hs,hc,bd⟩ := simultaneous_quotes N
  have add (L : List (Nat → Prop)) :
      L.length*(full N.sqrt N + paid capacity N N.sqrt N) ≤
        L.length*A.length + (L.map (fun U => paid (quote U A) N N.sqrt N)).sum + L.length*G N := by
    induction L with
    | nil => simp
    | cons U L ih =>
      have := bd U
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
      omega
  have := add W
  have := h A hd hs hc
  omega

namespace Exchange27

def V := [1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,25,27]
def A := [1,2,3,4,5,6,8,10,12,15,16,18,20,25,27]
def C := [1,3,4,5,6,8,10,12,15,16,18,20,24,25,27]
def B := [7,11,13,14,17,19,21,22,23,26]

private def smallPrime (p : Nat) := 1 < p ∧ ∀ d, d < 28 → d ∣ p → d = 1 ∨ d = p

private instance (p : Nat) : Decidable (smallPrime p) := by unfold smallPrime; infer_instance

private theorem pr {p : Nat} (h : p ≤ 27) : smallPrime p ↔ Prime p := by
  constructor
  · intro hp
    exact ⟨hp.1,fun d dv => hp.2 d (by have := Nat.le_of_dvd (by have := hp.1; omega) dv; omega) dv⟩
  · exact fun hp => ⟨hp.1,fun d _ => hp.2 d⟩

theorem smooth (x : Nat) : x ∈ V ↔ x ∈ points (SmallFactors 5) 27 := by
  have v : ∀ a ∈ V, 0 < a ∧ a ≤ 27 := by decide
  have e : ∀ a, a < 28 → (a ∈ V ↔ 0 < a ∧
      ∀ p, p < 28 → smallPrime p → p ∣ a → p ≤ 5) := by decide +kernel
  rw [Density.mem]
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := v x h
    refine ⟨lo,hi,fun p hp dv => ?_⟩
    have := Nat.le_of_dvd lo dv
    exact ((e x (by omega)).mp h).2 p (by omega) ((pr (by omega)).mpr hp) dv
  · rintro ⟨lo,hi,h⟩
    exact (e x (by omega)).mpr ⟨lo,fun p hp t dv => h p ((pr (by omega)).mp t) dv⟩

theorem outsiders (x : Nat) : x ∈ B ↔ 0 < x ∧ x ≤ 27 ∧ ¬ SmallFactors 5 x := by
  have b : ∀ a ∈ B, 0 < a ∧ a ≤ 27 := by decide
  have e : ∀ a, a < 28 → (a ∈ B ↔ 0 < a ∧ a ∉ V) := by decide
  have h := smooth x
  rw [Density.mem] at h
  by_cases le : x ≤ 27
  · rw [e x (by omega)]
    grind
  · exact iff_of_false (fun hx => le (b x hx).2) (fun hx => le hx.2.1)

theorem maximum : opt V = 15 := by
  obtain ⟨hd,hs,hc,maxi⟩ := Classical.choose_spec (cubeSidon_maximum V)
  let L := Classical.choose (cubeSidon_maximum V)
  have size := maxi A (by decide) (by decide) (SortCheck.sidon_of_check 12
    (by decide +kernel : SortCheck.incr A 0 = true) (by decide +kernel))
  obtain ⟨x,hx,nx⟩ := hc.omit_1729 1 (by decide)
  obtain ⟨y,hy,ny⟩ := hc.omit_1729 2 (by decide)
  have n : (x::y::L).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨ny,hd⟩⟩
    simp only [List.mem_cons,not_or]
    exact ⟨by omega,nx⟩
  have s : x::y::L ⊆ V := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · simp [V]; omega
    rcases List.mem_cons.mp hz with rfl|hz
    · simp [V]; omega
    exact hs hz
  have up := n.length_le_of_subset s
  change 15 ≤ L.length at size
  change L.length+1+1 ≤ 17 at up
  change L.length = 15
  omega

def V25 := [1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27]

theorem union_sidon : IsCubeSidon (A ++ B) :=
  (show IsCubeSidon V25 from SortCheck.sidon_of_check 12
    (by decide +kernel : SortCheck.incr V25 0 = true) (by decide +kernel)).subset (by decide)

theorem different_maximizers :
    A.Nodup ∧ A ⊆ V ∧ C.Nodup ∧ C ⊆ V ∧
    A.length = opt V ∧ C.length = opt V ∧ IsCubeSidon A ∧ IsCubeSidon C ∧
    (∀ x ∈ B, IsCubeSidon (x::A)) ∧ 19 ∈ B ∧ ¬IsCubeSidon (19::C) := by
  rw [maximum]
  refine ⟨by decide,by decide,by decide,by decide,rfl,rfl,?_,?_,?_,by decide,?_⟩
  · exact SortCheck.sidon_of_check 12 (by decide +kernel : SortCheck.incr A 0 = true) (by decide +kernel)
  · exact SortCheck.sidon_of_check 12 (by decide +kernel : SortCheck.incr C 0 = true) (by decide +kernel)
  · intro x hx
    apply union_sidon.subset
    intro z hz
    exact List.mem_append.mpr ((List.mem_cons.mp hz).elim (fun e => Or.inr (e ▸ hx)) Or.inl)
  · intro h
    exact h.no_crossing (a := 10) (b := 27) (c := 19) (d := 24)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Exchange27

namespace Children

private theorem sum_mono {α : Type} {f g : α → Nat} {L : List α} (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

/-- Vertices of V individually admissible next to the old list A. -/
def adm (A V : List Nat) : List Nat := V.filter (fun b => decide (IsCubeSidon (b::A)))

private theorem count_cover (V0 : List Nat) (Vs : List (List Nat)) (L : List Nat)
    (cov : ∀ x ∈ L, x ∈ V0 ∨ ∃ V ∈ Vs, x ∈ V) :
    L.length ≤ (L.filter (fun x => decide (x ∈ V0))).length +
      (Vs.map (fun V => (L.filter (fun x => decide (x ∈ V))).length)).sum := by
  induction Vs generalizing L with
  | nil =>
    have : L.filter (fun x => decide (x ∈ V0)) = L := by
      apply List.filter_eq_self.mpr
      intro x hx
      rcases cov x hx with h|⟨V,hV,_⟩
      · simpa using h
      · simp at hV
    simp [this]
  | cons V Vs ih =>
    obtain ⟨L',hL'⟩ : ∃ L', L' = L.filter (fun x => !(decide (x ∈ V))) := ⟨_,rfl⟩
    have h' := ih L' (by
      intro x hx
      rw [hL'] at hx
      obtain ⟨m,n⟩ := List.mem_filter.mp hx
      rcases cov x m with h|⟨W,hW,hx⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hW with e|hW
        · have hv : x ∈ V := e ▸ hx
          simp [hv] at n
        · exact Or.inr ⟨W,hW,hx⟩)
    have sp : (L.filter (fun x => decide (x ∈ V))).length + L'.length = L.length := by
      have := split_filter (fun x => decide (x ∈ V)) L
      rw [hL']
      omega
    have s0 : (L'.filter (fun x => decide (x ∈ V0))).length ≤
        (L.filter (fun x => decide (x ∈ V0))).length :=
      hL' ▸ ((List.filter_sublist (p := fun x => !(decide (x ∈ V)))).filter _).length_le
    have s1 : (Vs.map (fun W => (L'.filter (fun x => decide (x ∈ W))).length)).sum ≤
        (Vs.map (fun W => (L.filter (fun x => decide (x ∈ W))).length)).sum := by
      apply sum_mono
      exact fun W _ => hL' ▸ ((List.filter_sublist (p := fun x => !(decide (x ∈ V)))).filter _).length_le
    rw [List.map_cons,List.sum_cons]
    omega

/-- Restriction of a joint optimum (the step before (220)). For an old
ground set V0 and arbitrary new layers Vs, some old Sidon A satisfies
opt (V0 ∪ ⋃ Vs) ≤ |A| + Σ_V opt (vertices of V admissible next to A).
No disjointness and no ignored mixed rows are needed: rows with two or
more new vertices only make the right side larger. -/
theorem restrict_layers (V0 : List Nat) (Vs : List (List Nat)) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ V0 ∧ IsCubeSidon A ∧
      opt (V0 ++ Vs.flatten) ≤ A.length + (Vs.map (fun V => opt (adm A V))).sum := by
  obtain ⟨C,nd,sub,sid,he⟩ := attain (V0 ++ Vs.flatten)
  let A := C.filter (fun x => decide (x ∈ V0))
  have ndA : A.Nodup := nd.filter _
  have subA : A ⊆ C := (List.filter_sublist).subset
  refine ⟨A,ndA,fun x hx => by simpa using (List.mem_filter.mp hx).2,sid.subset subA,?_⟩
  rw [← he]
  have cov : ∀ x ∈ C, x ∈ V0 ∨ ∃ V ∈ Vs, x ∈ V := by
    intro x hx
    rcases List.mem_append.mp (sub hx) with h|h
    · exact Or.inl h
    · exact Or.inr (List.mem_flatten.mp h)
  refine Nat.le_trans (count_cover V0 Vs C cov) (Nat.add_le_add_left ?_ _)
  apply sum_mono
  intro V _
  apply bound (nd.filter _)
  · intro b hb
    obtain ⟨m,n⟩ := List.mem_filter.mp hb
    refine List.mem_filter.mpr ⟨by simpa using n,decide_eq_true ?_⟩
    apply sid.subset
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact m
    · exact subA hx
  · exact sid.subset (List.filter_sublist).subset

/-- Abstract form of T_m - U_m ≥ Σ a_y in (220): any uniform lower bound
`a` on old shortfall plus aggregate link shortfall (over ALL old Sidon A,
i.e. after reoptimization) is a lower bound on the separate-minus-joint loss. -/
theorem loss_of_links (V0 : List Nat) (Vs : List (List Nat)) (a : Nat)
    (h : ∀ A : List Nat, A.Nodup → A ⊆ V0 → IsCubeSidon A →
      a + A.length + (Vs.map (fun V => opt (adm A V))).sum ≤
        opt V0 + (Vs.map opt).sum) :
    a + opt (V0 ++ Vs.flatten) ≤ opt V0 + (Vs.map opt).sum := by
  obtain ⟨A,nd,sub,sid,le⟩ := restrict_layers V0 Vs
  have := h A nd sub sid
  omega

/-- Sanity: a uniform link bound is achievable, i.e. the loss is never negative. -/
theorem subadditive (V0 : List Nat) (Vs : List (List Nat)) :
    opt (V0 ++ Vs.flatten) ≤ opt V0 + (Vs.map opt).sum := by
  suffices 0 + opt (V0 ++ Vs.flatten) ≤ opt V0 + (Vs.map opt).sum by omega
  apply loss_of_links V0 Vs 0
  intro A nd sub sid
  have h1 : A.length ≤ opt V0 := bound nd sub sid
  have h2 : (Vs.map (fun V => opt (adm A V))).sum ≤ (Vs.map opt).sum :=
    sum_mono (fun V _ => mono (List.filter_sublist).subset)
  omega

/-! ## Round 57. Simultaneous restriction at two arbitrary prime cutoffs -/

variable {y z N X d : Nat}

/-- All child indices, including 1, prime powers and products. -/
noncomputable def tags (y z X : Nat) :=
  points (fun d => RoughPart y d ∧ SmallFactors z d) X

/-- Separate capacity of all children in one parent. -/
noncomputable def separate (y z X : Nat) :=
  ((tags y z X).map (fun d => full y (X/d))).sum

private theorem indices (h : y ≤ z) (N : Nat) :
    ((points (RoughPart z) N).flatMap (fun D =>
      (tags y z (N/D)).map (D * ·))).Perm (points (RoughPart y) N) := by
  let L D := (tags y z (N/D)).map (D * ·)
  have nd (A : List Nat) (ha : A.Nodup) (sub : A ⊆ points (RoughPart z) N) :
      (A.flatMap L).Nodup := by
    induction A with
    | nil => simp
    | cons D A ih =>
      have ⟨no,ha⟩ := List.nodup_cons.mp ha
      have ⟨pos,_,rough⟩ := Density.mem.mp (sub (.head _))
      have tl : A ⊆ points (RoughPart z) N := fun _ hx => sub (.tail _ hx)
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨scale_nodup (nodup _ _) pos,ih ha tl,?_⟩
      rintro x hx _ hx' rfl
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
      obtain ⟨E,he,hx⟩ := List.mem_flatMap.mp hx'
      obtain ⟨e,he',eq⟩ := List.mem_map.mp hx
      obtain ⟨pe,_,re⟩ := Density.mem.mp (tl he)
      have := FiniteSlices.unique pe pos re rough (Density.mem.mp he').2.2.2
        (Density.mem.mp hd).2.2.2 eq
      exact no (this ▸ he)
  apply (List.perm_ext_iff_of_nodup (nd _ (nodup _ _) (fun _ hx => hx)) (nodup _ _)).mpr
  intro x
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨D,hD,hx⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pD,_,rD⟩ := Density.mem.mp hD
    obtain ⟨pd,le,rd,_⟩ := Density.mem.mp hd
    refine Density.mem.mpr ⟨Nat.mul_pos pD pd,?_,fun q hq dv => ?_⟩
    · rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pD).mp le
    · exact (hq.split dv).elim (fun a => Nat.lt_of_le_of_lt h (rD _ hq a)) (rd _ hq)
  · intro hx
    obtain ⟨px,le,rx⟩ := Density.mem.mp hx
    obtain ⟨D,d,rfl,rD,sd⟩ := FiniteSlices.split z px
    have pD := Nat.pos_of_mul_pos_right px
    have pd := Nat.pos_of_mul_pos_left px
    exact ⟨D,Density.mem.mpr ⟨pD,Nat.le_trans (Nat.le_mul_of_pos_right _ pd) le,rD⟩,
      List.mem_map.mpr ⟨d,Density.mem.mpr ⟨pd,(Nat.le_div_iff_mul_le pD).mpr
        (by rwa [Nat.mul_comm]),fun _ hq dv => rx _ hq (Nat.dvd_trans dv
        (Nat.dvd_mul_left _ _)),sd⟩,rfl⟩⟩

/-- Regroup the y-rough sum by the full part supported on primes above z. -/
theorem regroup (h : y ≤ z) (N : Nat) :
    RoughSums.total z (separate y z) N = relaxed y N := by
  unfold relaxed RoughSums.total
  rw [← ((indices h N).map (fun d => full y (N/d))).sum_nat]
  generalize points (RoughPart z) N = A
  induction A with
  | nil => rfl
  | cons D A ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    simp only [separate,List.map_map,Function.comp_def,Nat.div_div_eq_div_mul]

noncomputable def layer (y X d : Nat) :=
  (points (SmallFactors y) (X/d)).map (d * ·)

/-- Dilation of an entire layer preserves the optimum in both directions. -/
theorem opt_layer (hd : 0 < d) (y X : Nat) :
    opt (layer y X d) = full y (X/d) := by
  let V := points (SmallFactors y) (X/d)
  apply Nat.le_antisymm
  · obtain ⟨A,nd,sub,sid,eq⟩ := attain (layer y X d)
    have pre (x) (hx : x ∈ A) : x/d ∈ V ∧ d*(x/d) = x := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (sub hx)
      rw [Nat.mul_div_cancel_left _ hd]
      exact ⟨hu,rfl⟩
    have rg : InRange X A := by
      refine ⟨nd,fun x hx => ?_⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (sub hx)
      obtain ⟨l,r,_⟩ := Density.mem.mp hu
      exact ⟨Nat.mul_pos hd l,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp r⟩
    obtain ⟨B,hb,hc,len,back⟩ := slice_with_map hd rg sid
    have all : DivisorSampling.multiples A d = A :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true ⟨_,(pre x hx).2.symm⟩
    rw [all,eq] at len
    rw [← len]
    apply bound hb.1 _ hc
    intro x hx
    simpa only [Nat.mul_div_cancel_left _ hd] using (pre _ (back x hx)).1
  · obtain ⟨A,nd,sub,sid,eq⟩ := attain V
    change opt V ≤ _
    rw [← eq,← List.length_map (f := (d * ·)) (as := A)]
    refine bound (scale_nodup nd hd) (List.map_subset _ sub) ?_
    intro a ha b hb c hc e he hab hce cub
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    simp only [Nat.mul_pow,← Nat.mul_add] at cub
    obtain ⟨rfl,rfl⟩ := sid _ hi _ hj _ hk _ hl (Nat.le_of_mul_le_mul_left hab hd)
      (Nat.le_of_mul_le_mul_left hce hd) (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hd) cub)
    exact ⟨rfl,rfl⟩

/-- The uniform lower bound over *all* old choices is itself attained. -/
noncomputable def fee (V : List Nat) (Vs : List (List Nat)) (A : List Nat) :=
  opt V + (Vs.map opt).sum - (A.length + (Vs.map (fun W => opt (adm A W))).sum)

def OldChoice (V A : List Nat) := A.Nodup ∧ A ⊆ V ∧ IsCubeSidon A

private theorem minimum_fee (V : List Nat) (Vs : List (List Nat)) :
    ∃ a, (∃ A, OldChoice V A ∧ fee V Vs A = a) ∧
      ∀ b, (∃ A, OldChoice V A ∧ fee V Vs A = b) → a ≤ b := by
  apply Divisors.least
  exact ⟨_,[],⟨by simp,by simp,by simp [IsCubeSidon]⟩,rfl⟩

noncomputable def charge (V : List Nat) (Vs : List (List Nat)) :=
  Classical.choose (minimum_fee V Vs)

theorem charge_spec (V : List Nat) (Vs : List (List Nat)) :
    (∃ A, OldChoice V A ∧ fee V Vs A = charge V Vs) ∧
    ∀ A, OldChoice V A → charge V Vs ≤ fee V Vs A := by
  have h := Classical.choose_spec (minimum_fee V Vs)
  exact ⟨h.1,fun A ha => h.2 _ ⟨A,ha,rfl⟩⟩

theorem charge_bound (V : List Nat) (Vs : List (List Nat)) :
    charge V Vs + opt (V ++ Vs.flatten) ≤ opt V + (Vs.map opt).sum := by
  apply loss_of_links
  intro A nd sub sid
  have b := (charge_spec V Vs).2 A ⟨nd,sub,sid⟩
  have o := bound nd sub sid
  have l : (Vs.map (fun W => opt (adm A W))).sum ≤ (Vs.map opt).sum :=
    sum_mono (fun _ _ => mono (List.filter_sublist).subset)
  unfold fee at b
  omega

noncomputable def pick (P : Nat → Prop) (d : Nat) := decide (d ≠ 1 ∧ P d)

/-- Use P = Prime in (220). Other choices can test higher valuations and
products as well, still charging each child just once. -/
noncomputable def chosen (P : Nat → Prop) (y z X : Nat) :=
  ((tags y z X).filter (pick P)).map (layer y X)

noncomputable def linkLoss (P : Nat → Prop) (y z X : Nat) :=
  charge (points (SmallFactors y) X) (chosen P y z X)

noncomputable def blockLoss (y z X : Nat) := separate y z X - full z X

private theorem layer_partition (P : Nat → Prop) (y z : Nat) (hx : 0 < X) :
    (tags y z X).Perm (1 :: ((tags y z X).filter (pick P) ++
      (tags y z X).filter (pick (fun d => ¬ P d)))) := by
  have test (Q : Nat → Prop) (d : Nat) : pick Q d = true ↔ d ≠ 1 ∧ Q d := by simp [pick]
  have one : 1 ∈ tags y z X := by
    have nd (p) (hp : Prime p) (dv : p ∣ 1) : False :=
      Nat.not_le_of_lt hp.1 (Nat.le_of_dvd Nat.zero_lt_one dv)
    exact Density.mem.mpr ⟨by decide,hx,fun p hp dv => (nd p hp dv).elim,
      fun p hp dv => (nd p hp dv).elim⟩
  have nd : (tags y z X).Nodup := nodup _ _
  apply (List.perm_ext_iff_of_nodup nd ?_).mpr
  · intro x
    simp only [List.mem_cons,List.mem_append,List.mem_filter,test]
    by_cases h : x = 1 <;> by_cases b : P x <;> simp [h,b,one]
  · refine List.nodup_cons.mpr ⟨by simp [test],List.nodup_append.mpr ⟨nd.filter _,nd.filter _,?_⟩⟩
    rintro a ha _ hb rfl
    exact ((test _ _).mp (List.mem_filter.mp hb).2).2
      ((test _ _).mp (List.mem_filter.mp ha).2).2

/-- Single-parent comparison, without a restriction on X or the number
of primes of (y,z] dividing a vertex. -/
theorem parent (P : Nat → Prop) (y z X : Nat) :
    linkLoss P y z X + full z X ≤ separate y z X := by
  by_cases hx : 0 < X
  · let V := points (SmallFactors y) X
    let B := chosen P y z X
    let C := chosen (fun d => ¬P d) y z X
    have eq : separate y z X = opt V + ((B.map opt).sum + (C.map opt).sum) := by
      unfold separate
      rw [List.map_congr_left (g := fun d => opt (layer y X d)) (by
        intro d hd; exact (opt_layer (Density.mem.mp hd).1 y X).symm),
        ((layer_partition P y z hx).map (fun d => opt (layer y X d))).sum_nat]
      simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,
        opt_layer Nat.zero_lt_one,Nat.div_one,B,C,chosen,List.map_map,Function.comp_def]
      rfl
    have cov : points (SmallFactors z) X ⊆ V ++ B.flatten ++ C.flatten := by
      intro x h
      obtain ⟨px,le,sm⟩ := Density.mem.mp h
      obtain ⟨d,u,rfl,rd,su⟩ := FiniteSlices.split y px
      have pd := Nat.pos_of_mul_pos_right px
      have pu := Nat.pos_of_mul_pos_left px
      have hd : d ∈ tags y z X := Density.mem.mpr ⟨pd,
        Nat.le_trans (Nat.le_mul_of_pos_right _ pu) le,rd,fun q hq dv =>
          sm q hq (Nat.dvd_trans dv (Nat.dvd_mul_right _ _))⟩
      rw [List.mem_append,List.mem_append]
      by_cases e : d = 1
      · subst d
        rw [Nat.one_mul] at le ⊢
        exact Or.inl (Or.inl (Density.mem.mpr ⟨pu,le,su⟩))
      have incl (Q : Nat → Prop) (hq : Q d) : d*u ∈ (chosen Q y z X).flatten :=
        List.mem_flatten.mpr ⟨layer y X d,List.mem_map.mpr ⟨d,
          List.mem_filter.mpr ⟨hd,decide_eq_true ⟨e,hq⟩⟩,rfl⟩,
          List.mem_map.mpr ⟨u,Density.mem.mpr ⟨pu,(Nat.le_div_iff_mul_le pd).mpr
            (by rwa [Nat.mul_comm]),su⟩,rfl⟩⟩
      exact (Classical.em (P d)).elim (fun h => Or.inl (Or.inr (incl P h)))
        (fun h => Or.inr (incl (fun d => ¬P d) h))
    have cap : full z X ≤ opt (V ++ B.flatten) + (C.map opt).sum :=
      Nat.le_trans (mono cov) (subadditive _ _)
    change charge V B + full z X ≤ _
    rw [eq]
    have := charge_bound V B
    omega
  · have zero : X = 0 := by omega
    subst X
    have b := charge_bound (points (SmallFactors y) 0) (chosen P y z 0)
    have h : opt [] = 0 := by
      obtain ⟨A,nd,sub,_,eq⟩ := attain []
      rw [← eq]
      exact Nat.eq_zero_of_le_zero (nd.length_le_of_subset sub)
    simp [linkLoss,full,separate,chosen,tags,points,h] at b ⊢
    exact b

theorem exact_block (y z X : Nat) :
    full z X + blockLoss y z X = separate y z X :=
  Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_left _ _) (parent Prime y z X))

theorem link_le (P : Nat → Prop) (y z X : Nat) :
    linkLoss P y z X ≤ blockLoss y z X := by
  have := parent P y z X
  have := exact_block y z X
  omega

/-- This is (220)'s restriction step for ANY retained list of parents,
in particular when filtering by N/D ≤ W. -/
theorem retained (P : Nat → Prop) (y z N : Nat) (D : List Nat) :
    RoughFrequency.mass (fun d => linkLoss P y z (N/d)) D +
      RoughFrequency.mass (fun d => full z (N/d)) D ≤
      RoughFrequency.mass (fun d => separate y z (N/d)) D := by
  rw [← RoughFrequency.mass_add]
  exact RoughFrequency.mass_mono fun d _ => parent P y z (N/d)

theorem exact_paid (h : y ≤ z) (N : Nat) :
    RoughSums.total z (blockLoss y z) N = paid lossAt N y z := by
  apply Nat.add_left_cancel (n := relaxed z N)
  rw [ledger h,← regroup h N]
  unfold relaxed
  rw [← RoughSums.add]
  exact congrArg (fun F => RoughSums.total z F N) (funext (exact_block y z))

theorem links_paid (P : Nat → Prop) (h : y ≤ z) (N : Nat) :
    RoughSums.total z (linkLoss P y z) N ≤ paid lossAt N y z := by
  rw [← exact_paid h]
  exact RoughSums.mono (link_le P y z) _ _

open RoughFrequency

private theorem masked (N y z K : Nat) (hz : z ≤ K) :
    paid lossAt N y z =
    RoughFrequency.mass (fun p => if y < p ∧ p ≤ z then lossAt p N else 0)
      (points (fun p => Prime p ∧ 0 < p) K) := by
  have perm : (points (fun p => Prime p ∧ y < p) z).Perm
      ((points (fun p => Prime p ∧ 0 < p) K).filter (fun p => decide (y < p ∧ p ≤ z))) := by
    apply (List.perm_ext_iff_of_nodup (nodup _ _) ((nodup _ _).filter _)).mpr
    intro p
    simp only [List.mem_filter,Density.mem,decide_eq_true_eq]
    grind
  unfold paid RoughFrequency.mass
  rw [(perm.map (fun p => lossAt p N)).sum_nat]
  generalize points _ K = A
  induction A with
  | nil => rfl
  | cons p A ih =>
    by_cases h : y < p ∧ p ≤ z <;> simp only [List.filter_cons,decide_eq_true_eq,
      h,and_self,ite_true,ite_false,List.map_cons,List.sum_cons,ih,Nat.zero_add]

/-- A finite family of cutoff intervals (l i, r i], with multiplicities c i.
No prime may be used more than R times. -/
def Budget (I : List Nat) (l r c : Nat → Nat) (K R : Nat) :=
  (∀ i ∈ I, l i ≤ r i ∧ r i ≤ K) ∧
  ∀ p, Prime p → p ≤ K →
    RoughFrequency.mass (fun i => if l i < p ∧ p ≤ r i then c i else 0) I ≤ R

theorem paid_budget {I : List Nat} {l r c : Nat → Nat} {K R : Nat}
    (b : Budget I l r c K R) (N : Nat) :
    RoughFrequency.mass (fun i => c i * paid lossAt N (l i) (r i)) I ≤ R*N := by
  let L := points (fun p => Prime p ∧ 0 < p) K
  let F (i p : Nat) := (if l i < p ∧ p ≤ r i then c i else 0) * lossAt p N
  have e (i) (hi : i ∈ I) : c i * paid lossAt N (l i) (r i) =
      RoughFrequency.mass (F i) L := by
    rw [masked N _ _ K (b.1 i hi).2,← mass_mul]
    unfold F L
    apply congrArg (fun f => RoughFrequency.mass f _)
    funext p
    split <;> simp
  have h : RoughFrequency.mass (fun i => c i * paid lossAt N (l i) (r i)) I =
      RoughFrequency.mass (fun i => RoughFrequency.mass (F i) L) I :=
    congrArg List.sum (List.map_congr_left e)
  rw [h,transpose]
  have le : paid lossAt N 0 K ≤ N := by
    have := ledger (Nat.zero_le K) N
    rw [trivial_cut] at this
    omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left R le)
  change _ ≤ R * RoughFrequency.mass (fun p => lossAt p N) L
  rw [← mass_mul]
  apply mass_mono
  intro p hp
  obtain ⟨_,u,pr,_⟩ := Density.mem.mp hp
  unfold F
  simp only [Nat.mul_comm _ (lossAt p N),mass_mul]
  exact Nat.mul_le_mul_left _ (b.2 p pr u)

/-- Finite series bound for overlapping blocks, with arbitrary heights
and integer weights over a common denominator Q. The cost hypothesis
can also be verified with linkLoss by link_le. -/
theorem block_series {I : List Nat} {l r c : Nat → Nat} {K R : Nat}
    (b : Budget I l r c K R) (Q : Nat) (w : Nat → Nat → Nat)
    (cost : ∀ i ∈ I, ∀ x, 0 < x → x ≤ K →
      ((r i).log2+1)*(x*(x+1))*w i x ≤ Q*blockLoss (l i) (r i) x) :
    RoughFrequency.mass (fun i => c i * RoughFrequency.mass (w i) (List.range' 1 K)) I ≤
      1026*Q*R := by
  obtain ⟨N,pn,_,h⟩ := ready K
  apply Nat.le_of_mul_le_mul_left _ pn
  rw [← mass_mul]
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_left (1026*Q) (paid_budget b N))
    (Nat.le_of_eq (by grind)))
  rw [← mass_mul]
  apply mass_mono
  intro i hi
  obtain ⟨lr,rk⟩ := b.1 i hi
  have le := local_bound (L := List.range' 1 K) (Q := Q) h rk List.nodup_range'
    (fun x hx => by have := List.mem_range'_1.mp hx; omega) (blockLoss (l i) (r i))
    (w i) (fun x hx => by have := List.mem_range'_1.mp hx; exact cost i hi x (by omega) (by omega))
  rw [exact_paid lr] at le
  rw [Nat.mul_left_comm,Nat.mul_left_comm (1026*Q)]
  exact Nat.mul_le_mul_left _ le

/-! Increasing the parent height can *decrease* the link loss. Both
directions of the unit bound survive the minimum over old choices. -/

private noncomputable def offers (P : Nat → Prop) (y z X : Nat) (A : List Nat) :=
  ((chosen P y z X).map (fun V => opt (adm A V))).sum

private theorem offers_step (P : Nat → Prop) (y z X : Nat) (A : List Nat) :
    offers P y z X A ≤ offers P y z (X+1) A ∧
    offers P y z (X+1) A ≤ offers P y z X A + (if SmallFactors y (X+1) then 0 else 1) := by
  let L := (tags y z (X+1)).filter (pick P)
  let f (n d : Nat) := opt (adm A (layer y n d))
  have before : offers P y z X A = (L.map (f X)).sum := by
    have zero : f X (X+1) = 0 := by
      have empty : adm A (layer y X (X+1)) = [] := by
        simp [adm,layer,Nat.div_eq_of_lt (Nat.lt_succ_self _),points]
      obtain ⟨B,nd,sub,_,eq⟩ := attain (adm A (layer y X (X+1)))
      unfold f
      rw [← eq]
      rw [empty] at sub
      exact Nat.eq_zero_of_le_zero (nd.length_le_of_subset sub)
    simp only [offers,chosen,L,tags,points,List.range'_1_concat,List.filter_append,
      List.map_append,List.map_map,Function.comp_def,List.sum_append,Nat.add_comm 1 X]
    unfold f at zero ⊢
    simp only [List.filter_cons,List.filter_nil]
    split
    · simp only [List.filter_cons,List.filter_nil]
      split <;> simp [zero]
    · simp
  have after : offers P y z (X+1) A = (L.map (f (X+1))).sum := by
    simp only [offers,chosen,L,List.map_map,Function.comp_def,f]
  have info {d} (hd : d ∈ L) : 0 < d ∧ RoughPart y d ∧ d ≠ 1 := by
    obtain ⟨m,t⟩ := List.mem_filter.mp hd
    have ⟨p,_,r,_⟩ := Density.mem.mp m
    have h : d ≠ 1 ∧ P d := by simpa [pick] using t
    exact ⟨p,r,h.1⟩
  have grow (d) : adm A (layer y X d) ⊆ adm A (layer y (X+1) d) := by
    intro x h
    obtain ⟨m,t⟩ := List.mem_filter.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,le,s⟩ := Density.mem.mp hu
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,Density.mem.mpr
      ⟨p,Nat.le_trans le (Nat.div_le_div_right (Nat.le_succ X)),s⟩,rfl⟩,t⟩
  have shrink (d) (hd : d ∈ L) {x} (hx : x ∈ adm A (layer y (X+1) d)) (ne : x ≠ X+1) :
      x ∈ adm A (layer y X d) := by
    obtain ⟨m,t⟩ := List.mem_filter.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,le,s⟩ := Density.mem.mp hu
    have pd := (info hd).1
    have v := (Nat.le_div_iff_mul_le pd).mp le
    rw [Nat.mul_comm] at v
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,Density.mem.mpr
      ⟨p,(Nat.le_div_iff_mul_le pd).mpr (by rw [Nat.mul_comm]; omega),s⟩,rfl⟩,t⟩
  let new (d) := X+1 ∈ adm A (layer y (X+1) d)
  have no (d) (hd : d ∈ L) (miss : ¬new d) : f (X+1) d ≤ f X d := by
    apply mono
    exact fun x hx => shrink d hd hx (fun e => miss (by subst x; exact hx))
  have witness (d) (h : new d) : ∃ u, SmallFactors y u ∧ d*u = X+1 := by
    obtain ⟨u,hu,e⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact ⟨u,(Density.mem.mp hu).2.2,e⟩
  rw [before,after]
  refine ⟨sum_le (fun d _ => mono (grow d)),?_⟩
  split
  · rename_i sm
    rw [Nat.add_zero]
    apply sum_le
    intro d hd
    apply no d hd
    intro h
    obtain ⟨u,s,e⟩ := witness d h
    obtain ⟨p,r,ne⟩ := info hd
    apply ne
    exact FiniteSlices.unique p Nat.zero_lt_one r (fun q hq dv => by
      have := Nat.le_of_dvd Nat.zero_lt_one dv; have := hq.1; omega) s sm (by simpa using e)
  · apply sum_one (P := new) ((nodup _ _).filter _) _ no
    · intro a ha b hb ea eb
      obtain ⟨u,su,eu⟩ := witness a ea
      obtain ⟨v,sv,ev⟩ := witness b eb
      exact FiniteSlices.unique (info ha).1 (info hb).1 (info ha).2.1 (info hb).2.1
        su sv (eu.trans ev.symm)
    · intro d hd
      obtain ⟨B,nd,sub,sid,eq⟩ := attain (adm A (layer y (X+1) d))
      have le : (B.erase (X+1)).length ≤ f X d := by
        apply bound (nd.erase _) _ (sid.subset List.erase_subset)
        intro x hx
        have ⟨ne,m⟩ := (List.Nodup.mem_erase_iff nd).mp hx
        exact shrink d hd (sub m) ne
      change B.length = f (X+1) d at eq
      by_cases m : X+1 ∈ B
      · have := List.length_erase_of_mem m; omega
      · rw [List.erase_of_not_mem m] at le
        omega

private theorem offers_anti (P : Nat → Prop) (y z X : Nat) {A B : List Nat} (hs : B ⊆ A) :
    offers P y z X A ≤ offers P y z X B := by
  apply sum_mono
  intro V _
  apply mono
  intro x hx
  obtain ⟨m,s⟩ := List.mem_filter.mp hx
  have sid : IsCubeSidon (x::A) := of_decide_eq_true s
  exact List.mem_filter.mpr ⟨m,decide_eq_true (sid.subset (List.cons_subset_cons _ hs))⟩

private theorem offers_nil (P : Nat → Prop) (y z X : Nat) :
    offers P y z X [] = ((chosen P y z X).map opt).sum := by
  have e (V : List Nat) : adm [] V = V := by
    apply List.filter_eq_self.mpr
    intro x _
    exact decide_eq_true (by simp [IsCubeSidon])
  simp only [offers,e]

theorem link_succ (P : Nat → Prop) (y z X : Nat) :
    linkLoss P y z (X+1) ≤ linkLoss P y z X + 1 ∧
    linkLoss P y z X ≤ linkLoss P y z (X+1) + 1 := by
  let V (x) := points (SmallFactors y) x
  let t (x) := opt (V x) + offers P y z x []
  have sub : V X ⊆ V (X+1) := by
    intro x h
    obtain ⟨p,l,s⟩ := Density.mem.mp h
    exact Density.mem.mpr ⟨p,by omega,s⟩
  have lo : t X ≤ t (X+1) := Nat.add_le_add (mono sub) (offers_step P y z X []).1
  have hi : t (X+1) ≤ t X + 1 := by
    have a : opt (V (X+1)) ≤ opt (V X) + (if SmallFactors y (X+1) then 1 else 0) :=
      opt_succ _ _
    have b := (offers_step P y z X []).2
    unfold t
    split at b <;> rename_i h <;> simp only [h,ite_true,ite_false] at a <;> omega
  have fe (x) (A : List Nat) : fee (V x) (chosen P y z x) A =
      t x - (A.length + offers P y z x A) := by
    unfold t
    rw [offers_nil]
    rfl
  constructor
  · obtain ⟨A,⟨nd,inV,sid⟩,eq⟩ := (charge_spec (V X) (chosen P y z X)).1
    have le := (charge_spec (V (X+1)) (chosen P y z (X+1))).2 A
      ⟨nd,fun _ h => sub (inV h),sid⟩
    rw [fe] at eq le
    have := (offers_step P y z X A).1
    change charge (V (X+1)) _ ≤ charge (V X) _ + 1
    omega
  · obtain ⟨A,⟨nd,inV,sid⟩,eq⟩ := (charge_spec (V (X+1)) (chosen P y z (X+1))).1
    let B := A.erase (X+1)
    have old : B ⊆ V X := by
      intro x hx
      have ⟨ne,m⟩ := (List.Nodup.mem_erase_iff nd).mp hx
      have ⟨p,l,s⟩ := Density.mem.mp (inV m)
      exact Density.mem.mpr ⟨p,by omega,s⟩
    have le := (charge_spec (V X) (chosen P y z X)).2 B
      ⟨nd.erase _,old,sid.subset List.erase_subset⟩
    have anti : offers P y z X A ≤ offers P y z X B := offers_anti _ _ _ _ List.erase_subset
    have sz : A.length ≤ B.length + (if SmallFactors y (X+1) then 1 else 0) := by
      unfold B
      by_cases m : X+1 ∈ A
      · have := List.length_erase_of_mem m
        rw [ite_eq_left (Density.mem.mp (inV m)).2.2]
        omega
      · rw [List.erase_of_not_mem m]
        exact Nat.le_add_right _ _
    have b := (offers_step P y z X A).2
    rw [fe] at eq le
    change charge (V X) _ ≤ charge (V (X+1)) _ + 1
    split at b <;> rename_i h <;> simp only [h,ite_true,ite_false] at sz <;> omega

theorem link_lipschitz (P : Nat → Prop) (y z : Nat) {M N : Nat} (h : M ≤ N) :
    linkLoss P y z N ≤ linkLoss P y z M + (N-M) ∧
    linkLoss P y z M ≤ linkLoss P y z N + (N-M) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    have := link_succ P y z (M+k)
    rw [← Nat.add_assoc]
    omega

/-- Round 58. A unit-Lipschitz sequence with value at least s at X has
mass at least s(s+1)/2 on the s+1 heights from X upwards. -/
theorem window_up {G : Nat → Nat} (hG : ∀ n, G n ≤ G (n+1) + 1) :
    ∀ s X, s ≤ G X → s*(s+1) ≤ 2*mass G (List.range' X (s+1)) := by
  intro s
  induction s with
  | zero => intro X _; simp
  | succ s ih =>
    intro X h
    have := ih (X+1) (by have := hG X; omega)
    have e : mass G (List.range' X (s+1+1)) = G X + mass G (List.range' (X+1) (s+1)) := by
      simp [RoughFrequency.mass, List.range'_succ]
    rw [e]
    have : (s+1)*(s+1+1) = s*(s+1) + 2*(s+1) := by grind
    omega

/-- The mirror image: the s+1 heights ending at X+s. -/
theorem window_down {G : Nat → Nat} (hG : ∀ n, G (n+1) ≤ G n + 1) :
    ∀ s X, s ≤ G (X+s) → s*(s+1) ≤ 2*mass G (List.range' X (s+1)) := by
  intro s
  induction s with
  | zero => intro X _; simp
  | succ s ih =>
    intro X h
    have := ih X (by have := hG (X+s); rw [← Nat.add_assoc] at h; omega)
    have e : mass G (List.range' X (s+1+1)) = mass G (List.range' X (s+1)) + G (X+(s+1)) := by
      rw [List.range'_concat]; simp [RoughFrequency.mass]
    rw [e]
    have : (s+1)*(s+1+1) = s*(s+1) + 2*(s+1) := by grind
    omega

/-- Sparse certification (challenge 3 of Round 57): a single sampled loss
s at height X forces total loss at least s(s+1)/2 on [X, X+s] and, if
s ≤ X, also on [X-s, X], with the cutoffs and predicate fixed. -/
theorem link_window (P : Nat → Prop) (y z : Nat) {s X : Nat}
    (h : s ≤ linkLoss P y z X) :
    s*(s+1) ≤ 2*mass (linkLoss P y z) (List.range' X (s+1)) ∧
    (s ≤ X → s*(s+1) ≤ 2*mass (linkLoss P y z) (List.range' (X-s) (s+1))) := by
  refine ⟨window_up (fun n => (link_succ P y z n).2) s X h, fun hs => ?_⟩
  exact window_down (fun n => (link_succ P y z n).1) s (X-s)
    (by rw [Nat.sub_add_cancel hs]; exact h)

/-! Weighted samples at either endpoint of a window. We allow different
child predicates at every sample and bounded overlap in both variables. -/

/-- The factor on the left uses the largest denominator in the window.
A lower bound on the weights is required to infer their total mass. -/
theorem weighted_window {G w : Nat → Nat} {X s Q B : Nat}
    (area : s*(s+1) ≤ 2*mass G (List.range' X (s+1)))
    (hw : ∀ x ∈ List.range' X (s+1), Q*G x ≤ B*(x*(x+1))*w x) :
    Q*(s*(s+1)) ≤ 2*(B*((X+s)*(X+s+1)))*mass w (List.range' X (s+1)) := by
  have step : Q*mass G (List.range' X (s+1)) ≤
      B*((X+s)*(X+s+1))*mass w (List.range' X (s+1)) := by
    rw [← mass_mul,← mass_mul]
    apply mass_mono
    intro x hx
    have le : x ≤ X+s := by have := List.mem_range'_1.mp hx; omega
    exact Nat.le_trans (hw x hx) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul le (Nat.succ_le_succ le))))
  rw [Nat.mul_assoc 2]
  exact Nat.le_trans (Nat.mul_le_mul_left Q area)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ step)

/-- Sample at X or at X+s. The weights may also count all block losses,
using link_le. -/
theorem weighted_link_window (P : Nat → Prop) (y z : Nat) {X s Q B : Nat}
    {w : Nat → Nat} (h : s ≤ linkLoss P y z X ∨ s ≤ linkLoss P y z (X+s))
    (hw : ∀ x ∈ List.range' X (s+1), Q*linkLoss P y z x ≤ B*(x*(x+1))*w x) :
    Q*(s*(s+1)) ≤ 2*(B*((X+s)*(X+s+1)))*mass w (List.range' X (s+1)) := by
  refine weighted_window ?_ hw
  rcases h with h|h
  · exact (link_window P y z h).1
  · exact window_down (fun n => (link_succ P y z n).1) s X h

private theorem window_mask {X s K : Nat} (h : 0 < X) (u : X+s ≤ K)
    (w : Nat → Nat) :
    mass w (List.range' X (s+1)) =
      mass (fun x => if X ≤ x ∧ x ≤ X+s then w x else 0) (List.range' 1 K) := by
  let f (x : Nat) := if X ≤ x ∧ x ≤ X+s then w x else 0
  have parts : List.range' 1 K =
      List.range' 1 (X-1) ++ List.range' X (s+1) ++ List.range' (X+s+1) (K-(X+s)) := by
    have e : List.range' 1 (X-1) ++ List.range' X (s+1) = List.range' 1 (X+s) := by
      simpa only [Nat.one_mul,show 1+(X-1) = X by omega,
        show X-1+(s+1) = X+s by omega] using
        (List.range'_append (s := 1) (step := 1) (m := X-1) (n := s+1))
    rw [e]
    simpa only [Nat.one_mul,show 1+(X+s) = X+s+1 by omega,
      show X+s+(K-(X+s)) = K by omega] using
      (List.range'_append (s := 1) (step := 1) (m := X+s) (n := K-(X+s))).symm
  have left : mass f (List.range' 1 (X-1)) = 0 := by
    have a := mass_mono (L := List.range' 1 (X-1)) (f := f) (g := fun _ => 0)
      (by intro x hx; have := List.mem_range'_1.mp hx; unfold f; split <;> omega)
    rw [mass_const,Nat.mul_zero] at a
    exact Nat.eq_zero_of_le_zero a
  have right : mass f (List.range' (X+s+1) (K-(X+s))) = 0 := by
    have a := mass_mono (L := List.range' (X+s+1) (K-(X+s))) (f := f) (g := fun _ => 0)
      (by intro x hx; have := List.mem_range'_1.mp hx; unfold f; split <;> omega)
    rw [mass_const,Nat.mul_zero] at a
    exact Nat.eq_zero_of_le_zero a
  have mid : mass f (List.range' X (s+1)) = mass w (List.range' X (s+1)) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have := List.mem_range'_1.mp hx
    exact ite_eq_left (by omega)
  change _ = mass f _
  rw [parts]
  unfold RoughFrequency.mass at *
  rw [List.map_append,List.map_append,List.sum_append,List.sum_append,left,mid,right,
    Nat.zero_add]
  omega

/-- At most H samples charge a given height, with repetitions counted. -/
def WindowBudget (J : List Nat) (X s : Nat → Nat) (K H : Nat) : Prop :=
  (∀ j ∈ J, 0 < X j ∧ X j+s j ≤ K) ∧
  ∀ x, 0 < x → x ≤ K → mass (fun j => if X j ≤ x ∧ x ≤ X j+s j then 1 else 0) J ≤ H

theorem window_budget {J : List Nat} {X s : Nat → Nat} {K H : Nat}
    (b : WindowBudget J X s K H) (w : Nat → Nat) :
    mass (fun j => mass w (List.range' (X j) (s j+1))) J ≤ H*mass w (List.range' 1 K) := by
  let f (j x : Nat) := if X j ≤ x ∧ x ≤ X j+s j then 1 else 0
  have e : mass (fun j => mass w (List.range' (X j) (s j+1))) J =
      mass (fun j => mass (fun x => w x*f j x) (List.range' 1 K)) J := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [window_mask (b.1 j hj).1 (b.1 j hj).2]
    apply congrArg (fun g => RoughFrequency.mass g _)
    funext x
    unfold f
    split <;> simp
  rw [e,transpose,← mass_mul]
  apply mass_mono
  intro x hx
  have := List.mem_range'_1.mp hx
  rw [mass_mul,Nat.mul_comm H]
  exact Nat.mul_le_mul_left _ (b.2 x (by omega) (by omega))

/-- Weighted finite version of (223) with only endpoint measurements.
The rational v i j / Q can be any lower approximation to
s(s+1)/(2 (1+log₂ z) (X+s) (X+s+1)). R bounds prime congestion and H
bounds overlap of the sampled windows within each block. -/
theorem sample_series {I : List Nat} {l r c : Nat → Nat} {K R H : Nat}
    (b : Budget I l r c K R) (J : Nat → List Nat) (X s : Nat → Nat → Nat)
    (P : Nat → Nat → Nat → Prop) (Q : Nat) (v : Nat → Nat → Nat)
    (wins : ∀ i ∈ I, WindowBudget (J i) (X i) (s i) K H)
    (test : ∀ i ∈ I, ∀ j ∈ J i,
      s i j ≤ linkLoss (P i j) (l i) (r i) (X i j) ∨
      s i j ≤ linkLoss (P i j) (l i) (r i) (X i j+s i j))
    (cost : ∀ i ∈ I, ∀ j ∈ J i,
      2*(((r i).log2+1)*((X i j+s i j)*(X i j+s i j+1)))*v i j ≤ Q*(s i j*(s i j+1))) :
    mass (fun i => c i * mass (v i) (J i)) I ≤ H*(1026*Q*R) := by
  obtain ⟨D,pd,dv⟩ := common ((K+1)*(K*(K+1)))
  let den (i x : Nat) := ((r i).log2+1)*(x*(x+1))
  let w (i x : Nat) := D/den i x * (Q * blockLoss (l i) (r i) x)
  have exact_w (i) (hi : i ∈ I) (x) (px : 0 < x) (ux : x ≤ K) :
      den i x*w i x = D*Q*blockLoss (l i) (r i) x := by
    have d : den i x ∣ D := dv _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos px (Nat.succ_pos _)))
      (Nat.mul_le_mul (Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) (b.1 i hi).2))
        (Nat.mul_le_mul ux (Nat.succ_le_succ ux)))
    unfold w
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' d,Nat.mul_assoc D]
  have one (i) (hi : i ∈ I) : D*mass (v i) (J i) ≤ H*mass (w i) (List.range' 1 K) := by
    refine Nat.le_trans ?_ (window_budget (wins i hi) (w i))
    rw [← mass_mul]
    apply mass_mono
    intro j hj
    obtain ⟨px,le⟩ := (wins i hi).1 j hj
    have step := weighted_link_window (P i j) (l i) (r i) (Q := D*Q)
      (B := (r i).log2+1) (w := w i) (test i hi j hj) (by
        intro x hx
        have := List.mem_range'_1.mp hx
        refine Nat.le_trans (Nat.mul_le_mul_left _ (link_le _ _ _ _)) ?_
        exact Nat.le_of_eq (exact_w i hi x (by omega) (by omega)).symm)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2)
      (Nat.mul_pos (Nat.succ_pos ((r i).log2))
        (Nat.mul_pos (by omega : 0 < X i j+s i j) (Nat.succ_pos (X i j+s i j)))))
    rw [Nat.mul_left_comm _ D]
    refine Nat.le_trans (Nat.mul_le_mul_left D (cost i hi j hj)) ?_
    rwa [← Nat.mul_assoc]
  have tot := block_series b (D*Q) w fun i hi x px ux => Nat.le_of_eq (exact_w i hi x px ux)
  apply Nat.le_of_mul_le_mul_left _ pd
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_left H tot) (Nat.le_of_eq (by grind)))
  rw [← mass_mul,← mass_mul]
  apply mass_mono
  intro i hi
  rw [Nat.mul_left_comm D,Nat.mul_left_comm H]
  exact Nat.mul_le_mul_left _ (one i hi)

/-- The factor 16 compares the entire weighted mass on a forward
window with the lower certificate obtained just from its first point. -/
theorem window_upper {G w : Nat → Nat} {X s Q B v : Nat}
    (px : 0 < X) (pB : 0 < B) (size : s ≤ X)
    (grow : ∀ x ∈ List.range' X (s+1), G x ≤ s+(x-X))
    (hw : ∀ x ∈ List.range' X (s+1), B*(x*(x+1))*w x ≤ Q*G x)
    (hv : Q*(s*(s+1)) ≤ 2*(B*((X+s)*(X+s+1)))*v) :
    mass w (List.range' X (s+1)) ≤ 16*v := by
  let L := List.range' X (s+1)
  have bd : B*(X*(X+1))*mass w L ≤ mass (fun _ => Q*(2*s)) L := by
    rw [← mass_mul]
    apply mass_mono
    intro x hx
    have xi := List.mem_range'_1.mp hx
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul xi.1 (Nat.succ_le_succ xi.1)))) (Nat.le_trans (hw x hx) ?_)
    exact Nat.mul_le_mul_left _ (by have := grow x hx; omega)
  rw [mass_const] at bd
  unfold L at bd
  rw [List.length_range'] at bd
  have cmp := Nat.mul_le_mul (by omega : X+s ≤ 2*X) (by omega : X+s+1 ≤ 2*(X+1))
  have hi := Nat.le_trans hv (Nat.mul_le_mul_right v (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left B cmp)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pB (Nat.mul_pos px (Nat.succ_pos X)))
  refine Nat.le_trans bd (Nat.le_trans (Nat.le_of_eq (by grind))
    (Nat.le_trans (Nat.mul_le_mul_left 2 hi) (Nat.le_of_eq (by grind))))

/-- Adaptive converse. Sample the first remaining height x and advance
by G x + 1. This covers any finite prefix with overlap one and captures
at least 1/16 of its mass, even if G x is sublinear. -/
theorem adaptive_windows {G w v : Nat → Nat} {B Q : Nat} (pB : 0 < B)
    (size : ∀ x, G x ≤ x)
    (grow : ∀ a x, a ≤ x → G x ≤ G a + (x-a))
    (K : Nat) (hw : ∀ x, 0 < x → x ≤ 2*K → B*(x*(x+1))*w x ≤ Q*G x)
    (hv : ∀ x, 0 < x → x ≤ K → Q*(G x*(G x+1)) ≤ 2*(B*((x+G x)*(x+G x+1)))*v x) :
    ∃ J : List Nat, (∀ j ∈ J, j ≤ K) ∧ WindowBudget J id G (2*K) 1 ∧
      mass w (List.range' 1 K) ≤ 16*mass v J := by
  suffices ∀ n a, 0 < a → (n = 0 ∨ a+n ≤ K+1) →
      ∃ J : List Nat, (∀ j ∈ J, a ≤ j ∧ j ≤ K) ∧ WindowBudget J id G (2*K) 1 ∧
        mass w (List.range' a n) ≤ 16*mass v J by
    obtain ⟨J,js,b,h⟩ := this K 1 (by decide) (by omega)
    exact ⟨J,fun j hj => (js j hj).2,b,h⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a pa bound
    cases n with
    | zero => exact ⟨[],by simp,⟨by simp,by simp [RoughFrequency.mass]⟩,by simp [RoughFrequency.mass]⟩
    | succ n =>
      let t := G a
      obtain ⟨J,js,b,h⟩ := ih (n-t) (by omega) (a+(t+1)) (by omega)
        (by omega)
      refine ⟨a::J,?_,⟨?_,?_⟩,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with he|hj
        · omega
        · have := js j hj; omega
      · intro j hj
        rcases List.mem_cons.mp hj with he|hj
        · subst j
          change 0 < a ∧ a+G a ≤ 2*K
          have := size a
          omega
        · exact b.1 j hj
      · intro x px ux
        let f (j : Nat) := if id j ≤ x ∧ x ≤ id j+G j then 1 else 0
        change f a + mass f J ≤ 1
        by_cases hit : a ≤ x ∧ x ≤ a+t
        · have z := mass_mono (L := J) (f := f) (g := fun _ => 0) (by
            intro j hj
            have := js j hj
            unfold f
            simp only [id_eq]
            split <;> omega)
          rw [mass_const,Nat.mul_zero] at z
          have : f a = 1 := ite_eq_left hit
          omega
        · rw [show f a = 0 from ite_eq_right hit,Nat.zero_add]
          exact b.2 x px ux
      · have step := window_upper (G := G) pa pB (size a)
          (fun x hx => grow a x (List.mem_range'_1.mp hx).1)
          (fun x hx => hw x (Nat.lt_of_lt_of_le pa (List.mem_range'_1.mp hx).1)
            (by have := List.mem_range'_1.mp hx; have := size a; omega))
          (hv a pa (by omega))
        change _ ≤ 16*(v a + mass v J)
        rw [Nat.mul_add]
        have e : List.range' a (n+1) ++ List.range' (a+(n+1)) (t-n) =
            List.range' a (t+1) ++ List.range' (a+(t+1)) (n-t) := by
          have join (u m : Nat) : List.range' a u ++ List.range' (a+u) m =
              List.range' a (u+m) := by rw [← List.range'_append,Nat.one_mul]
          rw [join,join,show n+1+(t-n) = t+1+(n-t) by omega]
        have eq := congrArg (RoughFrequency.mass w) e
        change mass w (List.range' a (t+1)) ≤ _ at step
        unfold RoughFrequency.mass at *
        rw [List.map_append,List.map_append,List.sum_append,List.sum_append] at eq
        omega

theorem link_size (P : Nat → Prop) (y z x : Nat) : linkLoss P y z x ≤ x := by
  have zero : linkLoss P y z 0 ≤ 0 := by
    simpa [blockLoss,separate,tags,Density.points] using link_le P y z 0
  have := (link_lipschitz P y z (Nat.zero_le x)).1
  omega

/-- Two-sided comparison using exact weights after clearing denominators.
The last window may extend past K, but never past 2*K. -/
theorem adaptive_links (P : Nat → Prop) (y z : Nat)
    {G w v : Nat → Nat} (e : G = linkLoss P y z) {B Q : Nat} (pB : 0 < B) (K : Nat)
    (hw : ∀ x, 0 < x → x ≤ 2*K → B*(x*(x+1))*w x = Q*G x)
    (hv : ∀ x, 0 < x → x ≤ K → 2*(B*((x+G x)*(x+G x+1)))*v x = Q*(G x*(G x+1))) :
    ∃ J : List Nat, WindowBudget J id G (2*K) 1 ∧
      mass w (List.range' 1 K) ≤ 16*mass v J ∧ mass v J ≤ mass w (List.range' 1 (2*K)) := by
  subst G
  obtain ⟨J,js,b,cap⟩ := adaptive_windows pB (link_size P y z)
    (fun _ _ h => (link_lipschitz P y z h).1) K
    (fun x px ux => Nat.le_of_eq (hw x px ux)) (fun x px ux => Nat.le_of_eq (hv x px ux).symm)
  refine ⟨J,b,cap,?_⟩
  have bd := window_budget b w
  rw [Nat.one_mul] at bd
  refine Nat.le_trans ?_ bd
  apply mass_mono
  intro j hj
  obtain ⟨pj,uj⟩ := b.1 j hj
  simp only [id_eq] at pj uj ⊢
  let s := linkLoss P y z j
  have a := weighted_link_window P y z (s := s) (X := j) (Q := Q) (B := B) (w := w)
    (Or.inl (Nat.le_refl _)) (fun x hx => by
      have := List.mem_range'_1.mp hx
      exact Nat.le_of_eq (hw x (by omega) (by omega)).symm)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2)
    (Nat.mul_pos pB (Nat.mul_pos (by omega : 0 < j+s) (Nat.succ_pos (j+s)))))
  exact Nat.le_trans (Nat.le_of_eq (hv j pj (js j hj))) a

/-! ## Round 61. The internal cover and the exact link loss -/
namespace LinkCover
open MinimalCover

/-- All conflicting sorted pairs. Repetition in a pair is allowed.
Reversing the two pairs merely repeats a constraint. -/
def rows (V : List Nat) : List (List Nat) :=
  V.flatMap fun a => V.flatMap fun b => V.flatMap fun c => V.flatMap fun d =>
    if a ≤ b ∧ c ≤ d ∧ a^3+b^3 = c^3+d^3 ∧ ¬(a = c ∧ b = d)
      then [[a,b,c,d]] else []

theorem mem_rows {V e : List Nat} :
    e ∈ rows V ↔ ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ d ∈ V,
      (a ≤ b ∧ c ≤ d ∧ a^3+b^3 = c^3+d^3 ∧ ¬(a = c ∧ b = d)) ∧ e = [a,b,c,d] := by
  simp only [rows,List.mem_flatMap]
  repeat' (apply exists_congr; intro; apply and_congr_right; intro)
  split <;> rename_i h <;> simp only [not_false_eq_true,h,true_and,false_and,List.mem_singleton,List.not_mem_nil]

private def remV (V D : List Nat) := V.filter (fun x => !decide (x ∈ D))

private theorem mem_rem {x : Nat} {V D : List Nat} :
    x ∈ remV V D ↔ x ∈ V ∧ x ∉ D := by simp [remV]

private theorem covers_rows {D V : List Nat} :
    Covers D (rows V) ↔ IsCubeSidon (remV V D) := by
  constructor
  · intro h a ha b hb c hc d hd ab cd eq
    rw [mem_rem] at ha hb hc hd
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,hx,dx⟩ := h _ (mem_rows.mpr
      ⟨a,ha.1,b,hb.1,c,hc.1,d,hd.1,⟨ab,cd,eq,ne⟩,rfl⟩)
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl <;>
      first | exact ha.2 dx | exact hb.2 dx | exact hc.2 dx | exact hd.2 dx
  · intro h e he
    obtain ⟨a,ha,b,hb,c,hc,d,hd,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp he
    apply Classical.byContradiction
    intro miss
    have keep (x) (hx : x ∈ V) (m : x ∈ [a,b,c,d]) : x ∈ remV V D :=
      mem_rem.mpr ⟨hx,fun dx => miss ⟨x,m,dx⟩⟩
    exact ne (h _ (keep a ha (by simp)) _ (keep b hb (by simp))
      _ (keep c hc (by simp)) _ (keep d hd (by simp)) ab cd eq)

def internal (V : List Nat) (Vs : List (List Nat)) := rows V ++ Vs.flatMap rows

/-- Only one distinct outside vertex, even if a summand repeats. -/
def mixed (V : List Nat) (Vs : List (List Nat)) :=
  Vs.flatten.flatMap fun b => (rows (b::V)).filter fun e => decide (b ∈ e)

theorem sizes (V : List Nat) (Vs : List (List Nat)) :
    (∀ e ∈ internal V Vs, e ≠ []) ∧ (∀ e ∈ mixed V Vs, e ≠ [] ∧ e.length ≤ 4) := by
  have sz {W e : List Nat} (h : e ∈ rows W) : e ≠ [] ∧ e.length ≤ 4 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp h
    simp
  constructor
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact (sz h).1
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    exact (sz h).1
  · intro e he
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp he
    exact sz (List.mem_filter.mp h).1

private theorem covers_joint {D V : List Nat} {Vs : List (List Nat)} :
    Covers D (internal V Vs ++ mixed V Vs) ↔
    IsCubeSidon (remV V D) ∧ ∀ W ∈ Vs, IsCubeSidon (remV W D) ∧
      remV W D ⊆ adm (remV V D) W := by
  rw [covers_append,internal,covers_append,covers_rows]
  constructor
  · rintro ⟨⟨old,h⟩,m⟩
    refine ⟨old,fun W hw => ⟨covers_rows.mp (fun e he =>
      h _ (List.mem_flatMap.mpr ⟨W,hw,he⟩)),?_⟩⟩
    intro b hb
    obtain ⟨bw,bd⟩ := mem_rem.mp hb
    refine List.mem_filter.mpr ⟨bw,decide_eq_true ?_⟩
    have cb : Covers D (rows (b::V)) := by
      intro e he
      by_cases eb : b ∈ e
      · exact m _ (List.mem_flatMap.mpr ⟨b,List.mem_flatten.mpr ⟨W,hw,bw⟩,
          List.mem_filter.mpr ⟨he,decide_eq_true eb⟩⟩)
      apply covers_rows.mpr old e
      obtain ⟨a,ha,u,hu,c,hc,d,hd,bad,rfl⟩ := mem_rows.mp he
      have f (x) (hx : x ∈ b::V) (g : x ∈ [a,u,c,d]) : x ∈ V :=
        (List.mem_cons.mp hx).resolve_left (fun eq => eb (eq ▸ g))
      exact mem_rows.mpr ⟨a,f a ha (by simp),u,f u hu (by simp),
        c,f c hc (by simp),d,f d hd (by simp),bad,rfl⟩
    simpa [remV,bd] using covers_rows.mp cb
  · rintro ⟨old,h⟩
    refine ⟨⟨old,?_⟩,?_⟩
    · intro e he
      obtain ⟨W,hw,he⟩ := List.mem_flatMap.mp he
      exact covers_rows.mpr (h W hw).1 _ he
    · intro e he
      obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp he
      obtain ⟨W,hw,bw⟩ := List.mem_flatten.mp hb
      obtain ⟨r,m⟩ := List.mem_filter.mp he
      by_cases bd : b ∈ D
      · exact ⟨b,of_decide_eq_true m,bd⟩
      have s : IsCubeSidon (b::remV V D) :=
        of_decide_eq_true (List.mem_filter.mp ((h W hw).2 (mem_rem.mpr ⟨bw,bd⟩))).2
      apply covers_rows.mpr _ e r
      simpa [remV,bd] using s

/-- Expose the two cover tests using the executable deletion operation. -/
theorem remove_rows {V D : List Nat} :
    Covers D (rows V) ↔ IsCubeSidon (LayerCheck.remove V D) := covers_rows

theorem remove_joint {V D : List Nat} {Vs : List (List Nat)} :
    Covers D (internal V Vs ++ mixed V Vs) ↔
    IsCubeSidon (LayerCheck.remove V D) ∧ ∀ W ∈ Vs, IsCubeSidon (LayerCheck.remove W D) ∧
      LayerCheck.remove W D ⊆ adm (LayerCheck.remove V D) W := covers_joint

private theorem survivors (V D : List Nat) (nd : V.Nodup) :
    V.length ≤ (remV V D).length + D.length := by
  have f := filter_split (fun x => decide (x ∈ D)) V
  have g : (V.filter (fun x => decide (x ∈ D))).length ≤ D.length :=
    List.Nodup.length_le_of_subset (nd.filter _) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  unfold remV
  omega

private theorem omit_set {V A : List Nat} (ha : A.Nodup) (hs : A ⊆ V) :
    (remV V A).length + A.length ≤ V.length ∧ remV V (remV V A) ⊆ A := by
  have f := filter_split (fun x => decide (x ∈ A)) V
  have g : A.length ≤ (V.filter (fun x => decide (x ∈ A))).length :=
    ha.length_le_of_subset fun _ hx => List.mem_filter.mpr ⟨hs hx,decide_eq_true hx⟩
  refine ⟨by unfold remV; omega,?_⟩
  intro x hx
  obtain ⟨m,n⟩ := mem_rem.mp hx
  exact Classical.byContradiction fun h => n (mem_rem.mpr ⟨m,h⟩)

private theorem shrink {D E : List Nat} (h : D ⊆ E) (V : List Nat) :
    remV V E ⊆ remV V D := by
  intro x hx
  obtain ⟨m,n⟩ := mem_rem.mp hx
  exact mem_rem.mpr ⟨m,fun a => n (h a)⟩

private theorem take_children (A : List Nat) (Vs : List (List Nat)) :
    ∃ D : List Nat, D.length + (Vs.map (fun W => opt (adm A W))).sum ≤ Vs.flatten.length ∧
      ∀ W ∈ Vs, IsCubeSidon (remV W D) ∧ remV W D ⊆ adm A W := by
  induction Vs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons W Vs ih =>
    obtain ⟨D,len,ok⟩ := ih
    obtain ⟨B,nd,sub,sid,eq⟩ := attain (adm A W)
    have incl : B ⊆ W := fun _ h => (List.mem_filter.mp (sub h)).1
    have ⟨le,small⟩ := omit_set nd incl
    refine ⟨remV W B ++ D,?_,?_⟩
    · simp only [List.length_append,List.map_cons,List.sum_cons,List.flatten_cons]
      omega
    intro U hu
    rcases List.mem_cons.mp hu with rfl|h
    · have r : remV U (remV U B ++ D) ⊆ B :=
        fun _ hx => small (shrink (fun _ ha => List.mem_append_left D ha) U hx)
      exact ⟨sid.subset r,fun _ hx => sub (r hx)⟩
    · have r : remV U (remV W B ++ D) ⊆ remV U D :=
        shrink (fun _ ha => List.mem_append_right _ ha) U
      exact ⟨(ok U h).1.subset r,fun _ hx => (ok U h).2 (r hx)⟩

private theorem count_children (A D : List Nat) (Vs : List (List Nat))
    (nd : Vs.flatten.Nodup)
    (h : ∀ W ∈ Vs, IsCubeSidon (remV W D) ∧ remV W D ⊆ adm A W) :
    (remV Vs.flatten D).length ≤ (Vs.map (fun W => opt (adm A W))).sum := by
  induction Vs with
  | nil => simp [remV]
  | cons W Vs ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    have a := bound (nd.1.filter _) (h W (.head _)).2 (h W (.head _)).1
    have b := ih nd.2.1 (fun U hu => h U (.tail _ hu))
    simpa only [remV,List.flatten_cons,List.filter_append,List.length_append,
      List.map_cons,List.sum_cons] using Nat.add_le_add a b

/-- Cover cost with all one-vertex tests, including reoptimization. -/
theorem joint_identity {V : List Nat} {Vs : List (List Nat)} (nd : (V ++ Vs.flatten).Nodup) :
    tau (internal V Vs ++ mixed V Vs) + (opt V + (Vs.map opt).sum) =
      (V ++ Vs.flatten).length + charge V Vs := by
  have ⟨ci,ct⟩ := sizes V Vs
  have ne : ∀ e ∈ internal V Vs ++ mixed V Vs, e ≠ [] := by
    intro e he
    exact (List.mem_append.mp he).elim (ci e) fun h => (ct e h).1
  obtain ⟨⟨C,_,cc,cl⟩,cheap⟩ := tau_spec ne
  have ⟨nv,nw,_⟩ := List.nodup_append.mp nd
  apply Nat.le_antisymm
  · obtain ⟨A,⟨na,sa,ha⟩,eq⟩ := (charge_spec V Vs).1
    obtain ⟨D,le,ok⟩ := take_children A Vs
    obtain ⟨len,sub⟩ := omit_set na sa
    let E := remV V A ++ D
    have r : remV V E ⊆ A :=
      fun _ hx => sub (shrink (fun _ m => List.mem_append_left D m) V hx)
    have c : Covers E (internal V Vs ++ mixed V Vs) := by
      refine covers_joint.mpr ⟨ha.subset r,fun W hw => ?_⟩
      have s : remV W E ⊆ remV W D := shrink (fun _ m => List.mem_append_right _ m) W
      refine ⟨(ok W hw).1.subset s,?_⟩
      intro b hb
      obtain ⟨bw,bg⟩ := List.mem_filter.mp ((ok W hw).2 (s hb))
      have bg' : IsCubeSidon (b::A) := of_decide_eq_true bg
      exact List.mem_filter.mpr ⟨bw,decide_eq_true (bg'.subset (List.cons_subset_cons _ r))⟩
    have cost := cheap E c
    simp only [E,List.length_append] at cost ⊢
    unfold fee at eq
    omega
  · obtain ⟨old,ch⟩ := covers_joint.mp cc
    have a := survivors _ C nd
    have b := count_children _ C Vs nw ch
    have sub : remV V C ⊆ V := List.filter_sublist.subset
    have cap := bound (nv.filter _) sub old
    have q := (charge_spec V Vs).2 _ ⟨nv.filter _,sub,old⟩
    have u : (Vs.map (fun W => opt (adm (remV V C) W))).sum ≤ (Vs.map opt).sum := by
      exact sum_mono (fun _ _ => mono List.filter_sublist.subset)
    rw [show remV (V ++ Vs.flatten) C = remV V C ++ remV Vs.flatten C by
      simp only [remV,List.filter_append],List.length_append] at a
    simp only [fee,remV,List.length_append] at a b cap q u ⊢
    omega

private theorem empty_old (Vs : List (List Nat)) : charge [] Vs = 0 := by
  have b := (charge_spec [] Vs).2 [] ⟨by simp,by simp,by simp [IsCubeSidon]⟩
  have h : opt [] = 0 := by
    obtain ⟨A,nd,sub,_,eq⟩ := attain []
    rw [← eq]
    exact Nat.eq_zero_of_le_zero (nd.length_le_of_subset sub)
  have f (W : List Nat) : adm [] W = W :=
    List.filter_eq_self.mpr fun _ _ => decide_eq_true (by simp [IsCubeSidon])
  simp [fee,h,f] at b
  exact b

/-- All independent optima can be attained at once before adding the mixed rows. -/
theorem internal_identity {V : List Nat} {Vs : List (List Nat)} (nd : (V ++ Vs.flatten).Nodup) :
    tau (internal V Vs) + (opt V + (Vs.map opt).sum) = (V ++ Vs.flatten).length := by
  have eq := joint_identity (V := []) (Vs := V::Vs) (by simpa)
  have none : mixed [] (V::Vs) = [] := by simp [mixed,rows]
  have o : opt [] = 0 := by
    obtain ⟨A,ha,hs,_,e⟩ := attain []
    rw [← e]
    exact Nat.eq_zero_of_le_zero (ha.length_le_of_subset hs)
  rw [none,empty_old] at eq
  simpa only [internal,List.append_nil,List.flatMap_cons,List.map_cons,List.sum_cons,
    List.flatten_cons,show rows [] = [] by rfl,List.nil_append,o,Nat.zero_add,Nat.add_zero] using eq

theorem opt_add_tau {V : List Nat} (nd : V.Nodup) : opt V + tau (rows V) = V.length := by
  rw [Nat.add_comm]
  simpa [internal] using internal_identity (V := V) (Vs := []) (by simpa)

theorem charge_identity {V : List Nat} {Vs : List (List Nat)} (nd : (V ++ Vs.flatten).Nodup) :
    tau (internal V Vs ++ mixed V Vs) = tau (internal V Vs) + charge V Vs := by
  have := joint_identity nd
  have := internal_identity nd
  omega

private theorem disjoint_layers (P : Nat → Prop) (y z X : Nat) :
    (points (SmallFactors y) X ++ (chosen P y z X).flatten).Nodup := by
  let L := (tags y z X).filter (pick P)
  have info {d} (h : d ∈ L) : 0 < d ∧ RoughPart y d ∧ d ≠ 1 := by
    obtain ⟨h,m⟩ := List.mem_filter.mp h
    obtain ⟨p,_,r,_⟩ := Density.mem.mp h
    exact ⟨p,r,(of_decide_eq_true m : d ≠ 1 ∧ P d).1⟩
  have disj {d e x} (hd : d ∈ L) (he : e ∈ L)
      (hx : x ∈ layer y X d) (hy : x ∈ layer y X e) : d = e := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hy
    exact FiniteSlices.unique (info hd).1 (info he).1 (info hd).2.1 (info he).2.1
      (Density.mem.mp ha).2.2 (Density.mem.mp hb).2.2 eq.symm
  have join (K : List Nat) (nd : K.Nodup) (hs : K ⊆ L) :
      (K.map (layer y X)).flatten.Nodup := by
    induction K with
    | nil => simp
    | cons d K ih =>
      have ⟨no,nd⟩ := List.nodup_cons.mp nd
      have tl : K ⊆ L := fun _ h => hs (.tail _ h)
      have hd : d ∈ L := hs (.head _)
      rw [List.map_cons,List.flatten_cons]
      refine List.nodup_append.mpr ⟨scale_nodup (nodup _ _) (info hd).1,ih nd tl,?_⟩
      rintro x hx _ hy rfl
      obtain ⟨W,hw,hy⟩ := List.mem_flatten.mp hy
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
      exact no ((disj hd (tl he) hx hy).symm ▸ he)
  refine List.nodup_append.mpr ⟨nodup _ _,join L ((nodup _ _).filter _) (fun _ h => h),?_⟩
  rintro x hx _ hy rfl
  obtain ⟨W,hw,hy⟩ := List.mem_flatten.mp hy
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
  have one : RoughPart y 1 := fun q hq dv => by
    have := Nat.le_of_dvd Nat.zero_lt_one dv
    have := hq.1
    omega
  exact (info hd).2.2 (FiniteSlices.unique (info hd).1 Nat.zero_lt_one (info hd).2.1 one
    (Density.mem.mp ha).2.2 (Density.mem.mp hx).2.2 (Nat.one_mul _).symm)

theorem link_identity (P : Nat → Prop) (y z X : Nat) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    tau (internal V Vs ++ mixed V Vs) = tau (internal V Vs) + linkLoss P y z X :=
  charge_identity (disjoint_layers P y z X)

/-- It suffices to find a matching after each cheap inclusion-minimal
internal cover is known. A unit of internal excess reduces the required
matching by one. -/
def Test (I T : List (List Nat)) (t : Nat) :=
  ∀ D, Minimal D I → D.length < tau I + t →
    ∃ Q, Matching Q ∧ Q ⊆ missed T D ∧ tau I + t ≤ D.length + Q.length

theorem link_test (P : Nat → Prop) (y z X t : Nat) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    (Test I T t → t ≤ linkLoss P y z X) ∧
    (4*t ≤ linkLoss P y z X + 3 → Test I T t) := by
  intro V Vs I T
  have eq : tau (I ++ T) = tau I + linkLoss P y z X := link_identity P y z X
  have ⟨hi,ht⟩ := sizes V Vs
  obtain ⟨⟨D,md,h⟩,g,_⟩ := increment_bounds hi ht
  change Minimal D I at md
  change ∀ Q, Matching Q → (∀ e ∈ Q, e ∈ missed T D) → D.length + Q.length ≤ tau (I ++ T) at h
  constructor
  · intro test
    by_cases small : D.length < tau I + t
    · obtain ⟨Q,m,s,b⟩ := test D md small
      have := h Q m (fun _ he => s he)
      omega
    · have a := h [] List.Pairwise.nil (by simp)
      omega
  · intro n E me _
    have b : tau I ≤ E.length := (tau_spec hi).2 _ me.1
    obtain ⟨Q,m,s,hq⟩ := g E me.1
    change tau (I ++ T) ≤ E.length + 4*Q.length at hq
    exact ⟨Q,m,fun _ he => s _ he,by omega⟩

/-- Adding deletions can break at most one row of a given matching per
new point. The surviving matching is a sublist of the original one. -/
theorem restrict_matching {D C : List Nat} {T P : List (List Nat)}
    (sub : D.Sublist C) (m : Matching P) (h : P ⊆ missed T D) :
    Matching (missed P C) ∧ missed P C ⊆ missed T C ∧
      D.length + P.length ≤ C.length + (missed P C).length := by
  let hit (e : List Nat) := decide (∀ x ∈ e, x ∉ C)
  let B := P.filter (fun e => !hit e)
  have size : (missed P C).length + B.length = P.length := by
    change (P.filter hit).length + (P.filter (fun e => !hit e)).length = _
    clear h m
    induction P with
    | nil => rfl
    | cons e P ih =>
      by_cases g : hit e = true <;> simp [g] <;> omega
  have b : Covers (remV C D) B := by
    intro e he
    obtain ⟨a,u⟩ := List.mem_filter.mp he
    apply Classical.byContradiction
    intro n
    have r : hit e = true := by
      apply decide_eq_true
      intro x hx cx
      exact n ⟨x,hx,mem_rem.mpr ⟨cx,(mem_missed.mp (h a)).2 _ hx⟩⟩
    simp [r] at u
  have mb : Matching B := m.filter _
  have loss := matching_le mb b
  have rem : D.length + (remV C D).length ≤ C.length := by
    have f := filter_split (fun x => decide (x ∈ D)) C
    have g := (sub.filter (fun x => decide (x ∈ D))).length_le
    rw [List.filter_eq_self.mpr (fun x hx => by simp [hx])] at g
    unfold remV
    omega
  refine ⟨m.filter _,?_,by omega⟩
  intro e he
  obtain ⟨a,r⟩ := mem_missed.mp he
  exact mem_missed.mpr ⟨(mem_missed.mp (h a)).1,r⟩

/-- In particular, branching over all deletion sets proves exactly
the same threshold. There is no need to test private witnesses at leaves. -/
theorem test_iff_all (I T : List (List Nat)) (t : Nat) :
    Test I T t ↔ ∀ C, C.Nodup → Covers C I → C.length < tau I + t →
      ∃ Q, Matching Q ∧ Q ⊆ missed T C ∧ tau I + t ≤ C.length + Q.length := by
  constructor
  · intro test C nd c small
    obtain ⟨D,s,md⟩ := minimal_sub C c nd
    obtain ⟨P,m,h,b⟩ := test D md (Nat.lt_of_le_of_lt s.length_le small)
    obtain ⟨mm,mh,mb⟩ := restrict_matching s m h
    exact ⟨_,mm,mh,Nat.le_trans b mb⟩
  · exact fun f D md => f D md.2.1 md.1

/-- Round 62: the integer certificate (239) against the actual chosen layers.
Weighted internal bounds and weighted mixed matchings with total weight and
vertex loads at most Q > 0 and numerator ≥ Q(τ(I)+t) force t ≤ linkLoss. -/
theorem link_certificate (P : Nat → Prop) (y z X t : Nat)
    {Us : List (List Nat × Nat × Nat)} {Ps : List (List (List Nat) × Nat)} {Q : Nat} :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    Mixture.Valid I Us → (∀ p ∈ Ps, Matching p.1 ∧ ∀ e ∈ p.1, e ∈ T) →
    Mixture.Loads Us Ps Q → 0 < Q → Q * (tau I + t) ≤ Mixture.num Us Ps →
    t ≤ linkLoss P y z X := by
  intro V Vs I T hv hp hl q big
  apply (link_test P y z X t).1
  intro D md _
  exact Mixture.certificate_test hv hp hl q big D md.1 md.2.1

/-- Threshold tests are equivalent to decision trees. Querying the
intersection of the two vertex supports is sufficient for completeness. -/
theorem test_iff_tree (I T : List (List Nat)) (t : Nat) :
    Test I T t ↔ Game.Tree T (tau I + t) (Game.shared I T) (fun D => Minimal D I) := by
  constructor
  · intro test
    apply Game.complete (fun _ _ _ e agree => Game.shared_suffices e agree)
    intro D md
    by_cases small : D.length < tau I + t
    · exact test D md small
    · exact ⟨[],List.Pairwise.nil,by simp,by simp; omega⟩
  · intro tree D md _
    exact tree.sound D md

/-- A common law is the zero-query case. The strict comparison keeps
all of the integer ceiling in (239), even for nonintegral returns. -/
theorem link_ceiling (P : Nat → Prop) (y z X t : Nat)
    {Us : List (List Nat × Nat × Nat)} {Ps : Game.Plans} {Q : Nat} :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    Mixture.Valid I Us → Game.Legal T Ps → Mixture.Loads Us Ps Q →
    Q * (tau I + t) < Mixture.num Us Ps + Q → t ≤ linkLoss P y z X := by
  intro V Vs I T hv hp hl h
  exact (link_test P y z X t).1 ((test_iff_tree I T t).mpr (Game.of_mixture hv hp hl h))

/-- The same adaptive characterization for the actual prime layers. -/
theorem link_tree (P : Nat → Prop) (y z X t : Nat) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    let win := Game.Tree T (tau I + t) (Game.shared I T) (fun D => Minimal D I)
    (win → t ≤ linkLoss P y z X) ∧ (4*t ≤ linkLoss P y z X + 3 → win) := by
  intro V Vs I T win
  have eq := test_iff_tree I T t
  have ⟨lo,hi⟩ := link_test P y z X t
  exact ⟨fun h => lo (eq.mpr h),fun h => eq.mp (hi h)⟩

namespace OneOut
/-- At fixed outsider b, put the old partner first and sort the opposite pair.
This removes the duplicate constraints that arise from reversing a row. -/
def Triple (A : List Nat) (b : Nat) (e : List Nat) :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, y ≤ z ∧ b^3+x^3=y^3+z^3 ∧ e=[x,y,z]

variable {A : List Nat} {b : Nat} {R : List (List Nat)}

private theorem either_order (sid : IsCubeSidon A) {a c d f : Nat}
    (ha : a ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hf : f ∈ A)
    (eq : a^3+c^3=d^3+f^3) :
    (a=d ∧ c=f) ∨ (a=f ∧ c=d) := by
  rcases Nat.le_total a c with h|h <;> rcases Nat.le_total d f with i|i
  · exact Or.inl (sid _ ha _ hc _ hd _ hf h i eq)
  · exact Or.inr (sid _ ha _ hc _ hf _ hd h i (by omega))
  · have := sid _ hc _ ha _ hd _ hf h i (by omega)
    exact Or.inr this.symm
  · have := sid _ hc _ ha _ hf _ hd h i (by omega)
    exact Or.inl this.symm

/-- Two triples with the same old partner coincide. -/
theorem same_partner (sid : IsCubeSidon A) {e f : List Nat}
    (u : Triple A b e) (v : Triple A b f) (eq : e.head? = f.head?) : e = f := by
  obtain ⟨x,_,y,hy,z,hz,l,h,rfl⟩ := u
  obtain ⟨a,_,c,hc,d,hd,m,g,rfl⟩ := v
  simp only [List.head?_cons,Option.some.injEq] at eq
  subst a
  obtain ⟨rfl,rfl⟩ := sid _ hy _ hz _ hc _ hd l m (by omega)
  rfl

/-- A fixed opposite point determines an old difference, hence the triple. -/
theorem same_opposite (sid : IsCubeSidon A) (out : b ∉ A) {e f : List Nat}
    (u : Triple A b e) (v : Triple A b f) {w : Nat}
    (a : w ∈ e.tail) (c : w ∈ f.tail) : e = f := by
  have rep (g : List Nat) (t : Triple A b g) (k : w ∈ g.tail) :
      ∃ x ∈ A, ∃ y ∈ A, g.head? = some x ∧ w ∈ A ∧ b^3+x^3=w^3+y^3 := by
    obtain ⟨x,hx,y,hy,z,hz,_,eq,rfl⟩ := t
    simp at k
    rcases k with rfl|rfl
    · exact ⟨x,hx,z,hz,rfl,hy,eq⟩
    · exact ⟨x,hx,y,hy,rfl,hz,by omega⟩
  obtain ⟨x,hx,y,hy,p,hw,g⟩ := rep _ u a
  obtain ⟨z,hz,t,ht,q,_,j⟩ := rep _ v c
  rcases either_order sid hx ht hz hy (by omega) with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact same_partner sid u v (p.trans q.symm)
  · have eq : b=w := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)
    exact (out (eq ▸ hw)).elim

private theorem single {L : List (List Nat)} (nd : L.Nodup)
    (h : ∀ a ∈ L, ∀ b ∈ L, a=b) : L.length ≤ 1 := by
  cases L with
  | nil => simp
  | cons a L =>
    cases L with
    | nil => simp
    | cons b L =>
      have eq := h a (.head _) b (by simp)
      exact ((List.nodup_cons.mp nd).1 (by simp [eq])).elim

/-- With old Sidon survivors, any old deletion destroys at most two
distinct triples for one outsider. Both roles can occur. -/
theorem through (sid : IsCubeSidon A) (out : b ∉ A) (nd : R.Nodup)
    (ok : ∀ e ∈ R, Triple A b e) (w : Nat) :
    (R.filter fun e => decide (w ∈ e)).length ≤ 2 := by
  let L := R.filter fun e => decide (w ∈ e)
  let p := fun e : List Nat => e.head? == some w
  have aux {e} (h : e ∈ L) (n : (!p e) = true) : w ∈ e.tail := by
    obtain ⟨m,k⟩ := List.mem_filter.mp h
    obtain ⟨x,_,y,_,z,_,_,_,rfl⟩ := ok e m
    simp [p] at n
    simp at k ⊢
    grind
  have nl : L.Nodup := nd.filter _
  have s : (L.filter p).length ≤ 1 := by
    apply single (nl.filter _)
    intro e he f hf
    obtain ⟨i,a⟩ := List.mem_filter.mp he
    obtain ⟨j,c⟩ := List.mem_filter.mp hf
    exact same_partner sid (ok _ (List.mem_filter.mp i).1) (ok _ (List.mem_filter.mp j).1)
      (by simp [p] at a c; exact a.trans c.symm)
  have t : (L.filter (fun e => !p e)).length ≤ 1 := by
    apply single (nl.filter _)
    intro e he f hf
    obtain ⟨i,a⟩ := List.mem_filter.mp he
    obtain ⟨j,c⟩ := List.mem_filter.mp hf
    exact same_opposite sid out (ok _ (List.mem_filter.mp i).1)
      (ok _ (List.mem_filter.mp j).1) (aux i a) (aux j c)
  have := Mixture.filter_split' p L
  change L.length ≤ 2
  omega

theorem repair (sid : IsCubeSidon A) (out : b ∉ A) (nd : R.Nodup)
    (ok : ∀ e ∈ R, Triple A b e) {D : List Nat} (cov : Covers D R) :
    R.length ≤ 2 * D.length := by
  induction D generalizing R with
  | nil =>
    cases R with
    | nil => simp
    | cons e R => obtain ⟨_,_,u⟩ := cov e (.head _); contradiction
  | cons x D ih =>
    let p := fun e : List Nat => decide (x ∈ e)
    let L := R.filter fun e => !p e
    have c : Covers D L := by
      intro e he
      obtain ⟨m,k⟩ := List.mem_filter.mp he
      obtain ⟨v,hv,d⟩ := cov e m
      rcases List.mem_cons.mp d with rfl|d
      · simp [p,hv] at k
      · exact ⟨v,hv,d⟩
    have s := ih (nd.filter _) (fun e he => ok e (List.mem_filter.mp he).1) c
    have t : (R.filter p).length ≤ 2 := through sid out nd ok x
    have := Mixture.filter_split' p R
    change (R.filter (fun e => !p e)).length ≤ _ at s
    rw [List.length_cons]
    omega

/-- The factor two is attained with b = 7*31 and 30-smooth old points. -/
theorem tight :
    ∃ (V : List Nat) (L : List (List Nat)), IsCubeSidon V ∧ 217 ∉ V ∧
      L.Nodup ∧ (∀ e ∈ L, Triple V 217 e) ∧ Covers [84] L ∧ L.length = 2 := by
  refine ⟨[84,145,198,231,280],[[231,84,280],[84,145,198]],?_,by decide,by decide,?_,?_,rfl⟩
  · unfold IsCubeSidon
    decide
  · intro e he
    simp at he
    rcases he with rfl|rfl
    · exact ⟨231,by decide,84,by decide,280,by decide,by decide,by decide,rfl⟩
    · exact ⟨84,by decide,145,by decide,198,by decide,by decide,by decide,rfl⟩
  · intro e he
    simp at he
    rcases he with rfl|rfl <;> exact ⟨84,by decide,by decide⟩

/-- In a block U, for each possible number h of further old deletions
there are at least t-h distinct outsiders with more than 2h witnesses.
Block and witnesses may depend on the internal cover already chosen. -/
def Demand (T : List (List Nat)) (U : List Nat) (t : Nat) :=
  ∃ A : List Nat, IsCubeSidon A ∧ ∀ h < t, ∃ B : List Nat, B.Nodup ∧ t ≤ h+B.length ∧
    ∀ b ∈ B, b ∉ A ∧ ∃ R : List (List Nat), R.Nodup ∧ 2*h < R.length ∧
      ∀ e ∈ R, Triple A b e ∧ ∃ f ∈ T, f ⊆ U ∧ f ⊆ b::e

theorem demand_cost {T : List (List Nat)} {U D : List Nat} {t : Nat}
    (hit : Demand T U t) (cov : Covers D T) : t ≤ Mixture.cnt D U := by
  obtain ⟨A,sid,need⟩ := hit
  let G := D.filter (fun v => decide (v ∈ U))
  let p := fun v => decide (v ∈ A)
  let H := G.filter p
  let K := G.filter (fun v => !p v)
  have cut : H.length + K.length = G.length := filter_split p G
  change t ≤ G.length
  by_cases small : H.length < t
  · obtain ⟨B,nd,size,rows⟩ := need H.length small
    have sub : B ⊆ K := by
      intro b hb
      obtain ⟨out,L,nl,large,tr⟩ := rows b hb
      apply Classical.byContradiction
      intro absent
      have c : Covers H L := by
        intro e he
        obtain ⟨ok,f,hf,u,s⟩ := tr e he
        obtain ⟨x,hx,dx⟩ := cov f hf
        have gx : x ∈ G := List.mem_filter.mpr ⟨dx,decide_eq_true (u hx)⟩
        rcases List.mem_cons.mp (s hx) with rfl|a
        · exact (absent (List.mem_filter.mpr ⟨gx,by simp [p,out]⟩)).elim
        · have xa : x ∈ A := by
            obtain ⟨i,hi,j,hj,k,hk,_,_,rfl⟩ := ok
            simp at a
            rcases a with rfl|rfl|rfl <;> assumption
          exact ⟨x,a,List.mem_filter.mpr ⟨gx,decide_eq_true xa⟩⟩
      exact (Nat.not_lt_of_le (repair sid out nl (fun e he => (tr e he).1) c)) large
    have := nd.length_le_of_subset sub
    omega
  · omega

/-- Capacities for overlapping blocks, without a common matching law. -/
def Packed (T : List (List Nat)) (t : Nat) :=
  ∃ (Us : List (List Nat × Nat × Nat)) (Q : Nat),
    (∀ u ∈ Us, Demand T u.1 u.2.2) ∧ (∀ v, Mixture.load (Mixture.uSets Us) v ≤ Q) ∧
      Q*t < (Us.map fun u => u.2.1*u.2.2).sum + Q

theorem packed_cost {T : List (List Nat)} {D : List Nat} {t : Nat}
    (h : Packed T t) (cov : Covers D T) : t ≤ D.length := by
  obtain ⟨Us,Q,dem,loads,big⟩ := h
  have n : (Us.map fun u => u.2.1*u.2.2).sum ≤ Mixture.wcnt (Mixture.uSets Us) D := by
    simp only [Mixture.wcnt,Mixture.uSets,List.map_map,Function.comp_def]
    exact Mixture.sum_le_sum _ _ _ (fun u hu => Nat.mul_le_mul_left _ (demand_cost (dem u hu) cov))
  rw [Mixture.swap] at n
  exact Game.ceiling (Q := Q) (Nat.lt_of_lt_of_le big
    (Nat.add_le_add_right (Nat.le_trans n (Mixture.sum_const_le D _ Q loads)) _))

theorem packed_link (P : Nat → Prop) (y z X t : Nat) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    (∀ D, Minimal D I → D.length < tau I+t → Packed (missed T D) (tau I+t-D.length)) →
    t ≤ linkLoss P y z X := by
  intro V Vs I T force
  have ⟨hi,ht⟩ := sizes V Vs
  have nonempty : ∀ e ∈ I ++ T, e ≠ [] := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact hi e h
    · exact (ht e h).1
  obtain ⟨C,nd,cov,len⟩ := (tau_spec nonempty).1
  obtain ⟨D,E,_,md,ce,s⟩ := MinimalCover.split cov nd
  have eq : tau (I ++ T) = tau I + linkLoss P y z X := link_identity P y z X
  by_cases cheap : D.length < tau I+t
  · have := packed_cost (force D md cheap) ce
    omega
  · omega

/-! Round 64 (Claude): disjoint-witness sharpening of the block test. -/

/-- Generic counting: if every point lies in at most `c` rows, a cover needs
at least `R.length / c` points. -/
theorem cover_capacity {c : Nat} (nd : R.Nodup)
    (cap : ∀ w, (R.filter fun e => decide (w ∈ e)).length ≤ c)
    {D : List Nat} (cov : Covers D R) : R.length ≤ c * D.length := by
  induction D generalizing R with
  | nil =>
    cases R with
    | nil => simp
    | cons e R => obtain ⟨_,_,u⟩ := cov e (.head _); contradiction
  | cons x D ih =>
    let p := fun e : List Nat => decide (x ∈ e)
    let L := R.filter fun e => !p e
    have c' : Covers D L := by
      intro e he
      obtain ⟨m,k⟩ := List.mem_filter.mp he
      obtain ⟨v,hv,d⟩ := cov e m
      rcases List.mem_cons.mp d with rfl|d
      · simp [p,hv] at k
      · exact ⟨v,hv,d⟩
    have capL : ∀ w, (L.filter fun e => decide (w ∈ e)).length ≤ c := by
      intro w
      exact Nat.le_trans ((List.filter_sublist).filter _ |>.length_le) (cap w)
    have s := ih (nd.filter _) capL c'
    have t : (R.filter p).length ≤ c := cap x
    have := Mixture.filter_split' p R
    change (R.filter (fun e => !p e)).length ≤ _ at s
    rw [List.length_cons, Nat.mul_succ]
    omega

/-- `repair` is the case `c = 2`, by `through`. -/
theorem repair' (sid : IsCubeSidon A) (out : b ∉ A) (nd : R.Nodup)
    (ok : ∀ e ∈ R, Triple A b e) {D : List Nat} (cov : Covers D R) :
    R.length ≤ 2 * D.length :=
  cover_capacity nd (through sid out nd ok) cov

/-- Pairwise point-disjoint witnesses: each deletion destroys at most one. -/
theorem repair_disjoint (nd : R.Nodup)
    (dis : ∀ w, (R.filter fun e => decide (w ∈ e)).length ≤ 1)
    {D : List Nat} (cov : Covers D R) : R.length ≤ D.length := by
  have := cover_capacity nd dis cov
  omega

/-- A sharper block test: an outsider qualifies at level `h` either with more than
`2h` witnesses (always valid by `through`), or with more than `h` witnesses
that are pairwise point-disjoint. -/
def DemandX (T : List (List Nat)) (U : List Nat) (t : Nat) :=
  ∃ A : List Nat, IsCubeSidon A ∧ ∀ h < t, ∃ B : List Nat, B.Nodup ∧ t ≤ h+B.length ∧
    ∀ b ∈ B, b ∉ A ∧ ∃ R : List (List Nat), R.Nodup ∧
      (2*h < R.length ∨ (h < R.length ∧ ∀ w, (R.filter fun e => decide (w ∈ e)).length ≤ 1)) ∧
      ∀ e ∈ R, Triple A b e ∧ ∃ f ∈ T, f ⊆ U ∧ f ⊆ b::e

theorem demandX_of_demand {T : List (List Nat)} {U : List Nat} {t : Nat}
    (h : Demand T U t) : DemandX T U t := by
  obtain ⟨A,sid,need⟩ := h
  refine ⟨A,sid,fun h hh => ?_⟩
  obtain ⟨B,nd,size,rows⟩ := need h hh
  exact ⟨B,nd,size,fun b hb => by
    obtain ⟨out,R,nr,large,tr⟩ := rows b hb
    exact ⟨out,R,nr,Or.inl large,tr⟩⟩

/-- The matching in this formula is in the intersection graph of the
old triples for one outsider. It pairs rows that can share a deletion. -/
theorem repair_exact (sid : IsCubeSidon A) (out : b ∉ A) (nd : R.Nodup)
    (ok : ∀ e ∈ R, Triple A b e) :
    ∃ P, Pairing R P ∧ tau R + P.length = R.length ∧
      ∀ Q, Pairing R Q → Q.length ≤ P.length := by
  apply pairing_exact nd _ (through sid out nd ok)
  intro e he
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ok e he
  simp

/-- An outsider survives h old deletions of the witnesses exactly when
some pairing saves enough. This tests that no such repair exists. -/
theorem repair_iff (sid : IsCubeSidon A) (out : b ∉ A) (nd : R.Nodup)
    (ok : ∀ e ∈ R, Triple A b e) (h : Nat) :
    h < tau R ↔ ∀ P, Pairing R P → h + P.length < R.length := by
  obtain ⟨P,hp,eq,mx⟩ := repair_exact sid out nd ok
  exact ⟨fun _ Q hQ => by have := mx Q hQ; omega,fun big => by have := big P hp; omega⟩

/-- Use the exact cost for each block and outsider. By `repair_iff`
the test h < tau R is equivalent to excluding pairings of size |R|-h. -/
def DemandExact (T : List (List Nat)) (U : List Nat) (t : Nat) :=
  ∃ A : List Nat, IsCubeSidon A ∧ ∀ h < t, ∃ B : List Nat, B.Nodup ∧ t ≤ h+B.length ∧
    ∀ b ∈ B, b ∉ A ∧ ∃ R : List (List Nat), R.Nodup ∧ h < tau R ∧
      ∀ e ∈ R, Triple A b e ∧ ∃ f ∈ T, f ⊆ U ∧ f ⊆ b::e

theorem demandExact_of_X {T : List (List Nat)} {U : List Nat} {t : Nat}
    (hit : DemandX T U t) : DemandExact T U t := by
  obtain ⟨A,sid,need⟩ := hit
  refine ⟨A,sid,fun h hh => ?_⟩
  obtain ⟨B,nd,size,rows⟩ := need h hh
  refine ⟨B,nd,size,fun b hb => ?_⟩
  obtain ⟨out,L,nl,large,tr⟩ := rows b hb
  refine ⟨out,L,nl,?_,tr⟩
  have ne : ∀ e ∈ L, e ≠ [] := by
    intro e he
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := (tr e he).1
    simp
  obtain ⟨C,_,cov,len⟩ := (tau_spec ne).1
  rcases large with large|⟨large,dis⟩
  · have := repair sid out nl (fun e he => (tr e he).1) cov
    omega
  · have := repair_disjoint nl dis cov
    omega

theorem demandExact_cost {T : List (List Nat)} {U D : List Nat} {t : Nat}
    (hit : DemandExact T U t) (cov : Covers D T) : t ≤ Mixture.cnt D U := by
  obtain ⟨A,_,need⟩ := hit
  let G := D.filter (fun v => decide (v ∈ U))
  let p := fun v => decide (v ∈ A)
  let H := G.filter p
  let K := G.filter (fun v => !p v)
  have cut : H.length + K.length = G.length := filter_split p G
  change t ≤ G.length
  by_cases small : H.length < t
  · obtain ⟨B,nd,size,rows⟩ := need H.length small
    have sub : B ⊆ K := by
      intro b hb
      obtain ⟨out,L,_,large,tr⟩ := rows b hb
      apply Classical.byContradiction
      intro absent
      have c : Covers H L := by
        intro e he
        obtain ⟨ok,f,hf,u,s⟩ := tr e he
        obtain ⟨x,hx,dx⟩ := cov f hf
        have gx : x ∈ G := List.mem_filter.mpr ⟨dx,decide_eq_true (u hx)⟩
        rcases List.mem_cons.mp (s hx) with rfl|a
        · exact (absent (List.mem_filter.mpr ⟨gx,by simp [p,out]⟩)).elim
        · have xa : x ∈ A := by
            obtain ⟨i,hi,j,hj,k,hk,_,_,rfl⟩ := ok
            simp at a
            rcases a with rfl|rfl|rfl <;> assumption
          exact ⟨x,a,List.mem_filter.mpr ⟨gx,decide_eq_true xa⟩⟩
      have ne : ∀ e ∈ L, e ≠ [] := by
        intro e he
        obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := (tr e he).1
        simp
      exact Nat.not_lt_of_le ((tau_spec ne).2 _ c) large
    have := nd.length_le_of_subset sub
    omega
  · omega

theorem demandX_cost {T : List (List Nat)} {U D : List Nat} {t : Nat}
    (hit : DemandX T U t) (cov : Covers D T) : t ≤ Mixture.cnt D U :=
  demandExact_cost (demandExact_of_X hit) cov

/-- Overlapping blocks with the exact individual costs. -/
def PackedExact (T : List (List Nat)) (t : Nat) :=
  ∃ (Us : List (List Nat × Nat × Nat)) (Q : Nat),
    (∀ u ∈ Us, DemandExact T u.1 u.2.2) ∧ (∀ v, Mixture.load (Mixture.uSets Us) v ≤ Q) ∧
      Q*t < (Us.map fun u => u.2.1*u.2.2).sum + Q

theorem packedExact_cost {T : List (List Nat)} {D : List Nat} {t : Nat}
    (h : PackedExact T t) (cov : Covers D T) : t ≤ D.length := by
  obtain ⟨Us,Q,dem,loads,big⟩ := h
  have n : (Us.map fun u => u.2.1*u.2.2).sum ≤ Mixture.wcnt (Mixture.uSets Us) D := by
    simp only [Mixture.wcnt,Mixture.uSets,List.map_map,Function.comp_def]
    exact Mixture.sum_le_sum _ _ _ (fun u hu => Nat.mul_le_mul_left _ (demandExact_cost (dem u hu) cov))
  rw [Mixture.swap] at n
  exact Game.ceiling (Q := Q) (Nat.lt_of_lt_of_le big
    (Nat.add_le_add_right (Nat.le_trans n (Mixture.sum_const_le D _ Q loads)) _))


theorem packedExact_link (P : Nat → Prop) (y z X t : Nat) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    (∀ D, Minimal D I → D.length < tau I+t → PackedExact (missed T D) (tau I+t-D.length)) →
    t ≤ linkLoss P y z X := by
  intro V Vs I T force
  have ⟨hi,ht⟩ := sizes V Vs
  have nonempty : ∀ e ∈ I ++ T, e ≠ [] := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact hi e h
    · exact (ht e h).1
  obtain ⟨C,nd,cov,len⟩ := (tau_spec nonempty).1
  obtain ⟨D,E,_,md,ce,s⟩ := MinimalCover.split cov nd
  have eq : tau (I ++ T) = tau I + linkLoss P y z X := link_identity P y z X
  by_cases cheap : D.length < tau I+t
  · have := packedExact_cost (force D md cheap) ce
    omega
  · omega

/-- Overlapping blocks with the sharper test. -/
def PackedX (T : List (List Nat)) (t : Nat) :=
  ∃ (Us : List (List Nat × Nat × Nat)) (Q : Nat),
    (∀ u ∈ Us, DemandX T u.1 u.2.2) ∧ (∀ v, Mixture.load (Mixture.uSets Us) v ≤ Q) ∧
      Q*t < (Us.map fun u => u.2.1*u.2.2).sum + Q

theorem packedExact_of_X {T : List (List Nat)} {t : Nat} (h : PackedX T t) :
    PackedExact T t := by
  obtain ⟨Us,Q,dem,loads,big⟩ := h
  exact ⟨Us,Q,fun u hu => demandExact_of_X (dem u hu),loads,big⟩

theorem packedX_cost {T : List (List Nat)} {D : List Nat} {t : Nat}
    (h : PackedX T t) (cov : Covers D T) : t ≤ D.length :=
  packedExact_cost (packedExact_of_X h) cov

theorem packedX_link (P : Nat → Prop) (y z X t : Nat) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    (∀ D, Minimal D I → D.length < tau I+t → PackedX (missed T D) (tau I+t-D.length)) →
    t ≤ linkLoss P y z X := by
  intro V Vs I T force
  exact packedExact_link P y z X t (fun D md cheap => packedExact_of_X (force D md cheap))

private theorem demand_single {T : List (List Nat)} {e f : List Nat} (hf : f ∈ T)
    (sid : IsCubeSidon A) (out : b ∉ A) (ok : Triple A b e) (sub : f ⊆ b::e) :
    DemandX T f 1 := by
  refine ⟨A,sid,fun h hh => ⟨[b],by simp,by simp,?_⟩⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  refine ⟨out,[e],by simp,Or.inl (by simp; omega),?_⟩
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨ok,f,hf,fun _ h => h,sub⟩

private theorem oriented {T : List (List Nat)} {f : List Nat} (hf : f ∈ T)
    {a b c d : Nat} (sub : f ⊆ [a,b,c,d])
    (ac : a < c) (cd : c ≤ d) (eq : a^3+b^3=c^3+d^3) :
    DemandX T f 1 := by
  have p := Nat.pow_lt_pow_left ac (by decide : 3 ≠ 0)
  have db : d < b := Nat.lt_of_not_ge fun h => by have := Nat.pow_le_pow_left h 3; omega
  by_cases same : c = d
  · subst d
    have sid : IsCubeSidon [a,c] := by
      intro i hi j hj k hk l hl
      simp only [List.mem_cons] at hi hj hk hl
      grind
    refine demand_single hf sid (b := b) (e := [a,c,c]) (by simp; omega)
      ⟨a,by simp,c,by simp,c,by simp,by omega,by omega,rfl⟩ ?_
    intro x hx
    have := sub hx
    simp at this ⊢
    grind
  have q := Nat.pow_lt_pow_left (show c < d by omega) (by decide : 3 ≠ 0)
  have sid : IsCubeSidon [a,c,b] := by
    intro i hi j hj k hk l hl
    simp only [List.mem_cons] at hi hj hk hl
    grind
  refine demand_single hf sid (b := d) (e := [c,a,b]) (by simp; omega)
    ⟨c,by simp,a,by simp,b,by simp,by omega,by omega,rfl⟩ ?_
  intro x hx
  have := sub hx
  simp at this ⊢
  grind

/-- A block may choose its own Sidon set. Every individual conflict,
including one with a doubled slot, is a legal block of value one. -/
theorem demand_row {T : List (List Nat)} {V f : List Nat} (h : f ∈ T) (r : f ∈ rows V) :
    DemandX T f 1 := by
  obtain ⟨a,_,b,_,c,_,d,_,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp r
  rcases Nat.lt_trichotomy a c with ac|ac|ca
  · exact oriented h (fun _ hx => hx) ac cd eq
  · subst c
    exact (ne ⟨rfl,(Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)⟩).elim
  · apply oriented h _ ca ab eq.symm
    intro x hx
    simp at hx ⊢
    grind

theorem packedX_matching {T Q : List (List Nat)} {t : Nat} (m : Matching Q)
    (sub : Q ⊆ T) (row : ∀ e ∈ Q, ∃ V, e ∈ rows V) (big : t ≤ Q.length) :
    PackedX T t := by
  let blocks := fun L : List (List Nat) => L.map (fun e => (e,1,1))
  refine ⟨blocks Q,1,?_,?_,?_⟩
  · intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    obtain ⟨V,r⟩ := row e he
    exact demand_row (sub he) r
  · intro v
    suffices ∀ L, Matching L → Mixture.load (Mixture.uSets (blocks L)) v ≤ 1 ∧
        ((∀ e ∈ L, v ∉ e) → Mixture.load (Mixture.uSets (blocks L)) v = 0) from
      (this Q m).1
    intro L
    induction L with
    | nil => simp [Mixture.load,Mixture.uSets,blocks]
    | cons e L ih =>
      intro ml
      obtain ⟨dis,ml⟩ := List.pairwise_cons.mp ml
      obtain ⟨le,z⟩ := ih ml
      change ((if v ∈ e then 1 else 0) + Mixture.load (Mixture.uSets (blocks L)) v ≤ 1) ∧
        ((∀ f ∈ e::L, v ∉ f) → (if v ∈ e then 1 else 0) +
          Mixture.load (Mixture.uSets (blocks L)) v = 0)
      by_cases vh : v ∈ e
      · rw [ite_eq_left vh,z (fun f hf => dis f hf v vh)]
        exact ⟨by decide,fun g => (g e (.head _) vh).elim⟩
      · simp only [ite_eq_right vh,Nat.zero_add]
        exact ⟨le,fun g => z (fun f hf => g f (.tail _ hf))⟩
  · have ones (L : List (List Nat)) : (L.map (fun _ => 1)).sum = L.length := by
      induction L with
      | nil => rfl
      | cons e L ih => simp [ih,Nat.add_comm]
    simpa [blocks,Function.comp_def,ones] using Nat.lt_succ_of_le big

/-- The unrestricted block test always recovers the adaptive matching
threshold, including the rounded quarter of the actual link loss. -/
theorem packedX_sandwich (P : Nat → Prop) (y z X t : Nat) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    let win := ∀ D, Minimal D I → D.length < tau I+t →
      PackedX (missed T D) (tau I+t-D.length)
    (win → t ≤ linkLoss P y z X) ∧ (Test I T t → win) ∧
      (4*t ≤ linkLoss P y z X + 3 → win) := by
  intro V Vs I T win
  have lift : Test I T t → win := by
    intro test D md cheap
    obtain ⟨Q,m,s,big⟩ := test D md cheap
    refine packedX_matching m s ?_ (by omega)
    intro e he
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp (mem_missed.mp (s he)).1
    exact ⟨b::V,(List.mem_filter.mp h).1⟩
  exact ⟨packedX_link P y z X t,lift,fun h => lift ((link_test P y z X t).2 h)⟩

/-! A bound on the loss attainable with few blocks, even when each
block chooses its own Sidon set and all its optimal pairings. -/

private theorem staircase {α : Type} (f : α → Nat) (t : Nat) (L : List α)
    (many : ∀ h < t, ∃ B : List Nat, B.Nodup ∧ t ≤ h + B.length ∧
      ∀ b ∈ B, h < (L.filter fun x => f x == b).length) :
    t*(t+1) ≤ 2*L.length := by
  induction t generalizing L with
  | zero => simp
  | succ t ih =>
    obtain ⟨B,_,big,top⟩ := many t (by omega)
    obtain ⟨b,hb⟩ : ∃ b, b ∈ B := by
      cases B with
      | nil => simp at big; omega
      | cons b B => exact ⟨b,.head _⟩
    let p := fun x => f x == b
    let K := L.filter fun x => !p x
    have ind : t*(t+1) ≤ 2*K.length := by
      apply ih
      intro h hh
      obtain ⟨C,nd,size,count⟩ := many h (by omega)
      refine ⟨C.erase b,nd.erase _,?_,?_⟩
      · by_cases m : b ∈ C
        · rw [List.length_erase_of_mem m]; omega
        · rw [List.erase_of_not_mem m]; omega
      intro c hc
      have ne : c ≠ b := fun eq => nd.not_mem_erase (eq ▸ hc)
      have eq : (K.filter fun x => f x == c) = (L.filter fun x => f x == c) := by
        unfold K
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases e : f x = c <;> simp [p,e,ne]
      rw [eq]
      exact count c (List.mem_of_mem_erase hc)
    have tip : t < (L.filter p).length := top b hb
    have split : (L.filter p).length + K.length = L.length := Mixture.filter_split' p L
    rw [show (t+1)*(t+1+1) = t*(t+1)+2*(t+1) by grind]
    omega

/-- Only need a conflict on each support, allowing any order or
multiplicity of slots. -/
def Conflicts (X : Nat) (T : List (List Nat)) :=
  ∀ f ∈ T, (∀ a ∈ f, 1 ≤ a ∧ a ≤ X) ∧ ¬ IsCubeSidon f

/-- If a block costs t it must contain at least t(t+1)/2 actual
collisions. Here we charge each one to just its least endpoint. -/
theorem demand_mass {X t : Nat} {T : List (List Nat)} {U : List Nat}
    (valid : Conflicts X T) (dem : DemandExact T U t)
    {L : List Quad} (complete : ∀ q, Good X q → q ∈ L) :
    t*(t+1) ≤ 2 * Mixture.cnt (L.map Quad.a) U := by
  obtain ⟨A,sid,need⟩ := dem
  let owner := fun q : Quad => if q.a ∉ A then q.a else if q.b ∉ A then q.b
    else if q.c ∉ A then q.c else q.d
  let K := L.filter fun q => decide (q.a ∈ U)
  rw [Mixture.cnt,List.filter_map,List.length_map]
  change t*(t+1) ≤ 2*K.length
  apply staircase owner
  intro h hh
  obtain ⟨B,nd,size,wit⟩ := need h hh
  refine ⟨B,nd,size,?_⟩
  intro b hb
  obtain ⟨_,R,_,cost,ok⟩ := wit b hb
  let F := K.filter fun q => owner q == b
  let other := fun q : Quad => if q.a = b then q.c else q.a
  have cov : Covers (F.map other) R := by
    intro e he
    obtain ⟨tr,f,hf,u,s⟩ := ok e he
    have old : e ⊆ A := by
      obtain ⟨x,hx,y,hy,z,hz,_,_,rfl⟩ := tr
      intro v hv
      simp at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    obtain ⟨bounds,fail⟩ := valid f hf
    obtain ⟨q,g,inside⟩ : ∃ q, Good X q ∧ QuadInside f q := by
      apply Classical.byContradiction
      intro neg
      exact fail (cubeSidon_of_avoids_collisions bounds (fun q g i => neg ⟨q,g,i⟩))
    obtain ⟨a,c,d,r⟩ := inside
    have choose (v) (fv : v ∈ f) (n : v ∉ A) : v = b :=
      (List.mem_cons.mp (s fv)).resolve_right (fun ev => n (old ev))
    have own : owner q = b := by
      unfold owner
      split
      · exact choose _ a (by assumption)
      split
      · exact choose _ c (by assumption)
      split
      · exact choose _ d (by assumption)
      apply choose _ r
      intro dr
      have ax : q.a ∈ A := Classical.byContradiction (by assumption)
      have bx : q.b ∈ A := Classical.byContradiction (by assumption)
      have cx : q.c ∈ A := Classical.byContradiction (by assumption)
      exact (sid.no_crossing ax bx cx dr (by unfold Good at g; omega) g.2.1
        (by unfold Good at g; omega)) g.2.2.2.2.2
    have mem : q ∈ F := List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨complete q g,decide_eq_true (u a)⟩,beq_iff_eq.mpr own⟩
    refine ⟨other q,?_,List.mem_map.mpr ⟨q,mem,rfl⟩⟩
    unfold other
    split
    · exact (List.mem_cons.mp (s d)).resolve_left (by have := g.2.1; omega)
    · exact (List.mem_cons.mp (s a)).resolve_left (by assumption)
  have ne : ∀ e ∈ R, e ≠ [] := by
    intro e he
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := (ok e he).1
    simp
  have := (tau_spec ne).2 _ cov
  rw [List.length_map] at this
  exact Nat.lt_of_lt_of_le cost this

private theorem block_cauchy (Us : List (List Nat × Nat × Nat)) {M : Nat} (pos : 0 < M)
    (budget : (Us.map fun u => u.2.1).sum ≤ M) :
    (Us.map fun u => u.2.1*u.2.2).sum ^ 2 ≤
      M * (Us.map fun u => u.2.1*u.2.2^2).sum := by
  have aux (a b : Nat) (L : List (List Nat × Nat × Nat)) :
      2*a*b*(L.map fun u => u.2.1*u.2.2).sum ≤
      a^2*(L.map fun u => u.2.1).sum + b^2*(L.map fun u => u.2.1*u.2.2^2).sum := by
    induction L with
    | nil => simp
    | cons u L ih =>
      have h : 2*a*b*u.2.2 ≤ a^2+b^2*u.2.2^2 := by
        rcases Nat.le_total a (b*u.2.2) with h|h
        · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
          rw [show 2*a*b*u.2.2 = 2*a*(b*u.2.2) by grind,← Nat.mul_pow,e]
          grind
        · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
          rw [e]
          grind
      have := Nat.mul_le_mul_left u.2.1 h
      simp only [List.sum_cons,List.map_cons]
      grind
  let a := (Us.map fun u => u.2.1*u.2.2).sum
  have := aux a M Us
  have := Nat.mul_le_mul_left (a^2) budget
  apply Nat.le_of_mul_le_mul_left _ pos
  unfold a at *
  grind

/-- Budget k limits the total weight divided by the capacity. It allows
arbitrarily many overlapping blocks. The subtraction is due to rounding. -/
theorem packed_budget {X t Q k B : Nat} {T : List (List Nat)}
    {Us : List (List Nat × Nat × Nat)}
    (valid : Conflicts X T) (count : Count (Good X) B)
    (dem : ∀ u ∈ Us, DemandExact T u.1 u.2.2)
    (loads : ∀ v, Mixture.load (Mixture.uSets Us) v ≤ Q)
    (big : Q*t < (Us.map fun u => u.2.1*u.2.2).sum + Q)
    (pos : 0 < Q) (pk : 0 < k) (budget : (Us.map fun u => u.2.1).sum ≤ Q*k) :
    (t-1)^2 ≤ 2*k*B := by
  obtain ⟨L,le,h⟩ := count
  let D := L.map Quad.a
  have mass : (Us.map fun u => u.2.1*u.2.2^2).sum ≤ 2 * Mixture.wcnt (Mixture.uSets Us) D := by
    have mul (K : List (List Nat × Nat × Nat)) :
        2 * Mixture.wcnt (Mixture.uSets K) D =
          (K.map fun u => 2 * (u.2.1 * Mixture.cnt D u.1)).sum := by
      induction K with
      | nil => rfl
      | cons u K ih =>
        simp only [Mixture.wcnt,Mixture.uSets,List.map_cons,List.sum_cons,Nat.mul_add] at *
        rw [ih]
    rw [mul]
    apply Mixture.sum_le_sum
    intro u hu
    have m : u.2.2 * (u.2.2+1) ≤ 2 * Mixture.cnt D u.1 := demand_mass valid (dem u hu) h
    rw [Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by rw [Nat.pow_two]; rw [Nat.mul_add,Nat.mul_one] at m; omega)
  rw [Mixture.swap] at mass
  have d : D.length ≤ B := by simpa [D] using le
  have z := Nat.le_trans mass (Nat.mul_le_mul_left 2 (Nat.le_trans
    (Mixture.sum_const_le D _ Q loads) (Nat.mul_le_mul_left Q d)))
  have top := Nat.le_trans (block_cauchy Us (Nat.mul_pos pos pk) budget)
    (Nat.mul_le_mul_left (Q*k) z)
  have low : Q*(t-1) ≤ (Us.map fun u => u.2.1*u.2.2).sum := by
    rw [Nat.mul_sub,Nat.mul_one]; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) pos)
  rw [← Nat.mul_pow]
  exact Nat.le_trans (Nat.pow_le_pow_left low _) (Nat.le_trans top (Nat.le_of_eq (by grind)))

theorem packed_slope_budget {X t Q k W R : Nat} {T : List (List Nat)}
    {Us : List (List Nat × Nat × Nat)}
    (valid : Conflicts X T) (hx : 0 < X) (divs : FewDivisors (Slopes.bound (2*X)) W)
    (hr : 16*X ≤ R^3)
    (dem : ∀ u ∈ Us, DemandExact T u.1 u.2.2)
    (loads : ∀ v, Mixture.load (Mixture.uSets Us) v ≤ Q)
    (big : Q*t < (Us.map fun u => u.2.1*u.2.2).sum + Q)
    (pos : 0 < Q) (pk : 0 < k) (budget : (Us.map fun u => u.2.1).sum ≤ Q*k) :
    (t-1)^2 ≤ 2*k*(6912*X*R*W^6) :=
  packed_budget valid (Slopes.count hx divs hr) dem loads big pos pk budget

/-- All the surviving rows for the actual layers meet the hypotheses of
`packed_slope_budget`, before or after arbitrary internal deletions. -/
theorem missed_conflicts (P : Nat → Prop) (y z X : Nat) (D : List Nat) :
    Conflicts X (missed (mixed (points (SmallFactors y) X) (chosen P y z X)) D) := by
  intro f hf
  obtain ⟨b,hb,hf⟩ := List.mem_flatMap.mp (mem_missed.mp hf).1
  obtain ⟨W,hw,bw⟩ := List.mem_flatten.mp hb
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
  have pos := (Density.mem.mp (List.mem_filter.mp hd).1).1
  have bd : 1 ≤ b ∧ b ≤ X := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp bw
    obtain ⟨l,r,_⟩ := Density.mem.mp hu
    exact ⟨Nat.mul_pos pos l,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pos).mp r⟩
  have good (x) (hx : x ∈ b::points (SmallFactors y) X) : 1 ≤ x ∧ x ≤ X := by
    rcases List.mem_cons.mp hx with rfl|h
    · exact bd
    obtain ⟨l,r,_⟩ := Density.mem.mp h
    exact ⟨l,r⟩
  obtain ⟨i,hi,j,hj,k,hk,l,hl,⟨ij,kl,eq,ne⟩,rfl⟩ := mem_rows.mp (List.mem_filter.mp hf).1
  constructor
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl <;> apply good <;> assumption
  · intro sid
    exact ne (sid i (by simp) j (by simp) k (by simp) l (by simp) ij kl eq)

/-- Cap the sum of weights in units of the common point capacity.
Zero-cost blocks may be omitted. -/
def Budgeted (T : List (List Nat)) (t k : Nat) :=
  ∃ (Us : List (List Nat × Nat × Nat)) (Q : Nat), 0 < Q ∧
    (Us.map fun u => u.2.1).sum ≤ Q*k ∧
    (∀ u ∈ Us, DemandExact T u.1 u.2.2) ∧ (∀ v, Mixture.load (Mixture.uSets Us) v ≤ Q) ∧
      Q*t < (Us.map fun u => u.2.1*u.2.2).sum + Q

theorem Budgeted.packed {T : List (List Nat)} {t k : Nat} (h : Budgeted T t k) :
    PackedExact T t := by
  obtain ⟨Us,Q,_,_,cert⟩ := h
  exact ⟨Us,Q,cert⟩

def budgetConstant (r : Nat) :=
  ((2*6912)^3 * 128)^r * ((r^r)^(2^r-2)*4^12)^18

/-- Uniform exponent 2/3 + 36/r in the height, times the square root
of the weight budget. Valid for the missed rows at every internal cover. -/
theorem Budgeted.power {T : List (List Nat)} {X t k : Nat}
    (h : Budgeted T t k) (valid : Conflicts X T) (hx : 0 < X) (pk : 0 < k)
    (r : Nat) (pr : 0 < r) :
    (t-1)^(6*r) ≤ budgetConstant r * k^(3*r) * X^(4*r+216) := by
  obtain ⟨Us,Q,pos,budget,dem,loads,big⟩ := h
  obtain ⟨W,_,size,divs⟩ := Alteration.uniform r pr ((4*X)^12)
    (Nat.pow_pos (Nat.mul_pos (by decide) hx))
  obtain ⟨a,lo,hi⟩ := Alteration.floor_root 3 (by decide) (16*X)
  have pa : 0 < a := by
    by_cases zero : a = 0
    · rw [zero] at hi; simp at hi; omega
    · omega
  have up : (a+1)^3 ≤ 128*X := by
    have := Nat.pow_le_pow_left (show a+1 ≤ 2*a by omega) 3
    rw [Nat.mul_pow] at this
    omega
  have dv : FewDivisors (Slopes.bound (2*X)) W := by
    rw [Slopes.bound,← Nat.mul_assoc]
    exact divs
  have e := packed_slope_budget valid hx dv (Nat.le_of_lt hi) dem loads big pos pk budget
  have cub : (t-1)^6 ≤ ((2*6912)^3 * 128) * k^3 * X^4 * W^18 := by
    have e3 := Nat.pow_le_pow_left e 3
    simp only [Nat.mul_pow,← Nat.pow_mul] at e3
    have := Nat.mul_le_mul_right ((2*6912)^3*k^3*X^3*W^18) up
    grind
  have pow := Nat.pow_le_pow_left cub r
  rw [← Nat.pow_mul,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul W,
    Nat.mul_comm 18 r,Nat.pow_mul W,← Nat.pow_mul X,← Nat.pow_mul k] at pow
  rw [Nat.mul_pow,← Nat.mul_assoc] at size
  have d := Nat.pow_le_pow_left size 18
  rw [Nat.mul_pow,← Nat.pow_mul X] at d
  refine Nat.le_trans pow (Nat.le_trans (Nat.mul_le_mul_left _ d) (Nat.le_of_eq ?_))
  rw [Nat.pow_add]
  unfold budgetConstant
  grind

/-- A threshold certified after every cheap minimal D must in particular
pass the budget obstruction at an internal optimum. -/
theorem budgeted_link (P : Nat → Prop) (y z X t k : Nat) (hx : 0 < X) (pk : 0 < k) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    let T := mixed V Vs
    (∀ D, Minimal D I → D.length < tau I+t → Budgeted (missed T D) (tau I+t-D.length) k) →
    t ≤ linkLoss P y z X ∧
      ∀ r : Nat, 0 < r → (t-1)^(6*r) ≤ budgetConstant r * k^(3*r) * X^(4*r+216) := by
  intro V Vs I T force
  refine ⟨packedExact_link P y z X t (fun D md cheap => (force D md cheap).packed),?_⟩
  intro r pr
  by_cases pt : t = 0
  · rw [pt,Nat.zero_sub,Nat.zero_pow (Nat.mul_pos (by decide) pr)]
    exact Nat.zero_le _
  obtain ⟨⟨C,nd,c,l⟩,lb⟩ := tau_spec (sizes V Vs).1
  obtain ⟨D,s,md⟩ := minimal_sub C c nd
  have eq : D.length = tau I := Nat.le_antisymm (Nat.le_trans s.length_le (Nat.le_of_eq l))
    (lb D md.1)
  have h := force D md (by omega)
  rw [eq,Nat.add_sub_cancel_left] at h
  exact h.power (missed_conflicts P y z X D) hx pk r pr

/-! Round 66 (Claude). One-deletion stability of DemandExact and PackedExact,
challenge 3 of LEEME_paraClaude_33. -/

/-- Removing the rows through one point lowers the cover number by at most one. -/
theorem tau_drop {R : List (List Nat)} (ne : ∀ e ∈ R, e ≠ []) (x : Nat) :
    tau R ≤ tau (missed R [x]) + 1 := by
  have ne' : ∀ e ∈ missed R [x], e ≠ [] := fun e he => ne e (mem_missed.mp he).1
  obtain ⟨C,_,cov,len⟩ := (tau_spec ne').1
  have c : Covers (x::C) R := by
    intro e he
    by_cases h : ∀ y ∈ e, y ∉ [x]
    · obtain ⟨v,hv,d⟩ := cov e (mem_missed.mpr ⟨he,h⟩)
      exact ⟨v,hv,List.mem_cons_of_mem _ d⟩
    · apply Classical.byContradiction
      intro no
      apply h
      intro y hy hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact no ⟨y,hy,.head _⟩
  have := (tau_spec ne).2 _ c
  simp only [List.length_cons] at this
  omega

theorem missed_append (T : List (List Nat)) (D E : List Nat) :
    missed T (D ++ E) = missed (missed T D) E := by
  unfold missed
  rw [List.filter_filter]
  congr 1
  funext e
  simp only [List.mem_append, not_or]
  by_cases a : ∀ x ∈ e, x ∉ D <;> by_cases b : ∀ x ∈ e, x ∉ E <;>
    simp_all [forall_and] <;> grind

private theorem keep {T : List (List Nat)} {x b : Nat} {e f : List Nat}
    (hb : b ≠ x) (he : x ∉ e) (hf : f ∈ T) (s : f ⊆ b::e) : f ∈ missed T [x] := by
  refine mem_missed.mpr ⟨hf,fun y hy => ?_⟩
  have := s hy
  simp only [List.mem_singleton]
  rintro rfl
  rcases List.mem_cons.mp this with h|h
  · exact hb h.symm
  · exact he h

private theorem triple_sub {A : List Nat} {b : Nat} {e : List Nat} (t : Triple A b e) :
    ∀ v ∈ e, v ∈ A := by
  obtain ⟨i,hi,j,hj,k,hk,_,_,rfl⟩ := t
  intro v hv
  simp at hv
  rcases hv with rfl|rfl|rfl <;> assumption

/-- One extra deletion lowers the exact block value by at most one. -/
theorem demandExact_drop {T : List (List Nat)} {U : List Nat} {t : Nat}
    (hit : DemandExact T U t) (x : Nat) : DemandExact (missed T [x]) U (t-1) := by
  obtain ⟨A,sid,need⟩ := hit
  refine ⟨A,sid,fun h hh => ?_⟩
  by_cases xa : x ∈ A
  · obtain ⟨B,nd,size,rows⟩ := need (h+1) (by omega)
    refine ⟨B,nd,by omega,fun b hb => ?_⟩
    obtain ⟨out,R,nr,big,tr⟩ := rows b hb
    have bx : b ≠ x := fun e => out (e ▸ xa)
    have ne : ∀ e ∈ R, e ≠ [] := by
      intro e he
      obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := (tr e he).1
      simp
    have drop := tau_drop ne x
    refine ⟨out,missed R [x],nr.filter _,by omega,fun e he => ?_⟩
    obtain ⟨m,k⟩ := mem_missed.mp he
    obtain ⟨ok,f,hf,u,s⟩ := tr e m
    have ex : x ∉ e := fun h => k x h (.head _)
    exact ⟨ok,f,keep bx ex hf s,u,s⟩
  · obtain ⟨B,nd,size,rows⟩ := need h (by omega)
    have len : B.length ≤ (B.erase x).length + 1 := by
      by_cases m : x ∈ B
      · rw [List.length_erase_of_mem m]
        have := List.length_pos_of_mem m
        omega
      · rw [List.erase_of_not_mem m]
        omega
    refine ⟨B.erase x,nd.erase _,by omega,fun b hb => ?_⟩
    have bx : b ≠ x := fun e => by subst e; exact (List.Nodup.not_mem_erase nd) hb
    obtain ⟨out,R,nr,big,tr⟩ := rows b (List.mem_of_mem_erase hb)
    refine ⟨out,R,nr,big,fun e he => ?_⟩
    obtain ⟨ok,f,hf,u,s⟩ := tr e he
    have ex : x ∉ e := fun h => xa (triple_sub ok x h)
    exact ⟨ok,f,keep bx ex hf s,u,s⟩

/-- A deletion outside the block support changes nothing. -/
theorem demandExact_away {T : List (List Nat)} {U : List Nat} {t x : Nat}
    (hit : DemandExact T U t) (xu : x ∉ U) : DemandExact (missed T [x]) U t := by
  obtain ⟨A,sid,need⟩ := hit
  refine ⟨A,sid,fun h hh => ?_⟩
  obtain ⟨B,nd,size,rows⟩ := need h hh
  refine ⟨B,nd,size,fun b hb => ?_⟩
  obtain ⟨out,R,nr,big,tr⟩ := rows b hb
  refine ⟨out,R,nr,big,fun e he => ?_⟩
  obtain ⟨ok,f,hf,u,s⟩ := tr e he
  refine ⟨ok,f,mem_missed.mpr ⟨hf,fun y hy => ?_⟩,u,s⟩
  simp only [List.mem_singleton]
  rintro rfl
  exact xu (u hy)

/-- One extra deletion lowers a packed certificate by at most one: blocks whose
support contains the point lose one unit each, and their total weight is at most Q. -/
theorem packedExact_drop {T : List (List Nat)} {t : Nat} (h : PackedExact T t) (x : Nat) :
    PackedExact (missed T [x]) (t-1) := by
  obtain ⟨Us,Q,dem,loads,big⟩ := h
  let f : List Nat × Nat × Nat → List Nat × Nat × Nat :=
    fun u => if x ∈ u.1 then (u.1,u.2.1,u.2.2-1) else u
  have same : Mixture.uSets (Us.map f) = Mixture.uSets Us := by
    simp only [Mixture.uSets, List.map_map]
    congr 1
    funext u
    simp only [Function.comp_apply, f]
    split <;> rfl
  have step : ∀ L : List (List Nat × Nat × Nat),
      (L.map fun u => u.2.1*u.2.2).sum ≤
        ((L.map f).map fun u => u.2.1*u.2.2).sum + Mixture.load (Mixture.uSets L) x := by
    intro L
    induction L with
    | nil => simp
    | cons u L ih =>
      simp only [List.map_cons, List.sum_cons, Mixture.load, Mixture.uSets] at ih ⊢
      have hu : u.2.1*u.2.2 ≤ (f u).2.1*(f u).2.2 + (if x ∈ u.1 then u.2.1 else 0) := by
        simp only [f]
        split
        · rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ (by dsimp only; omega)
        · omega
      simp only [List.map_map] at ih ⊢
      have := ih
      simp only [Function.comp_def] at this ⊢
      omega
  have key := step Us
  have lx := loads x
  refine ⟨Us.map f,Q,?_,by rw [same]; exact loads,?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    simp only [f]
    split
    · exact demandExact_drop (dem v hv) x
    · next xv => exact demandExact_away (dem v hv) xv
  · cases t with
    | zero =>
      by_cases q : Q = 0
      · subst q
        simp only [Nat.zero_mul, Nat.add_zero] at big lx ⊢
        omega
      · simp; omega
    | succ s =>
      rw [Nat.mul_succ] at big
      simp only [Nat.add_sub_cancel]
      omega

/-- Monotonicity under any list of extra deletions: the excess plus the
certified packed value cannot decrease. This justifies pruning a search
over minimal internal covers by certifying only at a smaller node. -/
theorem packedExact_extend {T : List (List Nat)} {D : List Nat} {t : Nat}
    (h : PackedExact (missed T D) t) (E : List Nat) :
    PackedExact (missed T (D ++ E)) (t - E.length) := by
  induction E generalizing D t with
  | nil => simpa using h
  | cons x E ih =>
    have h1 := packedExact_drop h x
    rw [← missed_append] at h1
    have := ih h1
    rw [List.append_assoc, List.singleton_append] at this
    simpa [Nat.sub_sub, Nat.add_comm] using this

/-- Pruning rule in the form used by the branch checker: a certificate of value
s at a partial internal deletion D gives, for every completion D ++ E with
|D ++ E| < tau I + t, the required value tau I + t - |D ++ E|, provided
tau I + t ≤ |D| + s. -/
theorem packedExact_prune {T : List (List Nat)} {D E : List Nat} {s need : Nat}
    (h : PackedExact (missed T D) s) (enough : need + E.length ≤ s) :
    PackedExact (missed T (D ++ E)) need := by
  have := packedExact_extend h E
  obtain ⟨Us,Q,dem,loads,big⟩ := this
  exact ⟨Us,Q,dem,loads,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) big⟩


/-- Deletions that avoid the support of every block cost nothing. -/
theorem blocks_away {T : List (List Nat)} {Us : List (List Nat × Nat × Nat)} (P : List Nat)
    (dem : ∀ u ∈ Us, DemandExact T u.1 u.2.2) (avoid : ∀ x ∈ P, ∀ u ∈ Us, x ∉ u.1) :
    ∀ u ∈ Us, DemandExact (missed T P) u.1 u.2.2 := by
  induction P generalizing T with
  | nil =>
    intro u hu
    have : missed T [] = T := by simp [missed]
    rw [this]; exact dem u hu
  | cons x P ih =>
    have d1 : ∀ u ∈ Us, DemandExact (missed T [x]) u.1 u.2.2 :=
      fun u hu => demandExact_away (dem u hu) (avoid x (.head _) u hu)
    have := ih d1 (fun y hy u hu => avoid y (List.mem_cons_of_mem _ hy) u hu)
    rw [← missed_append] at this
    simpa using this

/-- The pruning rule of r65_blocks.cpp. At a node D, suppose the explicit blocks
Us certify value s. Every completion E splits as P ++ R where the points of P
(e.g. one point for each of p disjoint projected internal rows, when the
blocks avoid all eligible points of those rows) miss all block supports.
Then the completion still has value s - |R|. -/
theorem packed_prune_split {T : List (List Nat)} {D P R : List Nat} {s need Q : Nat}
    {Us : List (List Nat × Nat × Nat)}
    (dem : ∀ u ∈ Us, DemandExact (missed T D) u.1 u.2.2)
    (loads : ∀ v, Mixture.load (Mixture.uSets Us) v ≤ Q)
    (big : Q*s < (Us.map fun u => u.2.1*u.2.2).sum + Q)
    (avoid : ∀ x ∈ P, ∀ u ∈ Us, x ∉ u.1) (enough : need + R.length ≤ s) :
    PackedExact (missed T (D ++ (P ++ R))) need := by
  have d := blocks_away P dem avoid
  rw [← missed_append] at d
  have h : PackedExact (missed T (D ++ P)) s := ⟨Us,Q,d,loads,big⟩
  have := packedExact_prune h enough
  rwa [List.append_assoc] at this

end OneOut

/-! Kernel-checked prime-layer certificates. -/
namespace Verified
open LayerCheck

theorem children_eq (y z X : Nat) : children y z X = chosen Prime y z X := by
  classical
  unfold children chosen tags points
  rw [List.filter_filter]
  have h : (fun d => decide (y < d ∧ d ≤ z) && prime d) =
      (fun d => pick Prime d && @decide (RoughPart y d ∧ SmallFactors z d) (Classical.propDecidable _)) := by
    funext d
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq,isPrime,pick]
    constructor
    · rintro ⟨⟨lo,hi⟩,hp⟩
      have := hp.1
      refine ⟨⟨by omega,hp⟩,fun p a b => ?_,fun p a b => ?_⟩
      · rwa [a.eq hp b]
      · rwa [a.eq hp b]
    · rintro ⟨⟨_,hp⟩,r,s⟩
      exact ⟨⟨r d hp (Nat.dvd_refl _),s d hp (Nat.dvd_refl _)⟩,hp⟩
  rw [h]
  simp only [smooth_eq]
  rfl

theorem row {e V : List Nat} (a : conflict e = true) (b : e ⊆ V) : e ∈ rows V := by
  unfold conflict at a
  split at a
  · next i j k l =>
    exact mem_rows.mpr ⟨i,b (by simp),j,b (by simp),k,b (by simp),l,b (by simp),
      of_decide_eq_true a,rfl⟩
  · contradiction

theorem holds (V : List Nat) (Vs : Branch.Rows) (e : List Nat)
    (h : inside V Vs e = true) : e ∈ internal V Vs := by
  rw [inside,Bool.and_eq_true,decide_eq_true_eq] at h
  apply List.mem_append.mpr
  rcases h.2 with a|⟨W,b,c⟩
  · exact Or.inl (row h.1 a)
  · exact Or.inr (List.mem_flatMap.mpr ⟨W,b,row h.1 c⟩)

theorem crosses (V : List Nat) (Vs : Branch.Rows) (e : List Nat)
    (h : cross V Vs e = true) : e ∈ mixed V Vs := by
  rw [cross,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,b,c,d,f⟩ := h
  exact List.mem_flatMap.mpr ⟨b,d,List.mem_filter.mpr ⟨row a f,decide_eq_true c⟩⟩

/-- Each unit of the adaptive fractional packing uses a one-row
block, with the original endpoints even in the exclusion branches. -/
theorem wins_packed {V D : List Nat} {Vs : Branch.Rows} {k : Nat}
    (w : Branch.Wins (mixed V Vs) D k) : OneOut.PackedX (missed (mixed V Vs) D) k := by
  obtain ⟨L,Q,sub,loads,big⟩ := w
  refine ⟨L.map (fun u => (u.1,u.2,1)),Q,?_,?_,?_⟩
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    have m := sub p hp
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp (mem_missed.mp m).1
    exact OneOut.demand_row m (List.mem_filter.mp h).1
  · simpa [Mixture.uSets,Function.comp_def] using loads
  · simpa [Function.comp_def] using big

theorem tree_loss {y z X t : Nat} {tree : Branch.Tree}
    (check : Branch.check (inside (smooth y X) (children y z X))
      (cross (smooth y X) (children y z X)) tree [] []
      (tau (internal (smooth y X) (children y z X))+t) = true) :
    t ≤ linkLoss Prime y z X := by
  rw [smooth_eq,children_eq] at check
  apply OneOut.packedX_link
  intro D md _
  exact wins_packed (Branch.certify (holds _ _) (crosses _ _) check md.1)

theorem lower_internal {V : List Nat} {Vs : Branch.Rows} {tree : Branch.Tree} {b : Nat}
    (check : Branch.check (inside V Vs) (fun _ => false) tree [] [] b = true) :
    b ≤ tau (internal V Vs) := by
  obtain ⟨D,_,cov,len⟩ := (tau_spec (sizes V Vs).1).1
  obtain ⟨L,Q,h,_,big⟩ := Branch.certify (T := []) (holds _ _) (by simp) check cov
  have z : L = [] := by
    cases L with
    | nil => rfl
    | cons u L => exact (List.not_mem_nil (mem_missed.mp (h u (.head _))).1).elim
  rw [z,List.map_nil,List.sum_nil,Nat.zero_add,len] at big
  by_cases a : b ≤ tau (internal V Vs)
  · exact a
  · have := Nat.mul_le_mul_left Q (show 1 ≤ b - tau (internal V Vs) by omega)
    rw [Nat.mul_one] at this
    omega

private theorem tested {V : List Nat} (h : test V = true) : IsCubeSidon V :=
  SortCheck.sidon_of_check 20 (Bool.and_eq_true _ _ |>.mp h).1 (Bool.and_eq_true _ _ |>.mp h).2

theorem upper_internal {V D : List Nat} {Vs : Branch.Rows} (h : LayerCheck.separate V Vs D = true) :
    tau (internal V Vs) ≤ D.length := by
  rw [LayerCheck.separate,Bool.and_eq_true,List.all_eq_true] at h
  apply (tau_spec (sizes V Vs).1).2
  refine covers_append.mpr ⟨remove_rows.mpr (tested h.1),fun e he => ?_⟩
  obtain ⟨W,hw,r⟩ := List.mem_flatMap.mp he
  exact remove_rows.mpr (tested (h.2 W hw)) e r

private theorem extend {A B mods : List Nat} {b : Nat} (a : test A = true)
    (s : separated A B mods = true) (hb : b ∈ B) : IsCubeSidon (b::A) := by
  simp only [separated,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at s
  have diff (x) (hx : x ∈ b::A) (i j) (hi : i ∈ A) (hj : j ∈ A) (ord : i ≤ j) :
      x^3+b^3 ≠ i^3+j^3 := by
    intro eq
    have m : i^3+j^3 ∈ SortCheck.sums A := (SortCheck.sums_perm A).mem_iff.mpr
      (List.mem_map.mpr ⟨(i,j),SortCheck.mem_pairs (Bool.and_eq_true _ _ |>.mp a).1 hi hj ord,rfl⟩)
    have t := s.2 b hb x hx
    rw [eq,s.1 _ m] at t
    contradiction
  intro i hi j hj k hk l hl ij kl eq
  have cn (u v : Nat) (h : u^3 = v^3) := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp h
  have splitPair (u v : Nat) (h : u ∈ b::A) (g : v ∈ b::A) :
      (u = b ∨ v = b) ∨ (u ∈ A ∧ v ∈ A) := by
    simp only [List.mem_cons] at h g
    grind
  rcases splitPair i j hi hj with (rfl|rfl)|⟨a1,a2⟩ <;>
    rcases splitPair k l hk hl with (e|e)|⟨a3,a4⟩
  · subst k; exact ⟨rfl,cn _ _ (by omega)⟩
  · subst l; have := cn j k (by omega); omega
  · exact (diff j hj _ _ a3 a4 kl (by omega)).elim
  · subst k; have := cn i l (by omega); omega
  · subst l; exact ⟨cn _ _ (by omega),rfl⟩
  · exact (diff i hi _ _ a3 a4 kl eq).elim
  · subst k; exact (diff l hl _ _ a1 a2 ij (by omega)).elim
  · subst l; exact (diff k hk _ _ a1 a2 ij eq.symm).elim
  · exact tested a _ a1 _ a2 _ a3 _ a4 ij kl eq

theorem upper_joint {V D mods : List Nat} {Vs : Branch.Rows}
    (h : LayerCheck.separate V Vs D = true)
    (s : separated (remove V D) (remove Vs.flatten D) mods = true) :
    tau (internal V Vs ++ mixed V Vs) ≤ D.length := by
  rw [LayerCheck.separate,Bool.and_eq_true,List.all_eq_true] at h
  have ne : ∀ e ∈ internal V Vs ++ mixed V Vs, e ≠ [] := fun e he =>
    (List.mem_append.mp he).elim ((sizes V Vs).1 e) (fun m => ((sizes V Vs).2 e m).1)
  apply (tau_spec ne).2 D
  refine remove_joint.mpr ⟨tested h.1,fun W hw => ⟨tested (h.2 W hw),fun b hb => ?_⟩⟩
  obtain ⟨bw,bd⟩ := List.mem_filter.mp hb
  exact List.mem_filter.mpr ⟨bw,decide_eq_true (extend h.1 s
    (List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨W,hw,bw⟩,bd⟩))⟩

open Layer300

/-- The internal cover number at the full prime-layer node, including
the internal rows of all 25 new children. -/
theorem internal300 : tau (internal V Vs) = 20 := by
  have up := upper_internal upperInternal
  rw [Layer300.sizes.1] at up
  exact Nat.le_antisymm up (lower_internal lowerInternal)

/-- Just the answer at 18 suffices to select a fractional row packing. -/
theorem adaptive300 (D' : List Nat) (cov : Covers D' (internal V Vs)) :
    Branch.Wins (mixed V Vs) D' (27-D'.length) :=
  Branch.certify (holds V Vs) (crosses V Vs) lowerJoint cov

theorem packed300 (D' : List Nat) (cov : Covers D' (internal V Vs)) :
    OneOut.PackedX (missed (mixed V Vs) D') (27-D'.length) :=
  wins_packed (adaptive300 D' cov)

/-- The absolute joint cost, with all one-outsider rows and doubles. -/
theorem joint300 : tau (internal V Vs ++ mixed V Vs) = 27 := by
  have up := upper_joint upperJoint Layer300.links
  rw [Layer300.sizes.2.1] at up
  have ne : ∀ e ∈ internal V Vs ++ mixed V Vs, e ≠ [] := fun e he =>
    (List.mem_append.mp he).elim ((LinkCover.sizes V Vs).1 e)
      (fun m => ((LinkCover.sizes V Vs).2 e m).1)
  obtain ⟨G,nd,cov,len⟩ := (tau_spec ne).1
  obtain ⟨D',E,_,md,ce,s⟩ := MinimalCover.split cov nd
  have := OneOut.packedX_cost (packed300 D' md.1) ce
  omega

/-- No hypothesis on the maximizing old Sidon list. -/
theorem linkLoss300 : linkLoss Prime 11 121 300 = 7 := by
  have h := link_identity Prime 11 121 300
  dsimp only at h
  rw [← smooth_eq,← children_eq] at h
  rw [← show V = smooth 11 300 from rfl,← show Vs = children 11 121 300 from rfl,
    joint300,internal300] at h
  omega

end Verified

/-! Choose the mixed rows after seeing only the old Sidon list. -/
namespace Capped
open Mixture LayerCheck

abbrev Picks := List (Nat × List Nat)
def centers (L : Picks) := L.map (·.1)
def degree (L : Picks) := Mixture.load (L.map fun u => (u.2,1))

/-- Each selected outsider has a witness on at most three old points.
The bound K is on incidences, so repeats in a witness count only once. -/
def Legal (A B : List Nat) (K : Nat) (L : Picks) :=
  (centers L).Nodup ∧ centers L ⊆ B ∧
  (∀ u ∈ L, u.2 ⊆ A ∧ u.2.length ≤ 3 ∧ ¬ IsCubeSidon (u.1::u.2)) ∧
  ∀ x, degree L x ≤ K

def Maximal (A B : List Nat) (K : Nat) (L : Picks) :=
  Legal A B K L ∧ ∀ u, ¬ Legal A B K (u::L)

theorem size {A B : List Nat} {K : Nat} {L : Picks} (h : Legal A B K L) :
    L.length ≤ B.length := by simpa [centers] using h.1.length_le_of_subset h.2.1

theorem maximal_exists (A B : List Nat) (K : Nat) : ∃ L, Maximal A B K L := by
  let p n := ∃ L, Legal A B K L ∧ B.length - L.length = n
  have he : ∃ n, p n := ⟨_,[],by simp [Legal,centers,degree,Mixture.load],rfl⟩
  obtain ⟨_,⟨L,good,rfl⟩,le⟩ := Divisors.least he
  refine ⟨L,good,fun u more => ?_⟩
  have := le _ ⟨u::L,more,rfl⟩
  have := size more
  simp only [List.length_cons] at *
  omega

private theorem witness {A : List Nat} {b : Nat} (sid : IsCubeSidon A)
    (bad : ¬ IsCubeSidon (b::A)) :
    ∃ S : List Nat, S ⊆ A ∧ S.length ≤ 3 ∧ ¬ IsCubeSidon (b::S) := by
  have h : ¬ Covers [] (rows (b::A)) := by
    rw [remove_rows,remove,List.filter_eq_self.mpr (by simp)]
    exact bad
  obtain ⟨e,he⟩ : ∃ e, e ∈ rows (b::A) := Classical.byContradiction
    (fun no => h (fun f hf => (no ⟨f,hf⟩).elim))
  obtain ⟨i,hi,j,hj,k,hk,l,hl,⟨ij,kl,eq,ne⟩,rfl⟩ := mem_rows.mp he
  let R := [i,j,k,l]
  have sub : R ⊆ b::A := by simp [List.subset_def,R]; grind
  have br : b ∈ R := by
    apply Classical.byContradiction
    intro m
    have old (x) (hx : x ∈ R) := (List.mem_cons.mp (sub hx)).resolve_left (fun e => m (e ▸ hx))
    exact ne (sid _ (old i (.head _)) _ (old j (by simp [R])) _
      (old k (by simp [R])) _ (old l (by simp [R])) ij kl eq)
  let S := R.filter (fun x => decide (x ≠ b))
  have lift (x) (hx : x ∈ R) : x ∈ b::S := by
    by_cases c : x = b
    · simp [c]
    · exact .tail _ (List.mem_filter.mpr ⟨hx,decide_eq_true c⟩)
  refine ⟨S,?_,?_,fun a => ne (a _ (lift i (.head _)) _ (lift j (by simp [R])) _
    (lift k (by simp [R])) _ (lift l (by simp [R])) ij kl eq)⟩
  · intro x hx
    obtain ⟨m,n⟩ := List.mem_filter.mp hx
    exact (List.mem_cons.mp (sub m)).resolve_left (of_decide_eq_true n)
  · have u : b ∈ R.filter (fun x => !decide (x ≠ b)) :=
      List.mem_filter.mpr ⟨br,by simp⟩
    have := List.length_pos_of_mem u
    have t := filter_split (fun x => decide (x ≠ b)) R
    rw [show R.length = 4 from rfl] at t
    unfold S
    omega

/-- Only outsiders with a chosen witness are forbidden in this price. -/
noncomputable def quoteLoss (V : List Nat) (Vs : List (List Nat)) (A : List Nat) (L : Picks) :=
  opt V + (Vs.map opt).sum -
    (A.length + (Vs.map (fun W => opt (remove W (centers L)))).sum)

private theorem compare {Vs : List (List Nat)} {f g : List Nat → List Nat}
    (h : ∀ W ∈ Vs, f W ⊆ g W) :
    (Vs.map fun W => opt (f W)).sum ≤ (Vs.map fun W => opt (g W)).sum :=
  sum_le_sum _ _ _ (fun W hw => mono (h W hw))

theorem quote_le {A V : List Nat} {Vs : List (List Nat)} {K : Nat} {L : Picks}
    (h : Legal A Vs.flatten K L) : quoteLoss V Vs A L ≤ fee V Vs A := by
  have le := compare (Vs := Vs) (f := adm A) (g := fun W => remove W (centers L)) (by
    intro W _ b hb
    obtain ⟨m,n⟩ := List.mem_filter.mp hb
    refine List.mem_filter.mpr ⟨m,?_⟩
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    intro c
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp c
    have a : IsCubeSidon (u.1::A) := of_decide_eq_true n
    exact ((h.2.2.1 u hu).2.2)
      (a.subset (List.cons_subset_cons _ (h.2.2.1 u hu).1)))
  unfold quoteLoss fee
  omega

private theorem count {A B S : List Nat} {K : Nat} {L : Picks} (h : Legal A B K L)
    (nd : S.Nodup) (hs : ∀ x ∈ S, K ≤ degree L x) :
    K*S.length ≤ 3*L.length := by
  let G := L.map fun u => (u.2,1)
  have f : (S.map fun _ => K).sum ≤ wcnt G S := by
    rw [swap]
    exact sum_le_sum _ _ _ hs
  have u : wcnt G S ≤ (L.map fun _ => 3).sum := by
    simp only [wcnt,G,List.map_map,Function.comp_def,Nat.one_mul]
    apply sum_le_sum
    intro v hv
    have m : (S.filter fun x => decide (x ∈ v.2)) ⊆ v.2 :=
      fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    exact Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter _) m) (h.2.2.1 v hv).2.1
  simpa only [List.map_const', List.sum_replicate_nat, Nat.mul_comm] using Nat.le_trans f u

theorem error {A V : List Nat} {Vs : List (List Nat)} {K : Nat} {L : Picks}
    (a : OldChoice V A) (h : Maximal A Vs.flatten K L) :
    K * charge V Vs ≤ K * quoteLoss V Vs A L + 3 * L.length := by
  let p := fun x => decide (K ≤ degree L x)
  let S := A.filter p
  let A' := A.filter (fun x => !p x)
  have bound : K*S.length ≤ 3*L.length := count h.1 (a.1.filter _) (by
    intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2)
  have sub : A' ⊆ A := List.filter_sublist.subset
  have good : OldChoice V A' := ⟨a.1.filter _,List.Subset.trans sub a.2.1,a.2.2.subset sub⟩
  have le := compare (Vs := Vs) (f := fun W => remove W (centers L)) (g := adm A') (by
    intro W hw b hb
    obtain ⟨bw,bc⟩ := List.mem_filter.mp hb
    have no : b ∉ centers L := by simpa using bc
    refine List.mem_filter.mpr ⟨bw,decide_eq_true ?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨R,r,len,n⟩ := witness good.2.2 bad
    apply h.2 (b,R)
    refine ⟨List.nodup_cons.mpr ⟨no,h.1.1⟩,?_,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with e|m
      · exact e.symm ▸ List.mem_flatten.mpr ⟨W,hw,bw⟩
      · exact h.1.2.1 m
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact ⟨List.Subset.trans r sub,len,n⟩
      · exact h.1.2.2.1 u m
    · intro x
      change (if x ∈ R then 1 else 0) + degree L x ≤ K
      by_cases m : x ∈ R
      · have d : degree L x < K := by simpa [p] using (List.mem_filter.mp (r m)).2
        rw [ite_eq_left m]; omega
      · rw [ite_eq_right m,Nat.zero_add]
        exact h.1.2.2.2 x)
  have sz : S.length + A'.length = A.length := filter_split p A
  have val : charge V Vs ≤ quoteLoss V Vs A L + S.length := by
    have := (charge_spec V Vs).2 A' good
    unfold quoteLoss fee at *
    omega
  have := Nat.mul_le_mul_left K val
  rw [Nat.mul_add] at this
  omega

/-- A quota that must survive any old choice, evaluated before any new
child is optimized. Even an arbitrary maximal assignment suffices. -/
def Forcing (V : List Nat) (Vs : List (List Nat)) (K t : Nat) :=
  ∀ A, OldChoice V A → ∀ L, Maximal A Vs.flatten K L → t ≤ quoteLoss V Vs A L

theorem sandwich (V : List Nat) (Vs : List (List Nat)) (K t : Nat) :
    (Forcing V Vs K t → t ≤ charge V Vs) ∧
    (K*t + 3*Vs.flatten.length ≤ K*charge V Vs → 0 < K → Forcing V Vs K t) := by
  constructor
  · intro force
    obtain ⟨A,a,eq⟩ := (charge_spec V Vs).1
    obtain ⟨L,m⟩ := maximal_exists A Vs.flatten K
    have le := quote_le (V := V) m.1
    exact Nat.le_trans (force A a L m) (Nat.le_trans le (Nat.le_of_eq eq))
  · intro big pos A a L m
    have u := error a m
    have := Nat.mul_le_mul_left 3 (size m.1)
    exact Nat.le_of_mul_le_mul_left (by omega) pos

theorem degree_le (L : Picks) (x : Nat) : degree L x ≤ L.length := by
  induction L with
  | nil => simp [degree, Mixture.load]
  | cons u L ih =>
    change (if x ∈ u.2 then 1 else 0) + degree L x ≤ L.length + 1
    split <;> omega

/-- With cap at least the number of new points the cap never binds:
every unselected new point is individually admissible beside A. -/
theorem full_admissible {A : List Nat} {Vs : List (List Nat)} {K : Nat} {L : Picks}
    (sid : IsCubeSidon A) (h : Maximal A Vs.flatten K L) (big : Vs.flatten.length ≤ K)
    {W : List Nat} (hw : W ∈ Vs) {b : Nat} (bw : b ∈ W) (no : b ∉ centers L) :
    IsCubeSidon (b::A) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨R,r,len,n⟩ := witness sid bad
  have nd : (b :: centers L).Nodup := List.nodup_cons.mpr ⟨no,h.1.1⟩
  have sub : b :: centers L ⊆ Vs.flatten := by
    intro v hv
    rcases List.mem_cons.mp hv with e|m
    · exact e.symm ▸ List.mem_flatten.mpr ⟨W,hw,bw⟩
    · exact h.1.2.1 m
  have ln := nd.length_le_of_subset sub
  simp only [List.length_cons, centers, List.length_map] at ln
  apply h.2 (b,R)
  refine ⟨nd,sub,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact ⟨r,len,n⟩
    · exact h.1.2.2.1 u m
  · intro x
    change (if x ∈ R then 1 else 0) + degree L x ≤ K
    have := degree_le L x
    split <;> omega

/-- Large caps recover the original fee exactly, for every maximal list. -/
theorem quote_eq_fee {A V : List Nat} {Vs : List (List Nat)} {K : Nat} {L : Picks}
    (a : OldChoice V A) (h : Maximal A Vs.flatten K L) (big : Vs.flatten.length ≤ K) :
    quoteLoss V Vs A L = fee V Vs A := by
  have le := quote_le (V := V) h.1
  have ge := compare (Vs := Vs) (f := fun W => remove W (centers L)) (g := adm A) (by
    intro W hw b hb
    obtain ⟨bw,bc⟩ := List.mem_filter.mp hb
    have no : b ∉ centers L := by simpa using bc
    exact List.mem_filter.mpr ⟨bw,decide_eq_true (full_admissible a.2.2 h big hw bw no)⟩)
  have le2 := compare (Vs := Vs) (f := adm A) (g := fun W => remove W (centers L)) (by
    intro W _ b hb
    obtain ⟨m,n⟩ := List.mem_filter.mp hb
    refine List.mem_filter.mpr ⟨m,?_⟩
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    intro c
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp c
    have s : IsCubeSidon (u.1::A) := of_decide_eq_true n
    exact ((h.1.2.2.1 u hu).2.2)
      (s.subset (List.cons_subset_cons _ (h.1.2.2.1 u hu).1)))
  unfold quoteLoss fee
  omega

/-- Hence for large caps the forcing test is exactly the original loss. -/
theorem forcing_large (V : List Nat) (Vs : List (List Nat)) (K t : Nat)
    (big : Vs.flatten.length ≤ K) : Forcing V Vs K t ↔ t ≤ charge V Vs := by
  constructor
  · exact (sandwich V Vs K t).1
  · intro le A a L m
    rw [quote_eq_fee a m big]
    exact Nat.le_trans le ((charge_spec V Vs).2 A a)

end Capped

/-- The rational mixed program gives a rounded lower bound on the actual
link loss, using single rows as the adaptive packing blocks. -/
theorem mixed_link (P : Nat → Prop) (y z X s d t : Nat) (hd : 0 < d)
    (round : d*t < s+d) :
    let V := points (SmallFactors y) X
    let Vs := chosen P y z X
    let I := internal V Vs
    Fractional.MixedBound I (mixed V Vs) (d*tau I+s) d → t ≤ linkLoss P y z X := by
  intro V Vs I lb
  apply OneOut.packedX_link
  intro D h _
  exact Verified.wins_packed (Fractional.wins hd lb
    (by change d * (tau I + t) < _; rw [Nat.mul_add]; omega) h.2.1 h.1)

/-! Counts on a refinement of the prime layers. -/
namespace Quota
open LayerCheck Mixture

/-- Count actual old members and individually admissible outsiders.
The test requires no optimization in a new child. -/
def room (V A U : List Nat) : Nat :=
  (U.filter fun x => decide ((x ∈ V → x ∈ A) ∧ IsCubeSidon (x::A))).length

def deficit (V A : List Nat) (parts : List (List Nat)) (k : Nat)
    (target : List Nat → Nat) :=
  (parts.map fun U => target U - k * room V A U).sum

noncomputable def error (parts : List (List Nat)) (k : Nat) (target : List Nat → Nat) :=
  (parts.map fun U => target U - k * opt U).sum

/-- Charge a deficit only in parts with too few available points.
The refinement cost and intrinsic quota errors must both be paid. -/
theorem refine_bound {V : List Nat} {Vs parts : List (List Nat)}
    (nd : (V ++ Vs.flatten).Nodup) (cov : V ++ Vs.flatten ⊆ parts.flatten)
    (fine : ∀ U ∈ parts, U ⊆ V ∨ ∃ W ∈ Vs, U ⊆ W)
    (k : Nat) (target : List Nat → Nat) :
    ∃ A, OldChoice V A ∧
      deficit V A parts k target + k * (opt V + (Vs.map opt).sum) ≤
        k * (charge V Vs + (parts.map opt).sum) + error parts k target := by
  let G := V ++ Vs.flatten
  have ne : ∀ e ∈ internal V Vs ++ mixed V Vs, e ≠ [] :=
    fun e he => (List.mem_append.mp he).elim ((LinkCover.sizes V Vs).1 e)
      (fun h => ((LinkCover.sizes V Vs).2 e h).1)
  obtain ⟨D,_,hD,len⟩ := (tau_spec ne).1
  obtain ⟨old,ch⟩ := remove_joint.mp hD
  let A := remove V D
  let B := remove G D
  have nb : B.Nodup := nd.filter _
  have sub : B ⊆ G := List.filter_sublist.subset
  have mem {x} (hx : x ∈ B) {U : List Nat} (m : x ∈ U) : x ∈ remove U D :=
    List.mem_filter.mpr ⟨m,(List.mem_filter.mp hx).2⟩
  have sid (x) (hx : x ∈ B) : IsCubeSidon (x::A) := by
    rcases List.mem_append.mp (sub hx) with a|b
    · exact old.subset (List.cons_subset.mpr ⟨mem hx a,fun _ h => h⟩)
    · obtain ⟨W,hw,m⟩ := List.mem_flatten.mp b
      exact of_decide_eq_true (List.mem_filter.mp ((ch W hw).2 (mem hx m))).2
  have size : G.length ≤ B.length + D.length := by
    have le : (G.filter (fun x => decide (x ∈ D))).length ≤ D.length :=
      List.Nodup.length_le_of_subset (nd.filter _) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have sp := MinimalCover.filter_split (fun x => decide (x ∈ D)) G
    unfold B remove
    omega
  have covered : B.length ≤ (parts.map (fun U => cnt B U)).sum := by
    have h := count_cover [] parts B (fun _ hx => Or.inr (List.mem_flatten.mp (cov (sub hx))))
    rw [List.filter_eq_nil_iff.mpr (by simp : ∀ x ∈ B, ¬decide (x ∈ ([] : List Nat)) = true),List.length_nil,Nat.zero_add] at h
    exact h
  have each (U) (hu : U ∈ parts) : cnt B U ≤ room V A U ∧ cnt B U ≤ opt U := by
    let L := B.filter (fun x => decide (x ∈ U))
    have hb : L ⊆ B := List.filter_sublist.subset
    have su : L ⊆ U := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have n : L.Nodup := nb.filter _
    refine ⟨n.length_le_of_subset (fun x hx => List.mem_filter.mpr
      ⟨su hx,decide_eq_true ⟨fun m => mem (hb hx) m,sid x (hb hx)⟩⟩),bound n su ?_⟩
    rcases fine U hu with s|⟨W,hw,s⟩
    · exact old.subset (fun _ hx => mem (hb hx) (s (su hx)))
    · exact (ch W hw).1.subset (fun _ hx => mem (hb hx) (s (su hx)))
  have add (R : List (List Nat)) (hr : R ⊆ parts) :
      deficit V A R k target + k * (R.map (fun U => cnt B U)).sum ≤
        k * (R.map opt).sum + error R k target := by
    induction R with
    | nil => simp [deficit,error]
    | cons U R ih =>
      have h := ih (fun _ m => hr (.tail _ m))
      have u := Nat.mul_le_mul_left k (each U (hr (.head _))).1
      have v := Nat.mul_le_mul_left k (each U (hr (.head _))).2
      simp only [deficit,error,List.map_cons,List.sum_cons,Nat.mul_add] at h ⊢
      omega
  refine ⟨A,⟨(List.nodup_append.mp nd).1.filter _,List.filter_sublist.subset,old⟩,?_⟩
  have joint := joint_identity nd
  change _ = G.length + _ at joint
  have l : opt V + (Vs.map opt).sum ≤ charge V Vs + (parts.map (fun U => cnt B U)).sum := by
    omega
  have u := Nat.mul_le_mul_left k l
  have v := add parts (fun _ m => m)
  rw [Nat.mul_add k (charge V Vs)] at u ⊢
  omega

noncomputable def parts (u X : Nat) :=
  (points (RoughPart u) X).map (layer u X)

theorem parts_total (u X : Nat) :
    ((parts u X).map opt).sum = relaxed u X := by
  unfold parts relaxed RoughSums.total
  rw [List.map_map,List.map_congr_left (g := fun d => full u (X/d)) (by
    intro d hd; exact opt_layer (Density.mem.mp hd).1 u X)]

private theorem in_range {u X d x : Nat} (hd : 0 < d) (h : x ∈ layer u X d) :
    0 < x ∧ x ≤ X ∧ d ∣ x := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨pv,le,_⟩ := Density.mem.mp hv
  exact ⟨Nat.mul_pos hd pv,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp le,
    Nat.dvd_mul_right _ _⟩

private theorem covers_prefix {X x : Nat} (u : Nat) (px : 0 < x) (le : x ≤ X) :
    x ∈ (parts u X).flatten := by
  obtain ⟨d,v,rfl,rd,sv⟩ := FiniteSlices.split u px
  have pd := Nat.pos_of_mul_pos_right px
  have pv := Nat.pos_of_mul_pos_left px
  exact List.mem_flatten.mpr ⟨layer u X d,List.mem_map.mpr ⟨d,
    Density.mem.mpr ⟨pd,Nat.le_trans (Nat.le_mul_of_pos_right _ pv) le,rd⟩,rfl⟩,
    List.mem_map.mpr ⟨v,Density.mem.mpr ⟨pv,(Nat.le_div_iff_mul_le pd).mpr
      (by rwa [Nat.mul_comm]),sv⟩,rfl⟩⟩

private theorem small_quot {y X p v : Nat} (sq : X ≤ y*y) (big : y < p)
    (le : p*v ≤ X) : v ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
  exact Nat.le_trans le (Nat.le_trans sq (Nat.mul_le_mul_right y (by omega)))

private theorem coarse_total {X y : Nat} (pos : 0 < X) (sq : X ≤ y*y) :
    opt (points (SmallFactors y) X) + ((chosen Prime y (y*y) X).map opt).sum =
      relaxed y X := by
  have eq : tags y (y*y) X = points (RoughPart y) X := by
    unfold tags points
    apply List.filter_congr
    intro n hn
    obtain ⟨pn,le⟩ := List.mem_range'_1.mp hn
    have sm : SmallFactors (y*y) n := fun _ _ dv => Nat.le_trans (Nat.le_of_dvd pn dv) (by omega)
    simp [sm]
  have no : (tags y (y*y) X).filter (pick (fun d => ¬ Prime d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd bad
    obtain ⟨pd,le,rd,_⟩ := Density.mem.mp hd
    have ⟨ne,np⟩ : d ≠ 1 ∧ ¬ Prime d := by simpa [pick] using bad
    obtain ⟨p,hp,dv⟩ := Representative.factor (show 1 < d by omega)
    have big := rd p hp dv
    obtain ⟨v,rfl⟩ := dv
    have hi := small_quot sq big le
    have pv := Nat.pos_of_mul_pos_left pd
    by_cases h : 1 < v
    · obtain ⟨q,hq,dv⟩ := Representative.factor h
      have := rd q hq (Nat.dvd_trans dv (Nat.dvd_mul_left _ _))
      have := Nat.le_of_dvd pv dv
      omega
    · rw [show v = 1 by omega,Nat.mul_one] at np
      exact np hp
  have perm := layer_partition Prime y (y*y) pos
  rw [no,List.append_nil] at perm
  rw [← parts_total,parts,← eq, (perm.map (layer y X) |>.map opt).sum_nat]
  simp only [List.map_cons,List.sum_cons,opt_layer Nat.zero_lt_one,Nat.div_one,chosen,full]

/-- At heights through y² each refined part is contained in the old layer
or in a genuine prime child. The extra charge is precisely the cost of
passing from cutoff u to y, plus intrinsic quota errors. -/
theorem prime_bound {X y u : Nat} (pos : 0 < X) (sq : X ≤ y*y) (uy : u ≤ y)
    (k : Nat) (target : List Nat → Nat) :
    let V := points (SmallFactors y) X
    ∃ A, OldChoice V A ∧ deficit V A (parts u X) k target ≤
      k * (linkLoss Prime y (y*y) X + paid lossAt X u y) + error (parts u X) k target := by
  intro V
  let Vs := chosen Prime y (y*y) X
  have cov : V ++ Vs.flatten ⊆ (parts u X).flatten := by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · obtain ⟨px,le,_⟩ := Density.mem.mp a
      exact covers_prefix u px le
    · obtain ⟨W,hw,xw⟩ := List.mem_flatten.mp b
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
      obtain ⟨px,le,_⟩ := in_range (Density.mem.mp (List.mem_filter.mp hp).1).1 xw
      exact covers_prefix u px le
  have fine (U) (hu : U ∈ parts u X) : U ⊆ V ∨ ∃ W ∈ Vs, U ⊆ W := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
    obtain ⟨pd,le,_⟩ := Density.mem.mp hd
    by_cases sm : SmallFactors y d
    · left
      intro x hx
      have ⟨px,b,_⟩ := in_range pd hx
      refine Density.mem.mpr ⟨px,b,?_⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact fun q hq dv => (hq.split dv).elim (sm q hq)
        (fun h => Nat.le_trans ((Density.mem.mp hv).2.2 q hq h) uy)
    · unfold SmallFactors at sm
      obtain ⟨p,m⟩ := Classical.not_forall.mp sm
      obtain ⟨hp,m⟩ := Classical.not_imp.mp m
      obtain ⟨dv,ng⟩ := Classical.not_imp.mp m
      have big : y < p := by omega
      have ps := hp.1
      have pp : 0 < p := by omega
      have b := Nat.le_trans (Nat.le_of_dvd pd dv) le
      have tag : p ∈ tags y (y*y) X := Density.mem.mpr ⟨pp,b,
        fun q hq h => by rwa [hq.eq hp h],fun q hq h => by rw [hq.eq hp h]; omega⟩
      refine Or.inr ⟨layer y X p,List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨tag,decide_eq_true ⟨by omega,hp⟩⟩,rfl⟩,?_⟩
      intro x hx
      obtain ⟨px,bx,dx⟩ := in_range pd hx
      obtain ⟨v,rfl⟩ := Nat.dvd_trans dv dx
      have pv := Nat.pos_of_mul_pos_left px
      exact List.mem_map.mpr ⟨v,Density.mem.mpr ⟨pv,(Nat.le_div_iff_mul_le pp).mpr
        (by rwa [Nat.mul_comm]),fun _ _ h => Nat.le_trans (Nat.le_of_dvd pv h)
          (small_quot sq big bx)⟩,rfl⟩
  obtain ⟨A,good,cost⟩ := refine_bound (disjoint_layers Prime y (y*y) X) cov fine k target
  refine ⟨A,good,?_⟩
  rw [coarse_total pos sq,parts_total,← ledger uy X] at cost
  change deficit V A (parts u X) k target + k * relaxed y X ≤
    k * (linkLoss Prime y (y*y) X + (relaxed y X + paid lossAt X u y)) + _ at cost
  simp only [Nat.mul_add] at cost ⊢
  omega

/-- Use only complete short prefixes after division by the rough part. -/
def quota (h u : Nat) (U : List Nat) :=
  if h ≤ U.length ∧ U.length < u then U.length else 0

noncomputable def exceptional (h u k H : Nat) :=
  if h ≤ H ∧ H < u then H - k * opt (List.range' 1 H) else 0

theorem error_eq (h u k X : Nat) :
    error (parts u X) k (quota h u) = RoughSums.total u (exceptional h u k) X := by
  unfold error parts RoughSums.total
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  have pos := (Density.mem.mp hd).1
  change quota h u (layer u X d) - k * opt (layer u X d) = _
  rw [opt_layer pos]
  have sub (n) (hn : n ≤ u) (le : n ≤ X/d) :
      List.range' 1 n ⊆ points (SmallFactors u) (X/d) := by
    intro x hx
    obtain ⟨px,l⟩ := List.mem_range'_1.mp hx
    exact Density.mem.mpr ⟨px,by omega,fun _ _ dv => Nat.le_trans (Nat.le_of_dvd px dv) (by omega)⟩
  by_cases sm : X/d < u
  · have eq : points (SmallFactors u) (X/d) = List.range' 1 (X/d) := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact (List.mem_filter.mp (sub (X/d) (by omega) (by omega) hx)).2
    simp only [quota,layer,List.length_map,full,eq,List.length_range',exceptional]
    split <;> simp
  · have big := List.Nodup.length_le_of_subset List.nodup_range' (sub u (by omega) (by omega))
    rw [List.length_range'] at big
    simp [quota,layer,exceptional,sm,Nat.not_lt_of_ge big]

/-- At every height X ≤ y² some old Sidon list passes the count test,
up to the prime ledger and the intrinsic errors of ordinary prefixes. -/
theorem paid_bound {X y u : Nat} (pos : 0 < X) (sq : X ≤ y*y) (uy : u ≤ y)
    (k h : Nat) :
    let V := points (SmallFactors y) X
    ∃ A, OldChoice V A ∧ deficit V A (parts u X) k (quota h u) ≤
      k * paid lossAt X u (y*y) + RoughSums.total u (exceptional h u k) X := by
  have yy : y ≤ y*y := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le pos sq))
  obtain ⟨A,a,b⟩ := prime_bound pos sq uy k (quota h u)
  rw [error_eq] at b
  have l := links_paid Prime yy X
  rw [RoughSums.final_index sq (Nat.eq_zero_of_le_zero (link_size Prime y (y*y) 0))] at l
  have := ledger yy X
  have := ledger uy X
  have := ledger (Nat.le_trans uy yy) X
  exact ⟨A,a,Nat.le_trans b (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _)⟩

/-- Restricting the old choice to selected points keeps every part whose
old points are all selected at least as roomy. -/
theorem room_restrict {V A U : List Nat} (sel : Nat → Bool)
    (hU : ∀ x ∈ U, x ∈ V → sel x = true) :
    room V A U ≤ room V (A.filter sel) U := by
  unfold room
  induction U with
  | nil => simp
  | cons x U ih =>
    have ih := ih (fun z hz => hU z (.tail _ hz))
    have hx := hU x (.head _)
    have imp : ((x ∈ V → x ∈ A) ∧ IsCubeSidon (x::A)) →
        ((x ∈ V → x ∈ A.filter sel) ∧ IsCubeSidon (x::A.filter sel)) := by
      intro ⟨a,b⟩
      refine ⟨fun v => List.mem_filter.mpr ⟨a v,hx v⟩,b.subset ?_⟩
      exact List.cons_subset_cons _ List.filter_sublist.subset
    by_cases h : (x ∈ V → x ∈ A) ∧ IsCubeSidon (x::A)
    · have h' := imp h
      simp only [List.filter_cons,decide_eq_true h,decide_eq_true h',ite_true,List.length_cons]
      omega
    · simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false]
      split <;> (try simp only [List.length_cons]) <;> omega

theorem oldChoice_restrict {V A : List Nat} (sel : Nat → Bool) (h : OldChoice V A) :
    OldChoice V (A.filter sel) :=
  ⟨h.1.filter _,fun _ hx => h.2.1 (List.filter_sublist.subset hx),
    h.2.2.subset List.filter_sublist.subset⟩

/-- The count test restricted to selected parts and to the selected old
points costs no more than the full test. -/
theorem deficit_restrict {V A : List Nat} {R parts : List (List Nat)} (sel : Nat → Bool)
    (hR : R.Sublist parts) (hsel : ∀ U ∈ R, ∀ x ∈ U, x ∈ V → sel x = true)
    (k : Nat) (target : List Nat → Nat) :
    deficit V (A.filter sel) R k target ≤ deficit V A parts k target := by
  have step : deficit V (A.filter sel) R k target ≤ deficit V A R k target := by
    unfold deficit
    induction R with
    | nil => simp
    | cons U R ih =>
      have ih := ih (List.sublist_of_cons_sublist hR) (fun W hw => hsel W (.tail _ hw))
      have r := Nat.mul_le_mul_left k (room_restrict (A := A) sel (hsel U (.head _)))
      simp only [List.map_cons,List.sum_cons]
      omega
  have mono : ∀ {R P : List (List Nat)}, R.Sublist P →
      deficit V A R k target ≤ deficit V A P k target := by
    intro R P h
    unfold deficit
    induction h with
    | slnil => simp
    | cons U _ ih => simp only [List.map_cons,List.sum_cons]; omega
    | cons_cons U _ ih => simp only [List.map_cons,List.sum_cons]; omega
  exact Nat.le_trans step (mono hR)

/-- Paid bound for the count test on selected cells only (the restriction
step of (255)/(256)): the old choice may be restricted to selected old points. -/
theorem paid_restrict {X y u : Nat} (pos : 0 < X) (sq : X ≤ y*y) (uy : u ≤ y)
    (k h : Nat) (sel : Nat → Bool) {R : List (List Nat)} (hR : R.Sublist (parts u X))
    (hsel : ∀ U ∈ R, ∀ x ∈ U, x ∈ points (SmallFactors y) X → sel x = true) :
    let V := points (SmallFactors y) X
    ∃ A, OldChoice V A ∧ (∀ x ∈ A, sel x = true) ∧ deficit V A R k (quota h u) ≤
      k * paid lossAt X u (y*y) + RoughSums.total u (exceptional h u k) X := by
  obtain ⟨A,a,b⟩ := paid_bound pos sq uy k h
  exact ⟨A.filter sel,oldChoice_restrict sel a,fun _ hx => (List.mem_filter.mp hx).2,
    Nat.le_trans (deficit_restrict sel hR hsel k _) b⟩

/-- Extra deletions needed when the parts must be Sidon together.
This includes rows with two or more outsiders as well. -/
noncomputable def excess (R : List (List Nat)) := (R.map opt).sum - opt R.flatten

/-- On disjoint parts the excess is exactly the increment in cover size. -/
theorem excess_tau {R : List (List Nat)} (nd : R.flatten.Nodup) :
    (R.map (fun U => tau (rows U))).sum + excess R = tau (rows R.flatten) := by
  have eq : (R.map opt).sum + (R.map (fun U => tau (rows U))).sum = R.flatten.length := by
    induction R with
    | nil => simp
    | cons U R ih =>
      rw [List.flatten_cons] at nd
      obtain ⟨a,b,_⟩ := List.nodup_append.mp nd
      have := ih b
      have := opt_add_tau a
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append]
      omega
  have zero := opt_add_tau (V := []) (by simp)
  have := opt_add_tau nd
  have le := subadditive [] R
  rw [List.nil_append] at le
  unfold excess
  simp only [List.length_nil] at zero
  omega

theorem excess_mono {R S : List (List Nat)} (hr : R.Sublist S) :
    excess R ≤ excess S := by
  have rem : ∃ T : List (List Nat), S.flatten ⊆ R.flatten ++ T.flatten ∧
      (S.map opt).sum = (R.map opt).sum + (T.map opt).sum := by
    induction hr with
    | slnil => exact ⟨[],by simp,by simp⟩
    | cons U _ ih =>
      obtain ⟨T,sub,eq⟩ := ih
      refine ⟨U::T,?_,by simp only [List.map_cons,List.sum_cons,eq]; omega⟩
      intro x hx
      simp only [List.flatten_cons,List.mem_append] at hx ⊢
      rcases hx with a|b
      · exact Or.inr (Or.inl a)
      · exact (List.mem_append.mp (sub b)).imp_right Or.inr
    | cons_cons U _ ih =>
      obtain ⟨T,sub,eq⟩ := ih
      refine ⟨T,?_,by simp only [List.map_cons,List.sum_cons,eq]; omega⟩
      intro x hx
      simp only [List.flatten_cons,List.mem_append] at hx ⊢
      rcases hx with a|b
      · exact Or.inl (Or.inl a)
      · exact (List.mem_append.mp (sub b)).imp_left Or.inr
  obtain ⟨T,sub,eq⟩ := rem
  have := Nat.le_trans (mono sub) (subadditive R.flatten T)
  unfold excess
  omega

/-- There is no intrinsic quota error for excess. This applies to every
sublist, including choices depending on the rows or on the optima. -/
theorem excess_bound {R : List (List Nat)} {u z X : Nat} (uz : u ≤ z)
    (xz : X ≤ z) (hr : R.Sublist (parts u X)) :
    excess R ≤ blockLoss u z X := by
  refine Nat.le_trans (excess_mono hr) ?_
  have cover : points (SmallFactors z) X ⊆ (parts u X).flatten := by
    intro x hx
    obtain ⟨px,le,_⟩ := Density.mem.mp hx
    exact covers_prefix u px le
  have lower : full z X ≤ opt (parts u X).flatten := mono cover
  have cost := exact_paid uz X
  have led := ledger uz X
  rw [RoughSums.final_index xz (by simp [blockLoss,separate,full,tags,points])] at cost
  rw [relaxed,RoughSums.final_index xz (by
    have := opt_add_tau (V := []) (by simp)
    simp only [List.length_nil] at this
    simp [full,points,show opt [] = 0 by omega])] at led
  rw [excess,parts_total]
  omega

/-- Rational finite-sum version of the unconditional cross-cell series.
Any choice of parts at each individual height is allowed. -/
theorem excess_series {I : List Nat} {l r c : Nat → Nat} {K R : Nat}
    (b : Budget I l r c K R) (Q : Nat) (w : Nat → Nat → Nat)
    (S : Nat → Nat → List (List Nat))
    (sub : ∀ i ∈ I, ∀ x, 0 < x → x ≤ r i → (S i x).Sublist (parts (l i) x))
    (cut : ∀ i ∈ I, ∀ x, r i < x → w i x = 0)
    (cost : ∀ i ∈ I, ∀ x, 0 < x → x ≤ r i →
      ((r i).log2+1)*(x*(x+1))*w i x ≤ Q*excess (S i x)) :
    RoughFrequency.mass (fun i => c i * RoughFrequency.mass (w i) (List.range' 1 K)) I ≤
      1026*Q*R := by
  apply block_series b Q w
  intro i hi x px _
  by_cases h : x ≤ r i
  · exact Nat.le_trans (cost i hi x px h) (Nat.mul_le_mul_left _
      (excess_bound (b.1 i hi).1 h (sub i hi x px h)))
  · rw [cut i hi x (by omega),Nat.mul_zero]
    exact Nat.zero_le _

/-- For every simultaneous choice of Sidon lists inside the parts,
charge its shortfall plus a disjoint family of surviving cross rows. -/
def MatchTest (R : List (List Nat)) (t : Nat) :=
  ∀ A : List Nat, A.Nodup → A ⊆ R.flatten →
    (∀ U ∈ R, IsCubeSidon (A.filter fun x => decide (x ∈ U))) →
    ∃ P, Matching P ∧ P ⊆ rows A ∧ (∀ e ∈ P, ∀ U ∈ R, ¬ e ⊆ U) ∧
      t ≤ ((R.map opt).sum - A.length) + P.length

/-- A joint optimum is one of the tested choices and has no live rows. -/
theorem match_lower {R : List (List Nat)} {t : Nat} (test : MatchTest R t) :
    t ≤ excess R := by
  obtain ⟨A,nd,sub,sid,eq⟩ := attain R.flatten
  obtain ⟨P,_,incl,_,le⟩ := test A nd sub (fun _ _ => sid.subset List.filter_sublist.subset)
  have no : P = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨a,ha,b,hb,c,hc,d,hd,⟨ab,cd,cub,ne⟩,_⟩ := mem_rows.mp (incl he)
    exact ne (sid _ ha _ hb _ hc _ hd ab cd cub)
  simpa only [no,List.length_nil,Nat.add_zero,eq,excess] using le

/-- Greedy packing loses at most a factor four. No assumption that the
separate optima are unique, or that different choices are compatible. -/
theorem match_upper (R : List (List Nat)) : MatchTest R ((excess R + 3)/4) := by
  intro A nd sub good
  have sz (e) (he : e ∈ rows A) : e ≠ [] ∧ e.length ≤ 4 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp he
    simp
  obtain ⟨P,D,m,incl,cov,b⟩ := MinimalCover.greedy _ _ (Nat.le_refl _) sz
  refine ⟨P,m,fun _ he => incl _ he,?_,?_⟩
  · intro e he U hu s
    obtain ⟨a,ha,b,hb,c,hc,d,hd,⟨ab,cd,cub,ne⟩,rfl⟩ := mem_rows.mp (incl e he)
    have mem {x} (hx : x ∈ A) (h : x ∈ [a,b,c,d]) :
        x ∈ A.filter (fun v => decide (v ∈ U)) :=
      List.mem_filter.mpr ⟨hx,decide_eq_true (s h)⟩
    exact ne (good U hu _ (mem ha (by simp)) _ (mem hb (by simp))
      _ (mem hc (by simp)) _ (mem hd (by simp)) ab cd cub)
  · have := opt_add_tau nd
    have := (tau_spec (fun e he => (sz e he).1)).2 _ cov
    have := mono sub
    unfold excess
    omega

/-- A scan may leave exceptional rows. Charge one per exceptional
vertex and one per exceptional support, even if the corresponding
conflicts occur in several orders. Maximality on the remainder is
enough. The inequality does not need disjointness of the scanned rows. -/
theorem scan_bound {R P F : List (List Nat)} {A D : List Nat}
    (nd : A.Nodup) (sub : A ⊆ R.flatten) (incl : P ⊆ rows A)
    (stop : ∀ e ∈ rows A, (∃ x ∈ e, x ∈ P.flatten ∨ x ∈ D) ∨
      ∃ f ∈ F, f ≠ [] ∧ f ⊆ e) :
    excess R ≤ ((R.map opt).sum - A.length) + 4*P.length + D.length + F.length := by
  let C := (P.flatten ++ D) ++ F.map (fun f => f.headD 0)
  have hits : Covers C (rows A) := by
    intro e he
    rcases stop e he with ⟨x,hx,m⟩|⟨f,hf,ne,s⟩
    · exact ⟨x,hx,List.mem_append.mpr (Or.inl (List.mem_append.mpr m))⟩
    · refine ⟨f.headD 0,s ?_,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨f,hf,rfl⟩))⟩
      cases f with
      | nil => contradiction
      | cons a l => exact .head _
  have four (e) (he : e ∈ rows A) : e.length = 4 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp he
    rfl
  have sz (L : List (List Nat)) (h : L ⊆ rows A) : L.flatten.length = 4*L.length := by
    induction L with
    | nil => simp
    | cons e L ih =>
      rw [List.flatten_cons,List.length_append,four e (h (.head _)),
        ih (fun _ hx => h (.tail _ hx)),List.length_cons]
      omega
  have ne (e) (he : e ∈ rows A) : e ≠ [] := by
    have := four e he
    rintro rfl
    contradiction
  have cover := (tau_spec ne).2 _ hits
  simp only [C,List.length_append,List.length_map,sz P incl] at cover
  have := opt_add_tau nd
  have := mono sub
  unfold excess
  omega

/-- For arbitrary parts even the stronger requirement of a single jointly
Sidon choice costs at most k times the excess beyond the intrinsic errors.
Only the old points of that choice need be kept. -/
theorem excess_quota (V : List Nat) (R : List (List Nat)) (k : Nat) (target : List Nat → Nat) :
    ∃ A, OldChoice V A ∧ A ⊆ R.flatten ∧
      deficit V A R k target ≤ k * excess R + error R k target := by
  obtain ⟨B,nd,sub,sid,eq⟩ := attain R.flatten
  let A := B.filter (fun x => decide (x ∈ V))
  have ab : A ⊆ B := List.filter_sublist.subset
  have good : OldChoice V A := ⟨nd.filter _,fun _ hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2,sid.subset ab⟩
  have cover : B.length ≤ (R.map (cnt B)).sum := by
    have hc := count_cover [] R B (fun _ hx => Or.inr (List.mem_flatten.mp (sub hx)))
    rw [List.filter_eq_nil_iff.mpr (by simp : ∀ x ∈ B, ¬decide (x ∈ ([] : List Nat)) = true),
      List.length_nil,Nat.zero_add] at hc
    exact hc
  have add (L : List (List Nat)) : deficit V A L k target + k * (L.map (cnt B)).sum ≤
      k * (L.map opt).sum + error L k target := by
    induction L with
    | nil => simp [deficit,error]
    | cons U L ih =>
      let C := B.filter (fun x => decide (x ∈ U))
      have cb : C ⊆ B := List.filter_sublist.subset
      have cu : C ⊆ U := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have l : cnt B U ≤ opt U := bound (nd.filter _) cu (sid.subset cb)
      have m : cnt B U ≤ room V A U := List.Nodup.length_le_of_subset (nd.filter _) (fun x hx =>
        List.mem_filter.mpr ⟨cu hx,decide_eq_true ⟨fun v => List.mem_filter.mpr ⟨cb hx,decide_eq_true v⟩,
          sid.subset (List.cons_subset.mpr ⟨cb hx,ab⟩)⟩⟩)
      have := Nat.mul_le_mul_left k l
      have := Nat.mul_le_mul_left k m
      simp only [deficit,error,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
      omega
  refine ⟨A,good,fun _ hx => sub (ab hx),?_⟩
  have h := add R
  rw [eq] at cover
  have extra := Nat.mul_le_mul_left k (show (R.map opt).sum ≤ excess R + (R.map (cnt B)).sum by
    unfold excess; omega)
  rw [Nat.mul_add] at extra
  omega

/-- On old cells the intrinsic prefix loss is unavoidable. -/
theorem old_floor {V A : List Nat} (sid : IsCubeSidon A)
    {R : List (List Nat)} (nd : R.flatten.Nodup) (sub : R.flatten ⊆ V)
    (k : Nat) (target : List Nat → Nat) : error R k target ≤ deficit V A R k target := by
  induction R with
  | nil => simp [error,deficit]
  | cons U R ih =>
    rw [List.flatten_cons] at nd sub
    obtain ⟨a,b,_⟩ := List.nodup_append.mp nd
    have h := ih b (fun _ hx => sub (List.mem_append.mpr (Or.inr hx)))
    have le : room V A U ≤ opt U := by
      apply bound (a.filter _) List.filter_sublist.subset
      apply sid.subset
      intro x hx
      obtain ⟨m,e⟩ := List.mem_filter.mp hx
      exact (of_decide_eq_true e).1 (sub (List.mem_append.mpr (Or.inl m)))
    have := Nat.mul_le_mul_left k le
    simp only [error,deficit,List.map_cons,List.sum_cons] at h ⊢
    omega

/-- For any nondecreasing ladder, each prime belongs to at most two
two-step intervals. Repeated cutoffs are allowed. -/
theorem ladder_budget (u : Nat → Nat) (inc : ∀ i j, i ≤ j → u i ≤ u j) (M : Nat) :
    Budget (List.range' 0 M) u (fun i => u (i+2)) (fun _ => 1) (u (M+1)) 2 := by
  constructor
  · intro i hi
    have := List.mem_range'_1.mp hi
    exact ⟨inc _ _ (by omega),inc _ _ (by omega)⟩
  intro p _ _
  let f (i : Nat) := if u i < p then 1 else 0
  let g (i : Nat) := if u i < p ∧ p ≤ u (i+2) then 1 else 0
  have step (i : Nat) : g i + f (i+2) = f i := by
    have := inc i (i+2) (by omega)
    simp only [f,g]
    split <;> split <;> split <;> omega
  have tel (n : Nat) :
      RoughFrequency.mass g (List.range' 0 n) + f n + f (n+1) = f 0 + f 1 := by
    induction n with
    | zero => simp [RoughFrequency.mass]
    | succ n ih =>
      have := step n
      rw [show n+2 = n+1+1 from rfl] at this
      simp only [RoughFrequency.mass,List.range'_1_concat,List.map_append,List.map_cons,List.map_nil,
        List.sum_append,List.sum_cons,List.sum_nil,Nat.zero_add,Nat.add_zero] at ih ⊢
      omega
  have b (n) : f n ≤ 1 := by unfold f; split <;> omega
  change RoughFrequency.mass g (List.range' 0 M) ≤ 2
  have := tel M
  have := b 0
  have := b 1
  omega

/-- Finite series estimate for (257), also for any selected subfamilies.
The w are the numerators over a common denominator Q. -/
theorem ladder_series (u : Nat → Nat) (inc : ∀ i j, i ≤ j → u i ≤ u j) (M Q : Nat)
    (w : Nat → Nat → Nat) (S : Nat → Nat → List (List Nat))
    (sub : ∀ i < M, ∀ x, 0 < x → x ≤ u (i+2) → (S i x).Sublist (parts (u i) x))
    (cut : ∀ i < M, ∀ x, u (i+2) < x → w i x = 0)
    (cost : ∀ i < M, ∀ x, 0 < x → x ≤ u (i+2) →
      ((u (i+2)).log2+1)*(x*(x+1))*w i x ≤ Q*excess (S i x)) :
    RoughFrequency.mass (fun i => RoughFrequency.mass (w i) (List.range' 1 (u (M+1))))
      (List.range' 0 M) ≤ 2052*Q := by
  have lt {i} (h : i ∈ List.range' 0 M) : i < M := by
    have := List.mem_range'_1.mp h
    omega
  have a := excess_series (ladder_budget u inc M) Q w S
    (fun i hi => sub i (lt hi)) (fun i hi => cut i (lt hi)) (fun i hi => cost i (lt hi))
  simp only [Nat.one_mul] at a
  omega

/-! Explicit prime and semiprime cells. -/
namespace Cells

/-- Old labels, including prime squares. -/
def Old (u y d : Nat) : Prop :=
  ∃ q r, Prime q ∧ Prime r ∧ u < q ∧ q ≤ r ∧ r ≤ y ∧ d = q*r

def Fresh (y d : Nat) : Prop := Prime d ∧ y < d

/-- Take h = ceil(sqrt B) for the short-cell test. -/
noncomputable def labels (P : Nat → Prop) (u X h B : Nat) :=
  (points (RoughPart u) X).filter fun d => decide (P d ∧ h ≤ X/d ∧ X/d < B)

def cell (X d : Nat) := (List.range' 1 (X/d)).map (d * ·)

noncomputable def test (u y X h B : Nat) :=
  labels (fun d => Old u y d ∨ Fresh y d) u X h B

noncomputable def ground (u y X h B : Nat) :=
  ((labels (Old u y) u X h B).map (cell X)).flatten

variable {u y X h B d : Nat} {P : Nat → Prop}

theorem mem_labels :
    d ∈ labels P u X h B ↔
      (0 < d ∧ d ≤ X ∧ RoughPart u d) ∧ P d ∧ h ≤ X/d ∧ X/d < B := by
  simp only [labels,List.mem_filter,Density.mem,decide_eq_true_eq]

private theorem old_factors (a : Old u y d) : RoughPart u d ∧ SmallFactors y d := by
  obtain ⟨q,r,hq,hr,l,j,b,rfl⟩ := a
  constructor <;> intro p hp dv <;> rcases hp.split dv with t|t
  · rwa [hp.eq hq t]
  · rw [hp.eq hr t]; omega
  · rw [hp.eq hq t]; omega
  · rwa [hp.eq hr t]

/-- The extra rough-part filter drops no index of either prescribed type. -/
theorem mem_test (uy : u ≤ y) :
    d ∈ test u y X h B ↔
      d ≤ X ∧ (Old u y d ∨ Fresh y d) ∧ h ≤ X/d ∧ X/d < B := by
  rw [test,mem_labels]
  refine ⟨fun a => ⟨a.1.2.1,a.2⟩,fun a => ⟨⟨?_,a.1,?_⟩,a.2⟩⟩
  · rcases a.2.1 with ⟨q,r,hq,hr,_,_,_,e⟩|⟨hp,_⟩
    · rw [e]; exact Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hq.1) (Nat.lt_trans Nat.zero_lt_one hr.1)
    · exact Nat.lt_trans Nat.zero_lt_one hp.1
  · rcases a.2.1 with s|⟨hp,b⟩
    · exact (old_factors s).1
    · intro p pr t
      rw [pr.eq hp t]; omega

private theorem complete (le : X/d ≤ u) :
    points (SmallFactors u) (X/d) = List.range' 1 (X/d) := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨px,l⟩ := List.mem_range'_1.mp hx
  exact decide_eq_true (show SmallFactors u x from
    fun _ _ dv => Nat.le_trans (Nat.le_of_dvd px dv) (by omega))

theorem cell_eq (bu : B ≤ u) (hd : d ∈ labels P u X h B) :
    cell X d = layer u X d := by
  have := (mem_labels.mp hd).2.2.2
  rw [layer,complete (by omega : X/d ≤ u),cell]

theorem cell_opt (bu : B ≤ u) (hd : d ∈ labels P u X h B) :
    opt (cell X d) = opt (List.range' 1 (X/d)) := by
  have := (mem_labels.mp hd).2.2.2
  rw [cell_eq bu hd,opt_layer (mem_labels.mp hd).1.1,full,complete (by omega : X/d ≤ u)]

theorem sublist (bu : B ≤ u) :
    ((labels P u X h B).map (cell X)).Sublist (parts u X) := by
  rw [List.map_congr_left (g := layer u X) (fun _ hd => cell_eq bu hd)]
  exact List.filter_sublist.map _

/-- Disjointness includes all within-cell and between-cell comparisons,
even when the labels share a prime. -/
theorem disjoint (bu : B ≤ u) :
    ((labels P u X h B).map (cell X)).flatten.Nodup := by
  rw [List.map_congr_left (g := layer u X) (fun _ hd => cell_eq bu hd)]
  suffices ∀ L : List Nat, L.Nodup → L ⊆ points (RoughPart u) X →
      (L.map (layer u X)).flatten.Nodup from
    this _ ((nodup _ _).filter _) List.filter_sublist.subset
  intro L nd sub
  induction L with
  | nil => simp
  | cons d L ih =>
    obtain ⟨pd,_,rd⟩ := Density.mem.mp (sub (.head _))
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.flatten_cons]
    refine List.nodup_append.mpr ⟨scale_nodup (nodup _ _) pd,
      ih nd (fun _ ht => sub (.tail _ ht)),?_⟩
    rintro x hx _ hy rfl
    obtain ⟨U,hU,hy⟩ := List.mem_flatten.mp hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hU
    obtain ⟨pe,_,re⟩ := Density.mem.mp (sub (.tail _ he))
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hy
    have := FiniteSlices.unique pe pd re rd (Density.mem.mp hb).2.2 (Density.mem.mp ha).2.2 eq
    exact no (this ▸ he)

private theorem side (uy : u ≤ y) (bu : B ≤ u) (hd : d ∈ test u y X h B)
    {x : Nat} (hx : x ∈ cell X d) :
    x ∈ points (SmallFactors y) X ↔ Old u y d := by
  have pd := (mem_labels.mp hd).1.1
  rw [cell_eq bu hd] at hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨pa,l,sa⟩ := Density.mem.mp ha
  constructor
  · intro hm
    rcases (mem_test uy).mp hd |>.2.1 with t|⟨hp,b⟩
    · exact t
    · exact False.elim (Nat.not_le_of_lt b ((Density.mem.mp hm).2.2 d hp (Nat.dvd_mul_right _ _)))
  · intro t
    refine Density.mem.mpr ⟨Nat.mul_pos pd pa,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le pd).mp l,?_⟩
    intro p hp dv
    exact (hp.split dv).elim ((old_factors t).2 p hp) (fun w => Nat.le_trans (sa p hp w) uy)

noncomputable def available (u y : Nat) (A : List Nat) (X d : Nat) : Nat := by
  classical
  exact if Old u y d then ((cell X d).filter fun x => decide (x ∈ A)).length
    else (adm A (cell X d)).length

private theorem room_eq (uy : u ≤ y) (bu : B ≤ u) (hd : d ∈ test u y X h B)
    {A : List Nat} (sid : IsCubeSidon A) :
    room (points (SmallFactors y) X) A (cell X d) = available u y A X d := by
  unfold available room adm
  split <;> rename_i o <;> apply congrArg List.length <;> apply List.filter_congr <;> intro x hx
  · have m := (side uy bu hd hx).mpr o
    have ext (a : x ∈ A) : IsCubeSidon (x::A) :=
      sid.subset (List.cons_subset.mpr ⟨a,fun _ h => h⟩)
    by_cases a : x ∈ A
    · simp [m,a,ext a]
    · simp [m,a]
  · have m := mt (side uy bu hd hx).mp o
    simp [m]

/-- The explicit finite test on qr and p. The old choice lives on qr
alone, and the new term is a count of individually admissible points. -/
theorem paid_cells (pos : 0 < X) (sq : X ≤ y*y) (uy : u ≤ y) (bu : B ≤ u) (k h : Nat) :
    ∃ A, OldChoice (ground u y X h B) A ∧
      ((test u y X h B).map (fun d => X/d - k * available u y A X d)).sum ≤
        k * paid lossAt X u (y*y) + RoughSums.total u (exceptional h u k) X := by
  let sel (x : Nat) := decide (x ∈ ground u y X h B)
  have incl (U) (hu : U ∈ (test u y X h B).map (cell X)) (x) (hx : x ∈ U)
      (hm : x ∈ points (SmallFactors y) X) : sel x = true := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
    obtain ⟨a,_,b⟩ := mem_labels.mp hd
    exact decide_eq_true (List.mem_flatten.mpr ⟨_,List.mem_map.mpr
      ⟨d,mem_labels.mpr ⟨a,(side uy bu hd hx).mp hm,b⟩,rfl⟩,hx⟩)
  obtain ⟨A,good,sub,cost⟩ := paid_restrict pos sq uy k h sel (sublist bu) incl
  refine ⟨A,⟨good.1,fun _ hx => of_decide_eq_true (sub _ hx),good.2.2⟩,?_⟩
  unfold deficit at cost
  rw [List.map_map] at cost
  refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left ?_))) cost
  intro d hd
  have ⟨_,_,a,b⟩ := mem_labels.mp hd
  rw [Function.comp_apply,room_eq uy bu hd good.2.2]
  simp only [quota,cell,List.length_map,List.length_range']
  rw [ite_eq_left (by omega)]

/-- A common set of cofactors is truncated at each old cell height. -/
def Common (u y X h B : Nat) (A : List Nat) : Prop :=
  ∃ S : Nat → Prop, ∀ d ∈ test u y X h B, Old u y d →
    ∀ v, 0 < v → v ≤ X/d → (d*v ∈ A ↔ S v)

/-- A single collision of labels obstructs every common pattern at
all four cofactors of the shortest label cell. -/
theorem common_obstruction {A : List Nat} (sid : IsCubeSidon A)
    (pat : Common 32 1024 500000 4 16 A) :
    118969 ∈ test 32 1024 500000 4 16 ∧ Old 32 1024 118969 ∧
    500000 / 118969 = 4 ∧ available 32 1024 A 500000 118969 = 0 := by
  have a : Old 32 1024 43249 :=
    ⟨61,709,LayerCheck.isPrime.mp (by decide +kernel),LayerCheck.isPrime.mp (by decide +kernel),
      by decide,by decide,by decide,rfl⟩
  have c : Old 32 1024 78103 :=
    ⟨83,941,LayerCheck.isPrime.mp (by decide +kernel),LayerCheck.isPrime.mp (by decide +kernel),
      by decide,by decide,by decide,rfl⟩
  have d : Old 32 1024 108811 :=
    ⟨233,467,LayerCheck.isPrime.mp (by decide +kernel),LayerCheck.isPrime.mp (by decide +kernel),
      by decide,by decide,by decide,rfl⟩
  have b : Old 32 1024 118969 :=
    ⟨271,439,LayerCheck.isPrime.mp (by decide +kernel),LayerCheck.isPrime.mp (by decide +kernel),
      by decide,by decide,by decide,rfl⟩
  have mem {n} (o : Old 32 1024 n) (l : n ≤ 500000)
      (h : 4 ≤ 500000/n ∧ 500000/n < 16) : n ∈ test 32 1024 500000 4 16 :=
    (mem_test (by decide)).mpr ⟨l,Or.inl o,h⟩
  have mb := mem b (by decide) (by decide)
  refine ⟨mb,b,rfl,?_⟩
  obtain ⟨S,hs⟩ := pat
  rw [available,ite_eq_left b,List.filter_eq_nil_iff.mpr ?_]
  · rfl
  intro x hx hit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨p,h⟩ := List.mem_range'_1.mp hv
  have hv : v ≤ 4 := by omega
  have sv := (hs _ mb b v p hv).mp (of_decide_eq_true hit)
  have pick {n} (o : Old 32 1024 n) (l : n ≤ 500000)
      (h : 4 ≤ 500000/n ∧ 500000/n < 16) : n*v ∈ A :=
    (hs _ (mem o l h) o v p (Nat.le_trans hv h.1)).mpr sv
  apply sid.no_crossing (pick a (by decide) (by decide)) (of_decide_eq_true hit)
    (pick c (by decide) (by decide)) (pick d (by decide) (by decide))
    (Nat.mul_le_mul_right v (by decide)) (Nat.mul_lt_mul_of_pos_right (by decide) p)
    (Nat.mul_lt_mul_of_pos_right (by decide) p)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.add_mul,← Nat.add_mul]

end Cells

/-- If two rough labels differ, the primitive height exceeds u. -/
theorem cross_high {X u : Nat} {q : Quad} (hg : Good X q)
    (cross : ∀ U ∈ parts u X, ¬ QuadInside U q) : u < height q := by
  apply Nat.lt_of_not_ge
  intro small
  let g := Rotation.gcd q
  let v := Dilation.divide g q
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hg.1)
  have eq : Narrow.dil g v = q := Dilation.restore (d := g) rfl
  have good : Good (X/g) v := ((Dilation.dilate_iff pg X v).mp
    (by rw [eq]; exact ⟨hg,rfl⟩)).1
  obtain ⟨a,b,c,d,le,_⟩ := good
  change v.b ≤ u at small
  obtain ⟨s,t,st,rs,sm⟩ := FiniteSlices.split u pg
  have ps : 0 < s := Nat.pos_of_mul_pos_right (st ▸ pg : 0 < s*t)
  have pt : 0 < t := Nat.pos_of_mul_pos_left (st ▸ pg : 0 < s*t)
  have bound : s ≤ X := Nat.le_trans (Nat.le_mul_of_pos_right _ pt)
    (st ▸ Nat.le_trans (Nat.le_mul_of_pos_left g (by omega : 0 < v.b))
      ((Nat.le_div_iff_mul_le pg).mp le) : s*t ≤ X)
  have project (x) (hx : 0 < x) (bx : x ≤ v.b) : g*x ∈ layer u X s := by
    refine List.mem_map.mpr ⟨t*x,Density.mem.mpr ⟨Nat.mul_pos pt hx,
      (Nat.le_div_iff_mul_le ps).mpr ?_,by rw [Nat.mul_comm]; exact small_mul hx (by omega) sm⟩,
      by rw [st,Nat.mul_assoc]⟩
    rw [Nat.mul_comm,← Nat.mul_assoc,← st,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le pg).mp (Nat.le_trans bx le)
  apply cross (layer u X s) (List.mem_map.mpr ⟨s,Density.mem.mpr ⟨ps,bound,rs⟩,rfl⟩)
  rw [← eq]
  exact ⟨project _ a (by omega),project _ (by omega) (Nat.le_refl _),
    project _ (by omega) (by omega),project _ (by omega) (by omega)⟩

/-- Two distinct entries have a ratio of small height after cancellation.
The exponent 1/6 is below the determinant bound proved on paper. -/
def SmallPair (q : Quad) : Prop :=
  ∃ x ∈ [q.a,q.b,q.c,q.d], ∃ v ∈ [q.a,q.b,q.c,q.d], x ≠ v ∧
    (max x v / Nat.gcd x v)^6 ≤ height q

/-- A crossing that repeats any short cell belongs to the small-pair family.
The variables x,v can occupy any two slots, on either side of the equation. -/
theorem repeated_small {X u d B : Nat} {q : Quad} (hg : Good X q)
    (cross : ∀ U ∈ parts u X, ¬ QuadInside U q) (short : B^6 ≤ u)
    (pd : 0 < d) (cap : X/d ≤ B)
    {x v : Nat} (hx : x ∈ [q.a,q.b,q.c,q.d]) (hv : v ∈ [q.a,q.b,q.c,q.d])
    (ne : x ≠ v) (a : x ∈ Cells.cell X d) (b : v ∈ Cells.cell X d) :
    SmallPair q := by
  refine ⟨x,hx,v,hv,ne,?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
  have di := List.mem_range'_1.mp hi
  have dj := List.mem_range'_1.mp hj
  have div : d ∣ Nat.gcd (d*i) (d*j) := Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have gd := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (d*j) (Nat.mul_pos pd di.1)) div
  have rat : max (d*i) (d*j) / Nat.gcd (d*i) (d*j) ≤ B := by
    refine Nat.le_trans (Nat.div_le_div_left gd pd) ?_
    rcases Nat.le_total (d*i) (d*j) with h|h
    · rw [Nat.max_eq_right h,Nat.mul_div_cancel_left _ pd]; omega
    · rw [Nat.max_eq_left h,Nat.mul_div_cancel_left _ pd]; omega
  exact Nat.le_trans (Nat.pow_le_pow_left rat 6) (Nat.le_trans short (Nat.le_of_lt (cross_high hg cross)))

end Quota

end LinkCover

end Children

end PrimeLayers

/-! Removing families of rows at large primitive heights. -/

/-- A uniform small vertex cover above a sufficiently high threshold.
The family E can be chosen after N and the tested vertex set. -/
def RemovableTail (allowed : (Quad → Prop) → Prop) :=
  ∀ k : Nat, 0 < k → ∃ L : Nat, ∀ N : Nat, ∀ E, allowed E →
    ∃ D : List Nat, k*D.length ≤ N ∧
      ∀ q, Good N q → L < height q → E q →
        q.a ∈ D ∨ q.b ∈ D ∨ q.c ∈ D ∨ q.d ∈ D

/-- Adversarial version of BandForcing. The same H works for every
allowed deletion, even if it is tailored to A. -/
def RobustBand (allowed : (Quad → Prop) → Prop) :=
  ∀ k L R : Nat, 0 < k → ∃ H U : Nat, ∀ N, U ≤ N → ∀ A, InRange N A → N ≤ k*A.length →
    ∀ E, allowed E → ¬ Count (fun q => Good N q ∧ QuadInside A q ∧
      L < height q ∧ height q ≤ H ∧ ¬ E q) (R*N)

theorem vanishes_iff_robust {allowed : (Quad → Prop) → Prop}
    (tail : RemovableTail allowed) (nonempty : ∃ E, allowed E) :
    Vanishes ↔ RobustBand allowed := by
  rw [vanishes_iff_band]
  constructor
  · intro force k L R hk
    obtain ⟨T,small⟩ := tail (2*k) (by omega)
    obtain ⟨H,U,hit⟩ := force (2*k) (L+T) R (by omega)
    refine ⟨H,U,?_⟩
    intro N hn A ha den E he hc
    obtain ⟨D,cost,cov⟩ := small N E he
    let P (x : Nat) := decide (x ∈ D)
    let B := A.filter (fun x => !(P x))
    have split (S : List Nat) :
        (S.filter (fun x => !(P x))).length + (S.filter P).length = S.length := by
      induction S with
      | nil => simp
      | cons a S ih => cases h : P a <;> simp [h] <;> omega
    have le : (A.filter P).length ≤ D.length :=
      List.Nodup.length_le_of_subset (ha.1.filter P) (fun x hx =>
        of_decide_eq_true (List.mem_filter.mp hx).2)
    have size : N ≤ 2*k*B.length := by
      have eq : B.length + (A.filter P).length = A.length := split A
      have a := Nat.mul_le_mul_left k (Nat.le_of_eq eq.symm)
      rw [Nat.mul_add] at a
      have b := Nat.mul_le_mul_left k le
      rw [Nat.mul_assoc] at cost ⊢
      omega
    have sub : B ⊆ A := List.filter_sublist.subset
    have miss {x} (hx : x ∈ B) : x ∉ D := by
      have h := (List.mem_filter.mp hx).2
      simpa [P] using h
    apply hit N hn B ⟨ha.1.filter _,fun x hx => ha.2 x (sub hx)⟩ size
    apply hc.mono
    rintro q ⟨hg,⟨a,b,c,d⟩,lo,hi⟩
    refine ⟨hg,⟨sub a,sub b,sub c,sub d⟩,by omega,hi,?_⟩
    intro hq
    rcases cov q hg (by omega) hq with h|h|h|h
    · exact miss a h
    · exact miss b h
    · exact miss c h
    · exact miss d h
  · obtain ⟨E,he⟩ := nonempty
    intro force k L R hk
    obtain ⟨H,U,hit⟩ := force k L R hk
    refine ⟨H,U,fun N hn A ha den hc => hit N hn A ha den E he ?_⟩
    exact hc.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

/-- A separate list of at most 2^(i/200) arbitrary rational slopes
on each primitive height block [2^(2^i),2^(2^(i+1))) and actual
height range [2^t,2^(t+1)). No upper bound
on a numerator. All three charts are allowed for each slope. -/
def SparseSlopes (E : Quad → Prop) :=
  ∃ S : Nat → Nat → List (Nat × Nat), (∀ i t, (S i t).length^200 ≤ 2^i) ∧
    ∀ q, E q → ∃ i t p d : Nat, 2^(2^i) ≤ height q ∧ height q < 2^(2^(i+1)) ∧
      2^t ≤ q.b ∧ q.b < 2^(t+1) ∧ (p,d) ∈ S i t ∧ 0 < d ∧ d < p ∧
        (d*(q.c+q.d) = p*(q.a+q.b) ∨ d*(q.c-q.a) = p*(q.b-q.d) ∨
          d*(q.d-q.a) = p*(q.b-q.c))

/-- The arithmetic input for SparseSlopes is a paper estimate.
This implication uses no assumption about additivity of separate losses. -/
theorem vanishes_iff_sparse_slopes (h : RemovableTail SparseSlopes) :
    Vanishes ↔ RobustBand SparseSlopes := by
  apply vanishes_iff_robust h
  exact ⟨fun _ => False,fun _ _ => [],by simp,fun _ h => h.elim⟩

end GlobalDensity

/-! R72 (Claude): the one-pass ratio-cap scan of R71 §3.  Every scanned row is
accepted, meets an accepted point, or carries a saturated label, and at most
`k|P|/c` labels saturate. -/
namespace Cap

variable {β γ : Type}

theorem count_le_one_of_nodup [DecidableEq γ] (S : List γ) (hS : S.Nodup) (x : γ) :
    S.count x ≤ 1 := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have hn := (List.nodup_cons.mp hS)
    rw [List.count_cons]
    by_cases h : a = x
    · subst h
      have : S.count a = 0 := List.count_eq_zero.mpr hn.1
      simp [this]
    · have := ih hn.2
      simp [h]; omega

variable [DecidableEq γ]

/-- Total multiplicity of a duplicate-free list of labels is at most the length. -/
theorem sum_count_le (S : List γ) (hS : S.Nodup) (L : List γ) :
    (S.map (fun l => L.count l)).sum ≤ L.length := by
  induction L with
  | nil =>
    clear hS
    induction S with
    | nil => simp
    | cons a S ih => simpa using ih
  | cons x L ih =>
    have h1 : (S.map (fun l => (x :: L).count l)).sum =
        (S.map (fun l => L.count l)).sum + S.count x := by
      clear ih
      induction S with
      | nil => simp
      | cons a S ihS =>
        have := ihS hS.of_cons
        simp only [List.map_cons, List.sum_cons, List.count_cons] at this ⊢
        rw [this]
        by_cases h : x = a
        · subst h; simp; omega
        · have h' : ¬ a = x := fun e => h e.symm
          simp [h, h']; omega
    have h2 : S.count x ≤ 1 := count_le_one_of_nodup S hS x
    rw [h1, List.length_cons]
    omega

/-- At most `L.length / c` labels can each occur at least `c` times. -/
theorem saturated_bound (S : List γ) (hS : S.Nodup) (L : List γ) (c : Nat)
    (sat : ∀ l ∈ S, c ≤ L.count l) : c * S.length ≤ L.length := by
  have : c * S.length ≤ (S.map (fun l => L.count l)).sum := by
    clear hS
    induction S with
    | nil => simp
    | cons a S ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := ih (fun l hl => sat l (.tail _ hl))
      have := sat a (.head _)
      rw [Nat.mul_succ]; omega
  exact Nat.le_trans this (sum_count_le S hS L)

omit [DecidableEq γ] in
theorem length_flatMap_le (lab : β → List γ) (k : Nat) (A : List β)
    (h : ∀ e ∈ A, (lab e).length ≤ k) : (A.flatMap lab).length ≤ k * A.length := by
  induction A with
  | nil => simp
  | cons e A ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := ih (fun e he => h e (.tail _ he))
    have := h e (.head _)
    rw [Nat.mul_succ]; omega

/-- The one-pass capped scan: accept a row iff it is disjoint from the accepted
points and each of its labels has so far been charged fewer than `c` times. -/
def scan (pts : β → List Nat) (lab : β → List γ) (c : Nat) : List β → List β → List β
  | acc, [] => acc
  | acc, e :: es =>
    if (∀ x ∈ pts e, x ∉ acc.flatMap pts) ∧ (∀ l ∈ lab e, (acc.flatMap lab).count l < c)
    then scan pts lab c (acc ++ [e]) es else scan pts lab c acc es

theorem scan_extends (pts : β → List Nat) (lab : β → List γ) (c : Nat) :
    ∀ (es acc : List β), ∃ t, scan pts lab c acc es = acc ++ t := by
  intro es
  induction es with
  | nil => intro acc; exact ⟨[], by simp [scan]⟩
  | cons e es ih =>
    intro acc
    simp only [scan]
    split
    · obtain ⟨t, ht⟩ := ih (acc ++ [e]); exact ⟨[e] ++ t, by simp [ht]⟩
    · exact ih acc

/-- Stopping rule: every scanned row is accepted, meets an accepted point, or
carries a label charged at least `c` times at the end. -/
theorem scan_stop (pts : β → List Nat) (lab : β → List γ) (c : Nat) :
    ∀ (es acc : List β), ∀ e ∈ es,
      let P := scan pts lab c acc es
      e ∈ P ∨ (∃ x ∈ pts e, x ∈ P.flatMap pts) ∨ (∃ l ∈ lab e, c ≤ (P.flatMap lab).count l) := by
  intro es
  induction es with
  | nil => intro acc e he; cases he
  | cons f es ih =>
    intro acc e he
    simp only [scan]
    split
    · rename_i hacc
      rcases List.mem_cons.mp he with rfl | he
      · left
        obtain ⟨t, ht⟩ := scan_extends pts lab c es (acc ++ [e])
        rw [ht]; simp
      · exact ih _ e he
    · rename_i hrej
      rcases List.mem_cons.mp he with rfl | he
      · right
        obtain ⟨t, ht⟩ := scan_extends pts lab c es acc
        rw [ht]
        by_cases h1 : ∀ x ∈ pts e, x ∉ acc.flatMap pts
        · right
          have : ¬ ∀ l ∈ lab e, (acc.flatMap lab).count l < c := fun h2 => hrej ⟨h1, h2⟩
          obtain ⟨l, hl, hc⟩ : ∃ l ∈ lab e, ¬ (acc.flatMap lab).count l < c := by
            apply Classical.byContradiction
            intro hn; exact this (fun l hl => Classical.byContradiction fun hc => hn ⟨l, hl, hc⟩)
          refine ⟨l, hl, ?_⟩
          rw [List.flatMap_append, List.count_append]
          omega
        · left
          obtain ⟨x, hx, hm⟩ : ∃ x ∈ pts e, x ∈ acc.flatMap pts := by
            apply Classical.byContradiction
            intro hn; exact h1 (fun x hx hm => hn ⟨x, hx, hm⟩)
          exact ⟨x, hx, by rw [List.flatMap_append]; exact List.mem_append.mpr (.inl hm)⟩
      · exact ih acc e he

/-- With at most `k` labels per row, the saturated labels number at most
`k * |P| / c`. -/
theorem scan_saturated (pts : β → List Nat) (lab : β → List γ) (c k : Nat)
    (es acc : List β) (hk : ∀ e, (lab e).length ≤ k) (S : List γ) (hS : S.Nodup)
    (sat : ∀ l ∈ S, c ≤ ((scan pts lab c acc es).flatMap lab).count l) :
    c * S.length ≤ k * (scan pts lab c acc es).length :=
  Nat.le_trans (saturated_bound S hS _ c sat)
    (length_flatMap_le lab k _ (fun e _ => hk e))

end Cap

/-! ## Round 85. Global densities and uniform independent sets -/
namespace GlobalDensity.Gibbs
open Partition
noncomputable section
open Classical

abbrev Rows := List (List Nat)
def vertices (N : Nat) := List.range' 1 N
def row (q : Quad) := [q.a,q.b,q.c,q.d]
def count (N : Nat) (F : Rows) := Z 1 1 (vertices N) F
def occupation (N : Nat) (F : Rows) := used (vertices N) F
def hits (N : Nat) (F : Rows) (q : Quad) := hit 1 1 (vertices N) F (row q)

def Valid (N : Nat) (F : Rows) :=
  ∀ e ∈ F, ∃ q, Good N q ∧ e = row q

/-- At activity one the probability of each row is at most 1/sqrt(h). -/
def Capped (N : Nat) (F : Rows) :=
  ∀ q, Good N q → height q * (hits N F q)^2 ≤ (count N F)^2

variable {N k : Nat} {F : Rows}

/-- A sequence of greedy additions. Any violating row may be chosen
and a later step can test any earlier candidate again. -/
inductive Run (N : Nat) : Rows → Prop
  | start : Run N []
  | add {F : Rows} {q : Quad} (prev : Run N F) (g : Good N q)
      (test : (count N F)^2 < height q * (hits N F q)^2) : Run N (row q :: F)

theorem Run.valid (h : Run N F) : Valid N F := by
  induction h with
  | start => simp [Valid]
  | @add F q _ g _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨q,g,rfl⟩
    exact ih e he

theorem finish (h : Run N F) : ∃ G, Run N G ∧ F ⊆ G ∧ Capped N G := by
  induction F using (measure (count N)).wf.induction with
  | h F ih =>
    by_cases cap : Capped N F
    · exact ⟨F,h,List.Subset.refl _,cap⟩
    obtain ⟨q,bad⟩ := Classical.not_forall.mp cap
    obtain ⟨g,bad⟩ := Classical.not_imp.mp bad
    have pos : 0 < hits N F q := by
      by_cases zero : hits N F q = 0
      · simp [zero] at bad
      · omega
    have step : count N (row q :: F) + hits N F q = count N F :=
      update 1 1 (vertices N) F (row q)
    have less : count N (row q :: F) < count N F := by omega
    obtain ⟨G,run,sub,done⟩ := ih _ less (.add h g (Nat.lt_of_not_ge bad))
    exact ⟨G,run,fun _ x => sub (List.mem_cons_of_mem _ x),done⟩

theorem terminals : ∃ Fs : Nat → Rows, ∀ n, Run n (Fs n) ∧ Capped n (Fs n) := by
  have one (n : Nat) : ∃ F, Run n F ∧ Capped n F := by
    obtain ⟨F,r,_,c⟩ := finish (Run.start (N := n))
    exact ⟨F,r,c⟩
  exact ⟨fun n => Classical.choose (one n),fun n => Classical.choose_spec (one n)⟩

private theorem bounds {x : Nat} (h : x ∈ vertices N) : 1 ≤ x ∧ x ≤ N := by
  have := List.mem_range'_1.mp h
  omega

theorem positive (v : Valid N F) : 0 < count N F := by
  have h : free F [] := by
    intro e he
    obtain ⟨q,_,rfl⟩ := v e he
    simp [row]
  exact subsets_lower (B := []) (by simp) (by simp) h

/-- Lower bound with no cap assumption, for every subfamily of the pool. -/
theorem from_sidon {A : List Nat} {d : Nat} (v : Valid N F)
    (pk : 0 < k) (pd : 0 < d) (big : 8*k ≤ 2^d)
    (ha : InRange N A) (hs : IsCubeSidon A) (den : N ≤ k*A.length) :
    N * count N F ≤ 8*k*d * occupation N F := by
  have sub : A ⊆ vertices N := fun x hx => List.mem_range'_1.mpr (by have := ha.2 x hx; omega)
  have ok : free F A := by
    intro e he es
    obtain ⟨q,⟨_,ac,cd,db,_,eq⟩,rfl⟩ := v e he
    exact hs.no_crossing (es (.head _)) (es (.tail _ (.head _)))
      (es (.tail _ (.tail _ (.head _)))) (es (.tail _ (.tail _ (.tail _ (.head _)))))
      (by omega) ac (by omega) eq
  have len : (vertices N).length = N := List.length_range'
  simpa only [len,count,occupation] using occupancy_lower pk pd big ha.1 sub ok (by rw [len]; exact den)

/-- The upper bound averages the alteration inequality on the actual
sample, without assuming independent bits in that sample. -/
theorem to_sidon :
    ∃ C : Nat, ∀ N F, Capped N F → ∀ m : Nat, 0 < m →
      ∃ B, InRange N B ∧ IsCubeSidon B ∧
        m^3 * occupation N F ≤ (m^4*B.length + C*N)*count N F := by
  obtain ⟨C,cost⟩ := CapSum.tail (by decide : 3 ≤ 4)
  refine ⟨C,fun N F cap m pm => ?_⟩
  have ch : CapSum.Charge 4 N (count N F) (hits N F) := by
    simpa only [Nat.one_mul] using CapSum.half (N := N) (Z := count N F) (D := 1)
      (w := hits N F) (fun q g => by rw [Nat.one_mul]; exact cap q g)
  obtain ⟨L,good,cover,lim⟩ := cost N _ _ ch 1 (by decide)
  rw [Nat.one_mul] at lim
  let E := L.map row
  obtain ⟨B,hb,bs,hs,mx⟩ := cubeSidon_maximum (vertices N)
  refine ⟨B,⟨hb,fun _ h => bounds (bs h)⟩,hs,?_⟩
  have bd (A : List Nat) (s : A.Sublist (vertices N)) (_ : free F A) :
      m^3*A.length ≤ m^4*B.length + (E.filter fun e => decide (e ⊆ A)).length := by
    let W := E.filter fun e => decide (e ⊆ A)
    have valid (e) (he : e ∈ W) : e.Nodup ∧ e.length = 4 := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
      exact ⟨(good q hq).1.nodup,rfl⟩
    obtain ⟨T,nt,ta,no,le⟩ := Selection.four_uniform m 1 (by decide) pm A
      (s.nodup List.nodup_range') W valid
    have tv := List.Subset.trans ta s.subset
    have sid : IsCubeSidon T := by
      apply cubeSidon_of_avoids_collisions (N := N) (fun x hx => bounds (tv hx))
      rintro q g ⟨a,b,c,d⟩
      have sub : row q ⊆ T := by simp [row,List.cons_subset,a,b,c,d]
      have mem : q ∈ L := cover q g (by rw [Nat.one_pow]; exact (CapSum.height_bounds g).1)
      exact no (row q) (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q,mem,rfl⟩,
        decide_eq_true (List.Subset.trans sub ta)⟩) sub
    simp only [Nat.mul_one,Nat.one_pow,Nat.one_mul] at le
    exact Nat.le_trans le (Nat.add_le_add_right (Nat.mul_le_mul_left _ (mx T nt tv sid)) _)
  have h := average (vertices N) F E (m^3) (m^4*B.length) bd
  rw [Nat.add_mul]
  refine Nat.le_trans h (Nat.add_le_add_left ?_ _)
  unfold E
  rw [List.map_map]
  exact lim

/-- Uniform in the prefix and in the choice of a capped family. -/
theorem extract :
    ∀ k : Nat, 0 < k → ∃ j, 0 < j ∧ ∀ N F, Valid N F → Capped N F →
      N * count N F ≤ k * occupation N F →
      ∃ B, InRange N B ∧ IsCubeSidon B ∧ N ≤ j*B.length := by
  obtain ⟨C,upper⟩ := to_sidon
  intro k pk
  let m := 2*k*C+1
  have pm : 0 < m := Nat.succ_pos _
  refine ⟨2*k*m,Nat.mul_pos (by omega) pm,fun N F v cap den => ?_⟩
  obtain ⟨B,hb,hs,h⟩ := upper N F cap m pm
  refine ⟨B,hb,hs,?_⟩
  have lo := Nat.mul_le_mul_left (m^3) den
  have hi := Nat.mul_le_mul_left k h
  have small := Nat.mul_le_mul_right (N * count N F)
    (Nat.le_trans (show 2*k*C ≤ m by omega) (Nat.le_self_pow (by decide : 3 ≠ 0) m))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (n := 3) pm) (positive v))
  grind

def MeanVanishes (Fs : Nat → Rows) :=
  ∀ k : Nat, 0 < k → ∃ M, ∀ n, M ≤ n → k * occupation n (Fs n) ≤ n * count n (Fs n)

/-- At the single fixed activity and exponent (1, 1/2), independently
of the choices in the greedy procedure. -/
theorem vanishes_iff {Fs : Nat → Rows}
    (v : ∀ n, Valid n (Fs n)) (c : ∀ n, Capped n (Fs n)) :
    Vanishes ↔ MeanVanishes Fs := by
  constructor
  · intro van k pk
    obtain ⟨j,pj,ex⟩ := extract k pk
    obtain ⟨M,cap⟩ := van (2*j) (by omega)
    refine ⟨M+1,fun n hn => Nat.le_of_not_gt fun gt => ?_⟩
    obtain ⟨B,hb,hs,big⟩ := ex n _ (v n) (c n) (Nat.le_of_lt gt)
    have := cap n (by omega) B hb hs
    rw [Nat.mul_assoc,Nat.one_mul] at this
    omega
  · intro van k pk
    let d := 8*k
    have pd : 0 < d := by unfold d; omega
    obtain ⟨M,small⟩ := van (2*(8*k*d)) (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) pd))
    refine ⟨M+1,fun n hn A ha hs => ?_⟩
    rw [Nat.one_mul]
    apply Nat.le_of_not_gt
    intro gt
    have lo := from_sidon (v n) pk pd (Nat.le_of_lt Nat.lt_two_pow_self) ha hs (Nat.le_of_lt gt)
    have hi := small n (by omega)
    rw [Nat.mul_assoc] at hi
    have := Nat.mul_pos (by omega : 0 < n) (positive (v n))
    omega

/-- The original all-prefix question likewise asks for a linear mean
uniformly on all nonempty prefixes. No passage from limsup to liminf. -/
theorem linear_iff {Fs : Nat → Rows}
    (v : ∀ n, Valid n (Fs n)) (c : ∀ n, Capped n (Fs n)) :
    (∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧ A.length*k ≥ N) ↔
    ∃ k : Nat, 0 < k ∧ ∀ n, 0 < n → n * count n (Fs n) ≤ k * occupation n (Fs n) := by
  constructor
  · rintro ⟨k,pk,h⟩
    refine ⟨8*k*(8*k),Nat.mul_pos (by omega) (by omega),fun n pn => ?_⟩
    obtain ⟨A,nd,b,hs,den⟩ := h n pn
    exact from_sidon (v n) pk (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
      ⟨nd,b⟩ hs (by rw [Nat.mul_comm]; exact den)
  · rintro ⟨k,pk,h⟩
    obtain ⟨j,pj,ex⟩ := extract k pk
    refine ⟨j,pj,fun n pn => ?_⟩
    obtain ⟨B,⟨nd,b⟩,hs,den⟩ := ex n _ (v n) (c n) (h n pn)
    exact ⟨B,nd,b,hs,by rw [Nat.mul_comm]; exact den⟩

/-- On an arbitrary restriction S, keep precisely the vertices with
marginal greater than 7/15 in the uniform independent-set measure. -/
def high (S : List Nat) (F : Rows) :=
  S.filter fun x => decide (7*Z 1 1 S F < 15*hit 1 1 S F [x])

theorem high_sidon {N : Nat} {S : List Nat} {F : Rows} (s : InRange N S)
    (cover : ∀ q, Good N q → QuadInside S q → row q ∈ F) :
    InRange N (high S F) ∧ IsCubeSidon (high S F) := by
  have sub : high S F ⊆ S := List.filter_sublist.subset
  have range : InRange N (high S F) := ⟨s.1.filter _,fun x hx => s.2 x (sub hx)⟩
  refine ⟨range,cubeSidon_of_avoids_collisions range.2 ?_⟩
  rintro q g ⟨a,b,c,d⟩
  have all : row q ⊆ high S F := by simp [row,List.cons_subset,a,b,c,d]
  obtain ⟨x,hx,le⟩ := row_ceiling s.1 g.nodup (List.Subset.trans all sub)
    (cover q g ⟨sub a,sub b,sub c,sub d⟩)
  exact Nat.not_lt_of_ge le (of_decide_eq_true (List.mem_filter.mp (all hx)).2)

def Pool (N : Nat) (F : Rows) := Valid N F ∧ ∀ q, Good N q → row q ∈ F

theorem pool_exists (N : Nat) : ∃ F, Pool N F := by
  obtain ⟨_,cover⟩ := CapSum.tail (by decide : 3 ≤ 4)
  obtain ⟨L,good,all,_⟩ := cover N 1 (fun _ => 0)
    (fun _ _ _ _ _ => by simp) 1 (by decide)
  refine ⟨L.map row,fun e he => ?_,fun q g =>
    List.mem_map.mpr ⟨q,all q g (by rw [Nat.one_pow]; exact (CapSum.height_bounds g).1),rfl⟩⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  exact ⟨q,(good q hq).1,rfl⟩

private theorem pool_iff {A : List Nat} (pool : Pool N F) (s : A ⊆ vertices N) :
    free F A ↔ IsCubeSidon A := by
  constructor
  · intro ok
    apply cubeSidon_of_avoids_collisions (N := N) (fun _ h => bounds (s h))
    rintro q g ⟨a,b,c,d⟩
    exact ok _ (pool.2 q g) (by simp [row,List.cons_subset,a,b,c,d])
  · intro hs e he es
    obtain ⟨q,⟨_,ac,cd,db,_,eq⟩,rfl⟩ := pool.1 e he
    exact hs.no_crossing (es (.head _)) (es (.tail _ (.head _)))
      (es (.tail _ (.tail _ (.head _)))) (es (.tail _ (.tail _ (.tail _ (.head _)))))
      (by omega) ac (by omega) eq

/-- Two scores, the high marginal count or twice the mean number
of isolated residual vertices. Use a single denominator at all sizes. -/
def score (N : Nat) (F : Rows) (useIdle : Bool) :=
  if useIdle then idle N F else passes F

def units (N : Nat) (useIdle : Bool) := if useIdle then denominator N else 1

/-- Probability numerator and denominator for the average over the
N(N+1)/2 vertices of the suffixes of a uniform permutation. In the
isolated case this is twice the probability. -/
def numerator (N : Nat) (F : Rows) (u : Bool) :=
  2 * chain (score N F u) (vertices N)

def normalizer (N : Nat) (u : Bool) := units N u * orders N * N * (N+1)

theorem normalizer_pos (pn : 0 < N) (u : Bool) : 0 < normalizer N u := by
  have p : 0 < units N u := by
    unfold units denominator
    split
    · exact orders_pos _
    · decide
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p (orders_pos _)) pn) (Nat.succ_pos _)

/-- The normalized average R lies between (f/N)^80 and 2f/(N+1),
where f is the true maximum. This statement also covers N = 0. -/
theorem restriction_bounds (pool : Pool N F) (u : Bool) :
    ∃ B, InRange N B ∧ IsCubeSidon B ∧
      (∀ A, InRange N A → IsCubeSidon A → A.length ≤ B.length) ∧
      normalizer N u * B.length^80 ≤ numerator N F u * N^80 ∧
      (N+1) * numerator N F u ≤ 2*B.length*normalizer N u := by
  obtain ⟨B,nb,bs,hs,mx⟩ := cubeSidon_maximum (vertices N)
  have ok := (pool_iff pool bs).mpr hs
  have emp := free_down F (List.nil_subset _) ok
  have nd : (vertices N).Nodup := List.nodup_range'
  have len : (vertices N).length = N := List.length_range'
  have four (e) (he : e ∈ F) : e.length ≤ 4 := by
    obtain ⟨q,_,rfl⟩ := pool.1 _ he
    exact Nat.le_refl _
  have small (S : List Nat) (ns : S.Nodup) (sub : S ⊆ vertices N) : S.length ≤ N :=
    Nat.le_trans (ns.length_le_of_subset sub) (Nat.le_of_eq len)
  have pay (S : List Nat) (ns : S.Nodup) (sub : S ⊆ vertices N) :
      units N u * (S.map (excess S F)).sum ≤ Z 1 1 S F * score N F u S := by
    cases u with
    | false => simpa [score,units] using passes_pay ns F
    | true => exact idle_pay ns (small S ns sub) emp four
  have up (S : List Nat) (ns : S.Nodup) (sub : S ⊆ vertices N) :
      score N F u S ≤ units N u * B.length := by
    cases u with
    | false =>
      obtain ⟨n,h⟩ := high_sidon (F := F)
        (show InRange N S from ⟨ns,fun _ m => bounds (sub m)⟩) (fun q g _ => pool.2 q g)
      have s : high S F ⊆ vertices N := List.Subset.trans List.filter_sublist.subset sub
      exact Nat.le_trans (mx _ n.1 s h) (by simp [units])
    | true =>
      apply idle_upper ns (small S ns sub) emp
      intro A na sa ha
      have av := List.Subset.trans sa sub
      exact mx A na av ((pool_iff pool av).mp ha)
  have lo := restriction_lower nd nb bs ok pay
  have hi := chain_upper nd up
  rw [len] at lo hi
  refine ⟨B,⟨nb,fun _ h => bounds (bs h)⟩,hs,?_,lo,?_⟩
  · intro A ha sid
    exact mx A ha.1 (fun x h => List.mem_range'_1.mpr (by have := ha.2 x h; omega)) sid
  · unfold numerator normalizer
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hi) (Nat.le_of_eq (by ac_rfl))

private theorem restriction_large {A : List Nat} {k : Nat} (pool : Pool N F) (u : Bool)
    (ha : InRange N A) (hs : IsCubeSidon A) (den : N ≤ k*A.length) (pn : 0 < N) :
    normalizer N u ≤ k^80 * numerator N F u := by
  obtain ⟨B,_,_,mx,lo,_⟩ := restriction_bounds pool u
  have b := Nat.le_trans den (Nat.mul_le_mul_left k (mx A ha hs))
  have p := Nat.pow_le_pow_left b 80
  rw [Nat.mul_pow] at p
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 80) pn)
  exact Nat.le_trans (Nat.mul_le_mul_left _ p) (by
    rw [Nat.mul_left_comm, Nat.mul_assoc (k^80) (numerator N F u)]
    exact Nat.mul_le_mul_left _ lo)

theorem restriction_vanishes_iff {Fs : Nat → Rows} (pool : ∀ n, Pool n (Fs n)) (u : Bool) :
    Vanishes ↔ ∀ k : Nat, 0 < k → ∃ M, ∀ n, M ≤ n →
      k * numerator n (Fs n) u ≤ normalizer n u := by
  constructor
  · intro van k pk
    obtain ⟨M,small⟩ := van (2*k) (by omega)
    refine ⟨M,fun n hn => ?_⟩
    obtain ⟨B,hb,hs,_,_,hi⟩ := restriction_bounds (pool n) u
    have le := small n hn B hb hs
    rw [Nat.one_mul] at le
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.mul_left_comm]
    refine Nat.le_trans (Nat.mul_le_mul_left k hi) ?_
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm k 2]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro van k pk
    obtain ⟨M,small⟩ := van (k^80+1) (Nat.succ_pos _)
    refine ⟨M+1,fun n hn A ha hs => ?_⟩
    rw [Nat.one_mul]
    apply Nat.le_of_not_gt
    intro gt
    have hi := small n (by omega)
    have lo := restriction_large (pool n) u ha hs (Nat.le_of_lt gt) (by omega)
    have p := normalizer_pos (N := n) (by omega) u
    rw [Nat.succ_mul] at hi
    have z : numerator n (Fs n) u = 0 := by omega
    rw [z,Nat.mul_zero] at lo
    omega

theorem restriction_linear_iff {Fs : Nat → Rows} (pool : ∀ n, Pool n (Fs n)) (u : Bool) :
    (∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧ A.length*k ≥ N) ↔
    ∃ k : Nat, 0 < k ∧ ∀ n, 0 < n → normalizer n u ≤ k * numerator n (Fs n) u := by
  constructor
  · rintro ⟨k,pk,h⟩
    refine ⟨k^80,Nat.pow_pos pk,fun n pn => ?_⟩
    obtain ⟨A,nd,b,hs,den⟩ := h n pn
    exact restriction_large (pool n) u ⟨nd,b⟩ hs (by rw [Nat.mul_comm]; exact den) pn
  · rintro ⟨k,pk,h⟩
    refine ⟨2*k,by omega,fun n pn => ?_⟩
    obtain ⟨B,⟨nd,b⟩,hs,_,_,hi⟩ := restriction_bounds (pool n) u
    refine ⟨B,nd,b,hs,?_⟩
    have le := Nat.mul_le_mul_left (n+1) (h n pn)
    rw [Nat.mul_left_comm (n+1) k] at le
    have r := Nat.le_trans le (Nat.mul_le_mul_left k hi)
    rw [← Nat.mul_assoc] at r
    have := Nat.le_of_mul_le_mul_right r (normalizer_pos pn u)
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans this (Nat.le_of_eq (by ac_rfl)))

/-! ## Round 87. Exactly half the vertices -/

/-- A uniformly random half, followed by a uniform independent subset.
The quotient halfIdle / halfUnits is the expected residual isolate
count divided by the size of the original prefix. -/
def halfIdle (N : Nat) (F : Rows) := Half.idleCount (vertices N) F (N/2)
def halfUnits (N : Nat) := N * Half.normal (vertices N) (N/2)

theorem halfUnits_pos (pn : 0 < N) : 0 < halfUnits N :=
  Nat.mul_pos pn (Half.normal_pos (V := vertices N) List.nodup_range'
    (by simp [vertices]; omega))

theorem pool_capped (pool : Pool N F) : Capped N F := by
  intro q hq
  have z : hits N F q = 0 := by
    have le := mass_mono 1 1 (vertices N) (g := fun A => row q ⊆ A ∧ free F A)
      (h := fun _ => False) (fun _ s => s.2 _ (pool.2 _ hq) s.1)
    have nil (V : List Nat) : mass 1 1 V (fun _ => False) = 0 := by
      induction V <;> simp_all [mass]
    rw [nil] at le
    exact Nat.eq_zero_of_le_zero le
  simp [z]

theorem half_lower {A : List Nat} (v : Valid N F) (pk : 0 < k)
    (ha : InRange N A) (hs : IsCubeSidon A) (den : N ≤ k*A.length)
    (big : 72 ≤ N) (lim : 6*Half.cutoff k (96*k) ≤ N) :
    halfUnits N ≤ Half.loss k (96*k) * halfIdle N F := by
  have sub : A ⊆ vertices N := fun x hx => List.mem_range'_1.mpr (by have := ha.2 x hx; omega)
  have ok : free F A := by
    intro e he es
    obtain ⟨q,⟨_,ac,cd,db,_,eq⟩,rfl⟩ := v e he
    exact hs.no_crossing (es (.head _)) (es (.tail _ (.head _)))
      (es (.tail _ (.tail _ (.head _)))) (es (.tail _ (.tail _ (.tail _ (.head _)))))
      (by omega) ac (by omega) eq
  have four (e) (he : e ∈ F) : e.length ≤ 4 := by
    obtain ⟨q,_,rfl⟩ := v _ he
    exact Nat.le_refl _
  have len : (vertices N).length = N := List.length_range'
  have p := Half.density_idle (V := vertices N) List.nodup_range' ha.1 sub ok four pk (d := 96*k)
    (by omega) (by rw [show 8*(12*k) = 96*k by omega];exact Nat.le_of_lt Nat.lt_two_pow_self)
    (by omega) (j := N/2) (by omega) (by omega) (by omega) (by omega)
  rw [len] at p
  exact p

/-- Only the original full-vertex law needs the caps. -/
theorem half_extract (k : Nat) (pk : 0 < k) :
    ∃ r, 0 < r ∧ ∀ N F, 0 < N → Valid N F → Capped N F →
      halfUnits N ≤ k * halfIdle N F →
      ∃ B, InRange N B ∧ IsCubeSidon B ∧ N ≤ r*B.length := by
  obtain ⟨r,pr,u⟩ := extract (8*k*(8*k)) (by exact Nat.mul_pos (by omega) (by omega))
  refine ⟨r,pr,fun N F pn v cap den => u N F v cap ?_⟩
  have ok : free F [] := by
    intro e he
    obtain ⟨q,_,rfl⟩ := v _ he
    simp [row]
  have len : (vertices N).length = N := List.length_range'
  have ex : ∃ A, A.Nodup ∧ A ⊆ vertices N ∧ free F A ∧ N ≤ k*A.length := by
    apply Classical.byContradiction
    intro no
    have mx (A : List Nat) (na : A.Nodup) (s : A ⊆ vertices N) (f : free F A) :
        A.length ≤ N / k := (Nat.le_div_iff_mul_le pk).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_of_not_ge (fun ge => no ⟨A,na,s,f,ge⟩))
    have l := Nat.mul_le_mul_left k (Half.idle_le (V := vertices N)
      List.nodup_range' ok mx (N/2))
    rw [Nat.mul_left_comm k 2,← Nat.mul_assoc k (N/k)] at l
    have r := Nat.le_trans l (Nat.mul_le_mul_right _ (Nat.mul_div_le N k))
    have p := halfUnits_pos pn
    change 2 * (k * halfIdle N F) ≤ halfUnits N at r
    omega
  obtain ⟨A,na,sub,fr,large⟩ := ex
  have e := occupancy_lower pk (d := 8*k) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
    na sub fr (by omega)
  rw [len] at e
  exact e

theorem half_vanishes_iff {Fs : Nat → Rows}
    (v : ∀ n, Valid n (Fs n)) (c : ∀ n, Capped n (Fs n)) :
    Vanishes ↔ ∀ k : Nat, 0 < k → ∃ M, ∀ n, M ≤ n →
      k * halfIdle n (Fs n) ≤ halfUnits n := by
  constructor
  · intro van k pk
    obtain ⟨r,pr,ex⟩ := half_extract k pk
    obtain ⟨M,cap⟩ := van (2*r) (by omega)
    refine ⟨M+1,fun n hn => Nat.le_of_not_gt fun gt => ?_⟩
    obtain ⟨B,hb,hs,big⟩ := ex n _ (by omega) (v n) (c n) (Nat.le_of_lt gt)
    have := cap n (by omega) B hb hs
    rw [Nat.mul_assoc,Nat.one_mul] at this
    omega
  · intro van k pk
    obtain ⟨M,small⟩ := van (Half.loss k (96*k)+1) (Nat.succ_pos _)
    refine ⟨M+72+6*Half.cutoff k (96*k),fun n hn A ha hs => ?_⟩
    rw [Nat.one_mul]
    apply Nat.le_of_not_gt
    intro gt
    have hi := small n (by omega)
    have lo := half_lower (v n) pk ha hs (Nat.le_of_lt gt) (by omega) (by omega)
    have p := halfUnits_pos (N := n) (by omega)
    rw [Nat.succ_mul] at hi
    have z : halfIdle n (Fs n) = 0 := by omega
    rw [z,Nat.mul_zero] at lo
    omega

/-- The strict all-prefix problem is equivalent to an eventual uniform
lower bound on the half-size statistic. Singletons handle small N. -/
theorem half_linear_iff {Fs : Nat → Rows}
    (v : ∀ n, Valid n (Fs n)) (c : ∀ n, Capped n (Fs n)) :
    (∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ IsCubeSidon A ∧ A.length*k ≥ N) ↔
    ∃ k : Nat, 0 < k ∧ ∃ M, ∀ n, M ≤ n → halfUnits n ≤ k * halfIdle n (Fs n) := by
  constructor
  · rintro ⟨k,pk,h⟩
    refine ⟨Half.loss k (96*k),Half.loss_pos pk (by omega),72+6*Half.cutoff k (96*k),
      fun n hn => ?_⟩
    obtain ⟨A,nd,b,hs,den⟩ := h n (by omega)
    exact half_lower (v n) pk ⟨nd,b⟩ hs (by rw [Nat.mul_comm]; exact den) (by omega) (by omega)
  · rintro ⟨k,pk,M,h⟩
    obtain ⟨r,pr,u⟩ := half_extract k pk
    refine ⟨M+r,by omega,fun n pn => ?_⟩
    by_cases small : n < M
    · exact ⟨[1],by simp,by simp [pn],cubeSidon_1_to_4.subset (by simp),by simp;omega⟩
    obtain ⟨B,⟨nb,b⟩,hs,den⟩ := u n _ pn (v n) (c n) (h n (by omega))
    exact ⟨B,nb,b,hs,by rw [Nat.mul_comm];exact Nat.le_trans den (Nat.mul_le_mul_right _ (by omega))⟩

/-- A population containing at most R collisions forces a large container
or an expensive encoding, even for covers of just its Sidon subsets. -/
theorem sidon_cover_width {V : List Nat} {Cs : Rows} {a b d R : Nat}
    (pos : 0 < a+b) (ran : InRange N V)
    (few : Count (fun q => Good N q ∧ QuadInside V q) R)
    (cov : ∀ A : List Nat, A.Sublist V → IsCubeSidon A → ∃ D ∈ Cs, A ⊆ D)
    (small : ∀ D ∈ Cs, d ≤ (Partition.outside D V).length) :
    ((a+b)^4-b^4)^R * (a+b)^d ≤ ((a+b)^4)^R * (Cs.length * a^d) := by
  obtain ⟨L,le,all⟩ := few
  let G := (L.filter fun q => decide (Good N q ∧ QuadInside V q)).map row
  have valid (f) (hf : f ∈ G) : f.Nodup ∧ f ⊆ V ∧ f.length = 4 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
    obtain ⟨g,x,y,z,w⟩ := of_decide_eq_true (p := Good N q ∧ QuadInside V q)
      (List.mem_filter.mp hq).2
    exact ⟨g.nodup,by simp [row,List.cons_subset,x,y,z,w],rfl⟩
  have f (A) (s : List.Sublist A V) (freeA : free G A) : IsCubeSidon A := by
    apply cubeSidon_of_avoids_collisions (N := N) (fun _ h => ran.2 _ (s.subset h))
    rintro q g ⟨x,y,z,w⟩
    have u : Good N q ∧ QuadInside V q := ⟨g,s.subset x,s.subset y,s.subset z,s.subset w⟩
    exact freeA _ (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨all _ u,decide_eq_true u⟩,rfl⟩)
      (by simp [row,List.cons_subset,x,y,z,w])
  have h := width_lower a b pos ran.1 valid (fun A s g => cov A s (f A s g)) small
  have size : G.length ≤ R := by
    unfold G; rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) le
  have u := Nat.pow_le_pow_left (Nat.sub_le ((a+b)^4) (b^4)) (R-G.length)
  have v := Nat.mul_le_mul u h
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel size,
    ← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel size] at v
  exact v

/-- Bernoulli retention b/(a+b) on an arbitrary subpopulation of the
prefix. Every Sidon set there omits at least t points. -/
theorem sidon_probability_upper {V : List Nat} {t : Nat} (pool : Pool N F)
    (ran : InRange N V) (cap : ∀ A : List Nat, A.Sublist V → IsCubeSidon A →
      A.length+t ≤ V.length) (a b : Nat) :
    ((a+b)^4)^t * Z a b V F ≤ ((a+b)^4-b^4)^t * (a+b)^V.length := by
  let G := F.filter fun e => decide (e ⊆ V)
  have val (e) (he : e ∈ G) : e.Nodup ∧ e ⊆ V ∧ e.length = 4 := by
    obtain ⟨hf,sub⟩ := List.mem_filter.mp he
    obtain ⟨q,hq,rfl⟩ := pool.1 e hf
    exact ⟨hq.nodup,of_decide_eq_true sub,rfl⟩
  have lower : Z a b V F ≤ Z a b V G :=
    mass_mono a b V fun _ h e he => h e (List.mem_filter.mp he).1
  refine Nat.le_trans (Nat.mul_le_mul_left _ lower) (transversal_upper a b ran.1 val ?_)
  intro D hd
  let A := V.filter fun x => decide (x ∉ D)
  have s : A.Sublist V := List.filter_sublist
  have r : V.length ≤ A.length+D.length := by
    let B := V.filter fun x => !decide (x ∉ D)
    have sub : B ⊆ D := fun x hx => by simpa using (List.mem_filter.mp hx).2
    have nb : B.Nodup := ran.1.filter _
    have eq : (A ++ B).length = V.length :=
      (List.filter_append_perm (fun x => decide (x ∉ D)) V).length_eq
    rw [List.length_append] at eq
    have := nb.length_le_of_subset sub
    omega
  apply Classical.byContradiction
  intro no
  have sid : IsCubeSidon A := by
    apply cubeSidon_of_avoids_collisions (N := N) (fun _ h => ran.2 _ (s.subset h))
    rintro q g ⟨x,y,z,w⟩
    have sub : row q ⊆ A := by simp [row,List.cons_subset,x,y,z,w]
    exact no ⟨row q,List.mem_filter.mpr ⟨pool.2 q g,decide_eq_true (List.Subset.trans sub s.subset)⟩,
      fun i hi => of_decide_eq_true (List.mem_filter.mp (sub hi)).2⟩
  have := cap A s sid
  omega

/-- **R89 (341) for the real cube rows.** Write `W = keep B V` for the
population left after deleting the blocked points `B`, and let `T` be
isolated in `W`: no collision row that fits inside `W` meets `T`. Then the
`F`-free (hence Sidon) subsets of `V` presenting at most `M` of the
`|T ∩ W|` free coordinates are at most a
`2^{|B∩V|} p^{-K} q^{-M} ((p+q)/2)^{|T∩W|}` fraction of all of them,
for every `q ≤ p` and `K + M = |T ∩ W|`. The lift factor `2^{|B∩V|}` is
exactly the entropy that R89 §7 pays for the blocked points. -/
theorem cube_free_bits {V B T : List Nat} {p q K M : Nat} (pool : Pool N F) (hq : q ≤ p)
    (iso : ∀ z ∈ T, ∀ r : Quad, Good N r → row r ⊆ FreeBits.keep B V → z ∉ row r)
    (hKM : K + M = Concentration.cnt (FreeBits.mem' T) (FreeBits.keep B V)) :
    mass 1 1 V (fun A => free F A ∧ Concentration.cnt (FreeBits.mem' T) A ≤ M)
        * (p ^ K * q ^ M * 2 ^ Concentration.cnt (FreeBits.mem' T) (FreeBits.keep B V))
      ≤ 2 ^ Concentration.cnt (FreeBits.mem' B) V
        * ((p + q) ^ Concentration.cnt (FreeBits.mem' T) (FreeBits.keep B V)
            * Z 1 1 V F) :=
  FreeBits.isolated_tail B T hq V F (fun f hf sub z hz => by
    obtain ⟨r, hr, rfl⟩ := pool.1 f hf
    exact iso z hz r hr sub) K M hKM

/-- A row-free point of the sample is an exact fair coin: half of the Sidon
subsets of a nodup population contain it. This is the lower bound behind
the review of R89 §7 — the overage `ℓ(θ)` is at least `(1/2-θ)` times the
density of points lying in no collision row. -/
theorem isolated_fair {V : List Nat} {z : Nat} (nd : V.Nodup) (hz : z ∈ V)
    (iso : ∀ r : Quad, Good N r → z ∉ row r) (pool : Pool N F) :
    2 * mass 1 1 V (fun A => free F A ∧ z ∈ A) = Z 1 1 V F :=
  FreeBits.toggle_half z V F nd hz (fun f hf => by
    obtain ⟨r, hr, rfl⟩ := pool.1 f hf
    exact iso r hr)

/-- The fair-bit assertion for isolation in the sample V itself. -/
theorem induced_fair {V : List Nat} {z : Nat} (nd : V.Nodup) (hz : z ∈ V)
    (iso : ∀ r : Quad, Good N r → row r ⊆ V → z ∉ row r) (pool : Pool N F) :
    2 * mass 1 1 V (fun A => free F A ∧ z ∈ A) = Z 1 1 V F :=
  FreeBits.induced_half nd hz F (fun e he sub => by
    obtain ⟨r, hr, rfl⟩ := pool.1 e he
    exact iso r hr sub)

/-- A tail-independent V works even when the containers have to cover
the full Sidon property. H is fixed before sending N to infinity. -/
theorem tail_cover_width {V : List Nat} {Cs : Rows} {a b d H : Nat}
    (pos : 0 < a+b) (ran : InRange N V)
    (tail : ∀ q, Good N q → QuadInside V q → height q ≤ H)
    (cov : ∀ A : List Nat, A.Sublist V → IsCubeSidon A → ∃ D ∈ Cs, A ⊆ D)
    (small : ∀ D ∈ Cs, d ≤ (Partition.outside D V).length) :
    ((a+b)^4-b^4)^(H^4*N) * (a+b)^d ≤ ((a+b)^4)^(H^4*N) * (Cs.length * a^d) :=
  sidon_cover_width pos ran ((finite_count H N).mono (fun q h =>
    ⟨h.1,tail q h.1 h.2⟩)) cov small

/-- **R92 deletion chain for the actual cube rows.** `H` is a list of points
meeting every collision row of the prefix (equivalently, the complement of a
Sidon set), and `low` marks the deletion stages of `V` whose conditional
marginal is at most `s/t`. Then the number `n` of low stages obeys
`(2(t-s))^n ≤ 2^{|H ∩ V|} t^n`. This is the integer form of the R91 §4
entropy count, with the chain-rule constant instead of `1/(1-H₂(θ))`:
at `s/t = 7/15` it gives `n ≤ 10.75|H ∩ V|` rather than `n ≤ 312|H ∩ V|`.
Everything is conditional on the suffix populations, which are exactly the
ones the R85 (320) log-partition drop uses. -/
theorem cube_chain_hit {V H : List Nat} {s t : Nat} (low : Nat → Prop)
    (pool : Pool N F)
    (meets : ∀ q : Quad, Good N q → ∃ z ∈ row q, z ∈ H)
    (hyp : ∀ (x : Nat) (W : List Nat), (x :: W) <:+ V → low x →
        t * Z 1 1 W (FreeBits.cond x F) ≤ s * Z 1 1 (x :: W) F) :
    (2 * (t - s)) ^ Concentration.cnt low V
      ≤ 2 ^ Concentration.cnt (FreeBits.mem' H) V * t ^ Concentration.cnt low V :=
  Chain.low_le_hit low s t H V F (fun f hf => by
    obtain ⟨q, hq, rfl⟩ := pool.1 f hf
    exact meets q hq) hyp

/-- **R92 for the actual cube rows: (319) at `M = 0`.** For any collision
row of the prefix inside the sample, the four marginals sum to at most
`28/15`. -/
theorem cube_row_sum {V : List Nat} {q : Quad} (nd : V.Nodup) (pool : Pool N F)
    (g : Good N q) (sub : row q ⊆ V) :
    15 * (hit 1 1 V F [q.a] + hit 1 1 V F [q.b] + hit 1 1 V F [q.c]
        + hit 1 1 V F [q.d])
      ≤ 28 * Z 1 1 V F :=
  Partition.row_sum nd g.nodup sub (pool.2 q g)

/-- On each cube row, three times the positive excess over 7/15
is at most the deficit in the sum bound. The factor three is sharp. -/
theorem cube_row_excess {V : List Nat} {q : Quad} (nd : V.Nodup) (pool : Pool N F)
    (g : Good N q) (sub : row q ⊆ V) :
    ((row q).map (fun x => 15 * hit 1 1 V F [x] +
      3 * (15 * hit 1 1 V F [x] - 7 * Z 1 1 V F))).sum ≤ 28 * Z 1 1 V F :=
  RowExcess.cubes nd pool.1 g (pool.2 q g) sub

/-- **R93 (357) at `d₂(q) = 0`, for the real cube rows.** If every other
forbidden row meets `row q` in at most one point, the coefficient three of
`cube_row_excess` improves to the sharp `11/3`: scaled by 45,
`Σ_{x ∈ row q} (45·mₓ + 165·(mₓ - 7/15)₊) ≤ 84`, i.e.
`(11/3)·Σ(mₓ-7/15)₊ ≤ 28/15 - Σ mₓ`. The constant `11/3` cannot be raised:
on the prefix through 16 the row `{1,9,10,12}` has `d₂ = 0`, hits
`53,49,53,53` out of `Z = 113`, and equality holds. -/
theorem cube_row_sharp {V : List Nat} {q : Quad} (nd : V.Nodup) (pool : Pool N F)
    (g : Good N q) (sub : row q ⊆ V)
    (thin : ∀ f ∈ F, row q ⊆ f ∨
      ∀ x ∈ f, ∀ z ∈ f, x ∈ row q → z ∈ row q → x = z) :
    ((row q).map (fun x => 45 * hit 1 1 V F [x] +
      11 * (15 * hit 1 1 V F [x] - 7 * Z 1 1 V F))).sum ≤ 84 * Z 1 1 V F :=
  RowSharp.cubes nd g (pool.2 q g) sub thin

/-- Two shared points appear on the same side in both identities,
or on opposite sides in both. The private pairs are written in order. -/
def aligned (E f : List Nat) : Prop :=
  ∃ x y u v s t : Nat, x < y ∧ u < v ∧ s < t ∧ x ∈ E ∧ y ∈ E ∧ x ∈ f ∧ y ∈ f ∧
    u ∈ Partition.outside f E ∧ v ∈ Partition.outside f E ∧ s ∈ Partition.outside E f ∧ t ∈ Partition.outside E f ∧
    ((x^3+y^3 = u^3+v^3 ∧ x^3+y^3 = s^3+t^3) ∨
     (x^3+v^3 = y^3+u^3 ∧ x^3+t^3 = y^3+s^3))

/-- For aligned overlaps the two private pairs form a third forbidden
support. This uses completeness on the prefix, even when sampling. -/
theorem aligned_closed {E f : List Nat} (pool : Pool N F) (e : E ∈ F) (r : f ∈ F)
    (a : aligned E f) : ¬free F (Partition.outside E f ++ Partition.outside f E) := by
  have ran (L : List Nat) (m : L ∈ F) : L ⊆ vertices N := by
    obtain ⟨q,g,rfl⟩ := pool.1 L m
    intro z hz
    apply List.mem_range'_1.mpr
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hz
    unfold Good at g
    omega
  intro fr
  let A := Partition.outside E f ++ Partition.outside f E
  have sub : A ⊆ vertices N := List.append_subset.mpr
    ⟨List.Subset.trans List.filter_sublist.subset (ran _ r),
     List.Subset.trans List.filter_sublist.subset (ran _ e)⟩
  have h := (pool_iff pool sub).mp fr
  obtain ⟨x,y,u,v,s,t,_,uv,st,_,_,_,_,hu,hv,hs,ht,b⟩ := a
  have us : u ≠ s := fun eq => PairCharge.outside_not_mem hu
    (eq.symm ▸ (List.mem_filter.mp hs).1)
  have ua : u ∈ A := List.mem_append_right _ hu
  have va : v ∈ A := List.mem_append_right _ hv
  have sa : s ∈ A := List.mem_append_left _ hs
  have ta : t ∈ A := List.mem_append_left _ ht
  rcases b with b|b
  · exact us (h u ua v va s sa t ta (by omega) (by omega) (by omega)).1
  · exact us ((cubeSidon_iff_differences A).mp h u ua v va s sa t ta uv st (by omega)).1

/-- The 11/3 inequality on a full cube pool, paying only for partners
of opposite types (sum versus difference) inside the sample. -/
theorem cube_row_mixed {V : List Nat} {q : Quad} (nd : V.Nodup) (pool : Pool N F)
    (g : Good N q) (sub : row q ⊆ V) :
    let E := row q
    let P := PairCharge.partners E V F (fun f => ¬aligned E f)
    let z := Z 1 1 V F
    let w := PairCharge.W E V F
    (E.map (RowSharp.price V F)).sum ≤ 84*z + 2*w ∧ w ≤ PairCharge.risk V F P ∧
    (PairCharge.risk V F P ≤ z ∧ 4*PairCharge.risk V F P ≤ P.length*z) ∧
    (4*4^P.length+3^P.length)*w ≤ 4*(4^P.length-3^P.length)*z :=
  PairCharge.cubes nd pool.1 g (pool.2 q g) sub (fun f => ¬aligned (row q) f)
    (fun _ hf fr a => aligned_closed pool (pool.2 q g) hf a fr)

private def kind (x y : Nat) (E : List Nat) (b : Bool) :=
  ∃ u ∈ E, ∃ v ∈ E, u < v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧
    (if b then x^3+y^3 = u^3+v^3 else x^3+v^3 = y^3+u^3)

private theorem classify {x y : Nat} {E : List Nat} (pool : Pool N F) (e : E ∈ F)
    (hx : x ∈ E) (hy : y ∈ E) (lt : x < y) : ∃ b, kind x y E b := by
  obtain ⟨q,g,rfl⟩ := pool.1 E e
  have n := g.nodup
  simp at n
  unfold Good at g
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> try omega
  · exact ⟨true,q.c,by simp [row],q.d,by simp [row],by simp; omega⟩
  · exact ⟨false,q.d,by simp [row],q.b,by simp [row],by simp; omega⟩
  · exact ⟨false,q.c,by simp [row],q.b,by simp [row],by simp; omega⟩
  · exact ⟨false,q.a,by simp [row],q.d,by simp [row],by simp; omega⟩
  · exact ⟨true,q.a,by simp [row],q.b,by simp [row],by simp; omega⟩
  · exact ⟨false,q.a,by simp [row],q.c,by simp [row],by simp; omega⟩

private theorem kind_aligned {x y : Nat} {E f : List Nat} {b : Bool}
    (pool : Pool N F) (e : E ∈ F) (m : f ∈ F) (diff : ¬ E ⊆ f)
    (hx : x ∈ E) (hy : y ∈ E) (fx : x ∈ f) (fy : y ∈ f) (lt : x < y)
    (u : kind x y E b) (v : kind x y f b) : aligned E f := by
  have common : ∀ z ∈ f, z ∈ E → z = x ∨ z = y := by
    obtain ⟨q,g,rfl⟩ := pool.1 E e
    obtain ⟨a,_,c,_,_,k⟩ := ((PairCharge.cube_clean pool.1 g e).2 f m).resolve_left diff
    intro z hz h
    have ux := k x fx hx
    have uy := k y fy hy
    have uz := k z hz h
    simp at ux uy uz
    grind
  obtain ⟨i,ki,j,kj,l,ix,iy,jx,jy,a⟩ := u
  obtain ⟨s,ks,t,kt,r,sx,sy,tx,ty,c⟩ := v
  refine ⟨x,y,i,j,s,t,lt,l,r,hx,hy,fx,fy,?_,?_,?_,?_,?_⟩
  · simp only [Partition.outside,List.mem_filter,decide_eq_true_eq]
    exact ⟨ki,fun h => (common i h ki).elim ix iy⟩
  · simp only [Partition.outside,List.mem_filter,decide_eq_true_eq]
    exact ⟨kj,fun h => (common j h kj).elim jx jy⟩
  · simp only [Partition.outside,List.mem_filter,decide_eq_true_eq]
    exact ⟨ks,fun h => (common s ks h).elim sx sy⟩
  · simp only [Partition.outside,List.mem_filter,decide_eq_true_eq]
    exact ⟨kt,fun h => (common t kt h).elim tx ty⟩
  cases b
  · exact Or.inr ⟨a,c⟩
  · exact Or.inl ⟨a,c⟩

open PairCharge in
private theorem sole_cube {E V : List Nat} (pool : Pool N F) (e : E ∈ F) (s : E ⊆ V)
    (H : Nat → Prop) :
    SoleCover H E (Partition.outside E V) F
      (partners E V F (fun f => ¬aligned E f ∧ focus H E f)) := by
  intro A hA c
  obtain ⟨⟨f,hf,a⟩,ok,who⟩ := c
  have safe (r) (hr : r ∈ F) (fire : fires E r A) : ¬aligned E r := by
    intro al
    apply aligned_closed pool e hr al
    refine free_down F ?_ (ok r hr fire).2
    intro z hz
    exact List.mem_append.mpr ((List.mem_append.mp hz).imp (fun m => fire.2 m) id)
  have vf : f ⊆ V := by
    intro z hz
    by_cases v : z ∈ E
    · exact s v
    have m : z ∈ Partition.outside E f := by simp [Partition.outside,hz,v]
    exact (List.mem_filter.mp (hA (a.2 m))).1
  have ff := (ok f hf a).1
  refine ⟨Partition.outside E f,List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,?_⟩,rfl⟩,a.2,?_⟩
  · simp only [decide_eq_true_eq]
    exact ⟨vf,a.1,ff,safe f hf a,who f hf a⟩
  have ordered : ∃ x ∈ E, ∃ y ∈ E, x < y ∧ x ∈ f ∧ y ∈ f := by
    obtain ⟨x,hx,y,hy,ne,xf,yf⟩ := ff
    by_cases lt : x < y
    · exact ⟨x,hx,y,hy,lt,xf,yf⟩
    exact ⟨y,hy,x,hx,by omega,yf,xf⟩
  obtain ⟨x,hx,y,hy,lt,xf,yf⟩ := ordered
  intro g hg b
  have agree (z) (hz : z ∈ E) : z ∈ f ↔ z ∈ g := by
    have := who f hf a z hz
    have := who g hg b z hz
    grind
  have xg := (agree x hx).mp xf
  have yg := (agree y hy).mp yf
  have sub : f ⊆ g := by
    apply Classical.byContradiction
    intro diff
    obtain ⟨l,u⟩ := classify pool e hx hy lt
    obtain ⟨m,v⟩ := classify pool hf xf yf lt
    obtain ⟨n,w⟩ := classify pool hg xg yg lt
    have lm : l ≠ m := fun eq => safe f hf a
      (kind_aligned pool e hf a.1 hx hy xf yf lt (eq ▸ u) v)
    have ln : l ≠ n := fun eq => safe g hg b
      (kind_aligned pool e hg b.1 hx hy xg yg lt (eq ▸ u) w)
    have mn : m = n := by cases l <;> cases m <;> cases n <;> grind
    apply aligned_closed pool hf hg (kind_aligned pool hf hg diff xf yf xg yg lt (mn ▸ v) w)
    refine free_down F ?_ (ok f hf a).2
    intro z hz
    apply List.mem_append_left
    rcases List.mem_append.mp hz with p|p
    · have zg := (List.mem_filter.mp p).1
      have ne : z ∉ E := fun ze => outside_not_mem p ((agree z ze).mpr zg)
      exact b.2 (by simp [Partition.outside,zg,ne])
    · have zf := (List.mem_filter.mp p).1
      have ne : z ∉ E := fun ze => outside_not_mem p ((agree z ze).mp zf)
      exact a.2 (by simp [Partition.outside,zf,ne])
  intro z hz
  have m := sub (List.mem_filter.mp hz).1
  have n := outside_not_mem hz
  simp [Partition.outside,m,n]

open PairCharge in
/-- In a full induced sample only mixed partners sharing precisely
the low pair enter the bound. If the number of high points is not
two the partner list is empty. -/
theorem cube_row_focused {V : List Nat} {q : Quad} (nd : V.Nodup) (pool : Pool N F)
    (g : Good N q) (sub : row q ⊆ V) :
    let E := row q
    let d := (partners E V F (fun f => ¬aligned E f ∧ focus (PairCharge.high V F) E f)).length
    (15+4*d)*((E.map (RowSharp.price V F)).sum-84*Z 1 1 V F) ≤ 8*d*Z 1 1 V F := by
  have h := cube_clean pool.1 g (pool.2 q g)
  have four : ∀ f ∈ F, f.Nodup ∧ f.length = 4 := by
    intro f hf
    obtain ⟨r,v,rfl⟩ := pool.1 f hf
    exact ⟨v.nodup,rfl⟩
  exact focused nd g.nodup rfl sub h (sole_cube pool (pool.2 q g) sub _) (sizes V h four _)

/-- **A high cube root has deficient partners.** If the first point of a
collision row has marginal above `7/15` then the total deficiency
`Σ (1/2 - m)` of the other three exceeds `1/10`. -/
theorem cube_high_partners {V : List Nat} {q : Quad} (nd : V.Nodup) (pool : Pool N F)
    (g : Good N q) (sub : row q ⊆ V)
    (hi : 7 * Z 1 1 V F < 15 * hit 1 1 V F [q.a]) :
    Z 1 1 V F < 5 * ((Z 1 1 V F - 2 * hit 1 1 V F [q.b])
      + (Z 1 1 V F - 2 * hit 1 1 V F [q.c])
      + (Z 1 1 V F - 2 * hit 1 1 V F [q.d])) :=
  Partition.high_partners nd g.nodup sub (pool.2 q g) hi

/-- The hypothesis of `cube_chain_hit` is exactly the condition that the
complement be Sidon: a list `H` meets every good row iff the points
of the prefix outside `H` carry no collision at all. -/
theorem meets_of_sidon_complement {H : List Nat}
    (sid : ∀ q : Quad, Good N q → ¬ (row q ⊆ (vertices N).filter (fun z => decide (z ∉ H))))
    (ran : ∀ q : Quad, Good N q → row q ⊆ vertices N) :
    ∀ q : Quad, Good N q → ∃ z ∈ row q, z ∈ H := by
  intro q hq
  refine Classical.byContradiction fun no => sid q hq fun z hz => ?_
  exact List.mem_filter.mpr ⟨ran q hq hz, decide_eq_true (fun mem => no ⟨z, hz, mem⟩)⟩

end
end GlobalDensity.Gibbs

/-! ## Round 95. Simultaneous sum and difference labels -/

namespace GlobalDensity
open Collisions PairLabels

/-- All rows witnessing density can be required to respect one binary
assignment of sum versus difference to each pair of actual bases. -/
def PairLabelForcing :=
  ∀ k L : Nat, 0 < k → ∃ H U : Nat, ∀ N, U ≤ N → ∃ S : List (Nat × Nat),
    ∀ A, InRange N A → N ≤ k*A.length →
    ∃ q, Good N q ∧ QuadInside A q ∧ L < height q ∧ height q ≤ H ∧
      matchesOn (same q) (pairs q) S

private theorem pair_valid {N : Nat} {q : Quad} (g : Good N q) :
    (pairs q).Nodup ∧ ∀ p ∈ pairs q, p.1 < p.2 := by
  have n := g.nodup
  simp at n
  obtain ⟨_,_,_,_,_,_⟩ := g
  simp [pairs]
  grind

private theorem pair_sub {q : Quad} {A : List Nat} (h : QuadInside A q) :
    ∀ p ∈ pairs q, [p.1,p.2] ⊆ A := by
  simp [pairs,List.cons_subset,QuadInside] at *
  grind

private theorem pair_budget (m : Nat) (P : List (Nat × Nat)) :
    Selection.budget m (P.map fun p => [p.1,p.2]) = m^2*P.length := by
  induction P with
  | nil => simp [Selection.budget,Selection.cost]
  | cons p P ih =>
    simp [Selection.budget,Selection.cost,Selection.weight,Nat.mul_succ,Nat.add_comm] at *
    exact ih

private theorem pair_count (Q : List Quad) : (Q.flatMap pairs).length = 6*Q.length := by
  induction Q with
  | nil => rfl
  | cons q Q ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,
      Nat.add_comm]; rfl

private theorem pair_avoid {N k : Nat} {A : List Nat} (hk : 0 < k) (ha : InRange N A)
    (hd : N ≤ k*A.length) (P : List (Nat × Nat)) (h : ∀ p ∈ P, p.1 < p.2)
    (small : P.length ≤ 768*N) :
    ∃ B, InRange N B ∧ B ⊆ A ∧ N ≤ (1536*k)^2*B.length ∧
      ∀ p ∈ P, ¬[p.1,p.2] ⊆ B := by
  let m := 1536*k
  have hm : 0 < m := by unfold m; omega
  have valid : Selection.Valid (P.map fun p => [p.1,p.2]) := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    simp [Nat.ne_of_lt (h p hp)]
  obtain ⟨B,nd,s,avo,le⟩ := Selection.select m hm A ha.1 _ valid
  refine ⟨B,⟨nd,fun x hx => ha.2 x (s hx)⟩,s,?_,
    fun p hp => avo _ (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩
  rw [pair_budget] at le
  have eq : m^4 = m^2*m^2 := Nat.pow_add m 2 2
  rw [eq, Nat.pow_succ m 2,Nat.mul_assoc (m^2) m,Nat.mul_assoc (m^2) (m^2),← Nat.mul_add] at le
  have l := Nat.le_of_mul_le_mul_left le (Nat.pow_pos hm)
  have low : 1536*N ≤ m*A.length := by
    unfold m
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hd
  change N ≤ m^2*B.length
  omega

/-- Each target admits its own list of 128 N rows, pair-disjoint within
that list. The height bound works simultaneously for every target. -/
theorem pair_pack_of_vanishes (v : Vanishes) (k L : Nat) (hk : 0 < k) :
    ∃ H U : Nat, ∀ N, U ≤ N → ∀ A, InRange N A → N ≤ k*A.length →
    ∃ Q : List Quad, Q.length = 128*N ∧ (Q.flatMap pairs).Nodup ∧
      ∀ q ∈ Q, Good N q ∧ QuadInside A q ∧ L < height q ∧ height q ≤ H := by
  obtain ⟨H,U,b⟩ := vanishes_iff_band.mp v ((1536*k)^2) L 0 (Nat.pow_pos (by omega))
  refine ⟨H,U,?_⟩
  intro N hn A ha hd
  suffices ∀ t, t ≤ 128*N → ∃ Q : List Quad, Q.length = t ∧ (Q.flatMap pairs).Nodup ∧
      ∀ q ∈ Q, Good N q ∧ QuadInside A q ∧ L < height q ∧ height q ≤ H from
    this _ (Nat.le_refl _)
  intro t
  induction t with
  | zero => intro _; exact ⟨[],by simp⟩
  | succ t ih =>
    intro lt
    obtain ⟨Q,len,nd,g⟩ := ih (by omega)
    have h (p) (hp : p ∈ Q.flatMap pairs) : p.1 < p.2 := by
      obtain ⟨q,hq,pq⟩ := List.mem_flatMap.mp hp
      exact (pair_valid (g q hq).1).2 p pq
    obtain ⟨B,hb,s,d,avo⟩ := pair_avoid hk ha hd _ h (by rw [pair_count,len]; omega)
    obtain ⟨q,gq,i,l,u⟩ : ∃ q, Good N q ∧ QuadInside B q ∧ L < height q ∧ height q ≤ H :=
      Classical.byContradiction fun no => b N hn B hb d (Count.empty fun q hq => no ⟨q,hq⟩)
    refine ⟨q::Q,by simp [len],?_,?_⟩
    · rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨(pair_valid gq).1,nd,?_⟩
      rintro p hp _ hp' rfl
      exact avo p hp' (pair_sub i p hp)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|u'
      · exact ⟨gq,⟨s i.1,s i.2.1,s i.2.2.1,s i.2.2.2⟩,l,u⟩
      exact g r u'

private theorem pair_universe (P : List (Nat × Nat)) :
    ∃ U, U.Nodup ∧ P ⊆ U := by
  induction P with
  | nil => exact ⟨[],by simp⟩
  | cons p P ih =>
    obtain ⟨U,nd,s⟩ := ih
    by_cases h : p ∈ U
    · exact ⟨U,nd,List.cons_subset.mpr ⟨h,s⟩⟩
    exact ⟨p::U,List.nodup_cons.mpr ⟨h,nd⟩,List.cons_subset_cons _ s⟩

private theorem target_room {n N : Nat} (hn : n ≤ 2^N) (hp : 0 < N) :
    n*63^(128*N) < 64^(128*N) := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn)
  rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

/-- A single assignment works for every dense set at once. There is no
requirement that the lists constructed for different sets be disjoint. -/
theorem vanishes_iff_pair_labels : Vanishes ↔ PairLabelForcing := by
  classical
  refine ⟨fun v k L hk => ?_,fun f => vanishes_iff_finite.mpr ?_⟩
  · obtain ⟨H,U,b⟩ := pair_pack_of_vanishes v k L hk
    refine ⟨H,U+1,?_⟩
    intro N hn
    let V := List.range' 1 N
    let T := (Partition.sets V).filter fun A => decide (N ≤ k*A.length)
    have many (A) (h : A ∈ T) := by
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
      obtain ⟨nd,s⟩ := Partition.sets_valid (List.nodup_range' 1) h₁
      have ha : InRange N A := by
        refine ⟨nd,?_⟩
        intro x hx
        obtain ⟨i,hi,e⟩ := List.mem_range'.mp (s hx)
        omega
      exact b N (by omega) A ha (of_decide_eq_true h₂)
    let Q := fun A => if h : A ∈ T then Classical.choose (many A h) else []
    have spec (A) (h : A ∈ T) : (Q A).length = 128*N ∧ ((Q A).flatMap pairs).Nodup ∧
        ∀ q ∈ Q A, Good N q ∧ QuadInside A q ∧ L < height q ∧ height q ≤ H := by
      unfold Q
      rw [dite_eq_left h]
      exact Classical.choose_spec (many A h)
    obtain ⟨W,nd,s⟩ := pair_universe ((T.flatMap Q).flatMap pairs)
    have sub (A) (h : A ∈ T) (q) (hq : q ∈ Q A) : pairs q ⊆ W :=
      fun _ hp => s (List.mem_flatMap.mpr ⟨q,List.mem_flatMap.mpr ⟨A,h,hq⟩,hp⟩)
    have size (Y : List Nat) : (Partition.sets Y).length = 2^Y.length := by
      induction Y with
      | nil => rfl
      | cons x Y ih => simp [Partition.sets,ih,Nat.pow_succ]; omega
    have ub : T.length ≤ 2^N :=
      Nat.le_trans (List.length_filter_le _ _) (by simp [size,V])
    obtain ⟨S,hs⟩ := PairLabels.cubes nd T Q (128*N) (fun A h => (spec A h).2.1) sub
      (fun A h => (spec A h).1) (target_room ub (by omega))
    refine ⟨S,?_⟩
    intro A ha hd
    have av : A ⊆ V := by
      intro x hx
      have := ha.2 x hx
      exact List.mem_range'.mpr ⟨x-1,by omega,by omega⟩
    obtain ⟨B,hB,ba,ab⟩ := Partition.sets_cover V A av
    have hb : B ∈ T := List.mem_filter.mpr ⟨hB,decide_eq_true (Nat.le_trans hd
      (Nat.mul_le_mul_left k (ha.1.length_le_of_subset ab)))⟩
    obtain ⟨q,hq,m⟩ := hs B hb
    obtain ⟨g,i,l,u⟩ := (spec B hb).2.2 q hq
    exact ⟨q,g,⟨ba i.1,ba i.2.1,ba i.2.2.1,ba i.2.2.2⟩,l,u,m⟩
  · intro k hk
    obtain ⟨H,U,t⟩ := f k 0 hk
    refine ⟨H,U,?_⟩
    intro N hn A ha hd
    obtain ⟨_,s⟩ := t N hn
    obtain ⟨q,g,i,_,u,_⟩ := s A ha hd
    exact ⟨q,g,i,u⟩

end GlobalDensity

end Erdos1206
