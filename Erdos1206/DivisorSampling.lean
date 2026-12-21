/-!
Global sampling by divisors. A list D encodes integer weights, with one ticket
per copy of a divisor. The observation after k draws is their lcm. A Boolean
test on n may be completely arbitrary provided it can be recovered from any
divisor carrying a short list of certificates for n.

The application takes D to be prime powers, weighted by log of the prime.
A certificate consists of the maximal powers of the large prime factors of n.
-/

namespace Erdos1206.DivisorSampling

def hits (D : List Nat) (x : Nat) := (D.filter fun d => decide (d ∣ x)).length

def draws (D : List Nat) : Nat → List Nat
  | 0 => [1]
  | k+1 => D.flatMap fun d => (draws D k).map (Nat.lcm d)

theorem draws_pos {D : List Nat} (hd : ∀ d ∈ D, 0 < d) (k : Nat) :
    ∀ d ∈ draws D k, 0 < d := by
  induction k with
  | zero => simp [draws]
  | succ k ih =>
    intro d h
    obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact Nat.lcm_pos (hd q hq) (ih t ht)

private theorem test_prod (T : Nat → Bool)
    (ht : ∀ d e, T (Nat.lcm d e) = (T d && T e)) (U V : List Nat) :
    ((U.flatMap fun d => V.map (Nat.lcm d)).filter T).length =
      (U.filter T).length * (V.filter T).length := by
  induction U with
  | nil => simp
  | cons d U ih =>
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.filter_map,
      List.length_map,ih]
    by_cases h : T d
    · simp [Function.comp_def,ht,h,Nat.succ_mul,Nat.add_comm]
    · simp [Function.comp_def,ht,h]

theorem hits_draws (D : List Nat) (x k : Nat) :
    hits (draws D k) x = hits D x ^ k := by
  have ht (d e : Nat) : decide (Nat.lcm d e ∣ x) = (decide (d ∣ x) && decide (e ∣ x)) := by
    rw [Bool.eq_iff_iff,Bool.and_eq_true]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,
      Nat.dvd_trans (Nat.dvd_lcm_right _ _) h⟩,fun h => Nat.lcm_dvd h.1 h.2⟩
  induction k with
  | zero => simp [draws,hits]
  | succ k ih =>
    unfold hits at *
    rw [draws,test_prod _ ht,ih,Nat.pow_succ']

def misses (D : List Nat) (x q : Nat) :=
  (D.filter fun d => decide (d ∣ x ∧ ¬ q ∣ d)).length

private theorem miss_prod (x q : Nat) (U V : List Nat) :
    misses (U.flatMap fun d => V.map (Nat.lcm d)) x q ≤ misses U x q * misses V x q := by
  induction U with
  | nil => simp [misses]
  | cons d U ih =>
    let T (t : Nat) := decide (t ∣ x ∧ ¬ q ∣ t)
    have h (e : Nat) (he : T (Nat.lcm d e)) : T d ∧ T e := by
      simp only [T,decide_eq_true_eq] at *
      exact ⟨⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) he.1,
        fun a => he.2 (Nat.dvd_trans a (Nat.dvd_lcm_left _ _))⟩,
        Nat.dvd_trans (Nat.dvd_lcm_right _ _) he.1,
        fun a => he.2 (Nat.dvd_trans a (Nat.dvd_lcm_right _ _))⟩
    have row : (V.filter (T ∘ Nat.lcm d)).length ≤
        (if T d then (V.filter T).length else 0) := by
      clear ih
      induction V with
      | nil => simp
      | cons e V hv =>
        by_cases he : T (Nat.lcm d e)
        · obtain ⟨hd,ht⟩ := h e he
          simp [Function.comp_def,he,ht,hd] at hv ⊢
          exact hv
        · simp only [List.filter_cons, Function.comp_apply, ite_eq_right he]
          by_cases hd : T d <;> by_cases ht : T e <;> simp [hd,ht] at hv ⊢ <;> omega
    change (((d::U).flatMap fun t => V.map (Nat.lcm t)).filter T).length ≤
      ((d::U).filter T).length * (V.filter T).length
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.filter_map,List.length_map]
    unfold misses at ih
    refine Nat.le_trans (Nat.add_le_add row ih) ?_
    change _ + (U.filter T).length * (V.filter T).length ≤ _
    by_cases hd : T d <;> simp [hd,Nat.add_mul,Nat.add_comm]

/-- Missing q in the lcm implies missing q in every draw. -/
theorem misses_draws (D : List Nat) (x q k : Nat) :
    misses (draws D k) x q ≤ misses D x q ^ k := by
  induction k with
  | zero => exact Nat.le_trans (List.length_filter_le _ _) (by simp [draws])
  | succ k ih =>
    rw [draws,Nat.pow_succ']
    exact Nat.le_trans (miss_prod _ _ _ _) (Nat.mul_le_mul_left _ ih)

/-- To read T x it suffices to observe all certificates in C. -/
def Readable (T : Nat → Bool) (x : Nat) (C : List Nat) :=
  ∀ d, d ∣ x → (∀ q ∈ C, q ∣ d) → T d = T x

def errors (W : List Nat) (T : Nat → Bool) (x : Nat) :=
  (W.filter fun d => decide (d ∣ x ∧ T d ≠ T x)).length

private theorem cover (W : List Nat) (T : Nat → Bool) (x : Nat) (C : List Nat)
    (h : Readable T x C) :
    errors W T x ≤ (C.map (misses W x)).sum := by
  induction W with
  | nil => simp [errors]
  | cons d W ih =>
    have step (L : List Nat) :
        (L.map (misses (d::W) x)).sum =
        (L.map (misses W x)).sum + (L.filter fun q => decide (d ∣ x ∧ ¬ q ∣ d)).length := by
      induction L with
      | nil => simp
      | cons q L il =>
        simp only [List.map_cons,List.sum_cons,il]
        by_cases b : d ∣ x ∧ ¬ q ∣ d <;> simp [misses,b] <;> omega
    rw [step]
    by_cases b : d ∣ x ∧ T d ≠ T x
    · have hp : 0 < (C.filter fun q => decide (d ∣ x ∧ ¬ q ∣ d)).length := by
        apply Nat.pos_of_ne_zero
        intro hz
        have hn := List.length_eq_zero_iff.mp hz
        apply b.2 (h d b.1 ?_)
        intro q hq
        exact Classical.byContradiction fun he => by
          have hm : q ∈ C.filter (fun t => decide (d ∣ x ∧ ¬ t ∣ d)) :=
            List.mem_filter.mpr ⟨hq,decide_eq_true ⟨b.1,he⟩⟩
          rw [hn] at hm
          contradiction
      unfold errors at *
      simp only [List.filter_cons,decide_eq_true b,ite_true,List.length_cons]
      omega
    · unfold errors at *
      rw [List.filter_cons_of_neg (by simp [b])]
      omega

theorem error_bound (D : List Nat) (T : Nat → Bool) (x k r K : Nat)
    (h : ∃ C : List Nat, C.length ≤ r ∧ Readable T x C ∧ ∀ q ∈ C, misses D x q ≤ K) :
    errors (draws D k) T x ≤ r*K^k := by
  obtain ⟨C,hc,hr,hm⟩ := h
  refine Nat.le_trans (cover _ _ _ C hr) (Nat.le_trans ?_ (Nat.mul_le_mul_right _ hc))
  clear hc hr
  induction C with
  | nil => simp
  | cons q C ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.le_trans (misses_draws _ _ _ _) (Nat.pow_le_pow_left (hm q (.head _)) _))
      (ih fun t ht => hm t (List.mem_cons_of_mem _ ht))

def multiples (V : List Nat) (d : Nat) := V.filter fun x => decide (d ∣ x)

def mass (V W : List Nat) := (V.map (hits W)).sum

private theorem next (V W : List Nat) (d : Nat) :
    mass V (d::W) = (multiples V d).length + mass V W := by
  induction V with
  | nil => simp [mass,multiples]
  | cons n V ih =>
    unfold mass multiples hits at *
    by_cases h : d ∣ n <;> simp [h] at ih ⊢ <;> omega

/-- Cost of samples whose lcm leaves a quotient below M. -/
def short (N M : Nat) (W : List Nat) :=
  (W.map fun d => if N/d < M then N/d else 0).sum

theorem aggregate {a b N M : Nat} {A V : List Nat}
    (W : List Nat) (T : Nat → Bool)
    (bound : ∀ d ∈ W, b * (multiples A d).length ≤ a * (multiples V d).length +
      b * (if N/d < M then N/d else 0)) :
    b * mass A (W.filter T) ≤ a * mass V (W.filter T) + b * short N M W := by
  induction W with
  | nil =>
    have z (L : List Nat) : mass L [] = 0 := by
      induction L <;> simp [mass,hits] at * <;> assumption
    simp [z,short]
  | cons d W ih =>
    have h := ih (fun q hq => bound q (List.mem_cons_of_mem _ hq))
    have step : short N M (d::W) = (if N/d < M then N/d else 0) + short N M W := by
      simp only [short,List.map_cons,List.sum_cons]
    rw [step,Nat.mul_add]
    by_cases hd : T d
    · rw [List.filter_cons_of_pos hd,next,next,Nat.mul_add,Nat.mul_add]
      have := bound d (.head _)
      omega
    · rw [List.filter_cons_of_neg hd]
      omega

private theorem comparisons (T : Nat → Bool) (W : List Nat) (x : Nat) :
    (if T x then hits W x else 0) ≤ hits (W.filter T) x + errors W T x ∧
    hits (W.filter T) x ≤ (if T x then hits W x else 0) + errors W T x := by
  induction W with
  | nil => simp [hits,errors]
  | cons d W ih =>
    unfold hits errors at *
    cases hx : T x <;> cases hd : T d <;> by_cases he : d ∣ x <;>
      simp [hx,hd,he] at ih ⊢ <;> omega

def loss (D V : List Nat) (H k : Nat) :=
  (V.map fun x => H^k - hits D x ^ k).sum

/-- Certificates may depend on the input x. Only K and r must be uniform. -/
def Test (D V : List Nat) (T : Nat → Bool) (r K : Nat) :=
  ∀ x ∈ V, ∃ C : List Nat, C.length ≤ r ∧ Readable T x C ∧ ∀ q ∈ C, misses D x q ≤ K

theorem approximate {D V : List Nat} {T : Nat → Bool} {r K H : Nat}
    (ht : Test D V T r K) (hh : ∀ x ∈ V, hits D x ≤ H) (k : Nat) :
    H^k * (V.filter T).length ≤ mass V ((draws D k).filter T) +
      loss D V H k + V.length*(r*K^k) ∧
    mass V ((draws D k).filter T) ≤ H^k * (V.filter T).length + V.length*(r*K^k) := by
  induction V with
  | nil => simp [mass,loss]
  | cons x V ih =>
    have ih' := ih (fun y hy => ht y (List.mem_cons_of_mem _ hy))
      (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    have he := error_bound D T x k r K (ht x (.head _))
    have hx := Nat.pow_le_pow_left (hh x (.head _)) k
    have hc := comparisons T (draws D k) x
    rw [hits_draws] at hc
    unfold mass loss at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    by_cases h : T x
    · rw [List.filter_cons_of_pos h,List.length_cons,Nat.mul_succ]
      simp only [h,ite_true] at hc
      omega
    · rw [List.filter_cons_of_neg h]
      simp only [ite_eq_right h] at hc
      omega

/-- A bound on every divisor slice transfers simultaneously to all readable
tests. The costs are missing weight, missed certificates and short quotients. -/
theorem transfer {a b N M H r K : Nat} {A V D : List Nat} {T : Nat → Bool}
    (k : Nat) (sub : A ⊆ V) (ht : Test D V T r K) (hh : ∀ x ∈ V, hits D x ≤ H)
    (bound : ∀ d ∈ draws D k, b * (multiples A d).length ≤ a * (multiples V d).length +
      b * (if N/d < M then N/d else 0)) :
    b * (H^k * (A.filter T).length) ≤ a * (H^k * (V.filter T).length) +
      a * (V.length*(r*K^k)) + b * short N M (draws D k) +
      b * (loss D A H k + A.length*(r*K^k)) := by
  have ha := Nat.mul_le_mul_left b (approximate (V := A) (D := D) (T := T) (H := H)
    (r := r) (K := K) (fun x hx => ht x (sub hx)) (fun x hx => hh x (sub hx)) k).1
  have hv := Nat.mul_le_mul_left a (approximate ht hh k).2
  have := aggregate _ T bound
  simp only [Nat.mul_add] at ha hv ⊢
  omega

/-! Counting short quotients without listing the samples. For prime-power
tickets the one-step estimate splits into tickets already dividing d, and
powers p^j with j above the exponent in d. In the latter sum subtract that
exponent, leaving a prime-power counting function at N/d. -/

def below (W : List Nat) (N : Nat) := (W.filter fun d => decide (d ≤ N)).length

theorem multiples_lower (N d : Nat) (hd : 0 < d) :
    N/d ≤ (multiples (List.range' 1 N) d).length := by
  let L := List.range' 1 (N/d)
  have hl : (L.map (d * ·)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at he
    have hu : L.Nodup := List.nodup_range'
    exact List.pairwise_iff_getElem.mp hu i j hi hj hij (Nat.eq_of_mul_eq_mul_left hd he)
  have sub : (L.map (d * ·)) ⊆ multiples (List.range' 1 N) d := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have h := List.mem_range'_1.mp hj
    have pos := Nat.mul_pos hd h.1
    have le := (Nat.le_div_iff_mul_le hd).mp (show j ≤ N/d by omega)
    rw [Nat.mul_comm] at le
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),decide_eq_true (Nat.dvd_mul_right _ _)⟩
  simpa [L] using hl.length_le_of_subset sub

private theorem floor_bound {W : List Nat} (N : Nat) (hw : ∀ d ∈ W, 0 < d) :
    (W.map (N / ·)).sum ≤ mass (List.range' 1 N) W := by
  induction W with
  | nil => simp
  | cons d W ih =>
    rw [next,List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ (ih fun q hq => hw q (List.mem_cons_of_mem _ hq))
    exact multiples_lower N d (hw d (.head _))

private theorem transpose (D W : List Nat) (N : Nat) :
    below (D.flatMap fun q => W.map (Nat.lcm q)) N =
    (W.map fun d => below (D.map (Nat.lcm d)) N).sum := by
  have one (q : Nat) (U V : List Nat) :
      (V.map fun d => below ((q::U).map (Nat.lcm d)) N).sum =
        below (V.map (Nat.lcm q)) N + (V.map fun d => below (U.map (Nat.lcm d)) N).sum := by
    induction V with
    | nil => simp [below]
    | cons d V ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      unfold below
      rw [Nat.lcm_comm d q]
      by_cases h : q.lcm d ≤ N <;> simp [h] <;> omega
  induction D with
  | nil =>
    clear one
    induction W <;> simp [below] at * <;> assumption
  | cons q D ih =>
    rw [one,← ih,List.flatMap_cons]
    simp only [below,List.filter_append,List.length_append]

private theorem at_step {D : List Nat} {C H N : Nat}
    (step : ∀ d, 0 < d → below (D.map (Nat.lcm d)) N ≤
      (if d ≤ N then H else 0) + C*(N/d)) (W : List Nat) (hw : ∀ d ∈ W, 0 < d) :
    below (D.flatMap fun q => W.map (Nat.lcm q)) N ≤
      H * below W N + C * (W.map (N / ·)).sum := by
  rw [transpose]
  induction W with
  | nil => simp [below]
  | cons d W ih =>
    have u := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    have v := step d (hw d (.head _))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    by_cases h : d ≤ N
    · have h1 : below (d::W) N = below W N + 1 := by simp [below,h]
      rw [h1,Nat.mul_succ]
      rw [ite_eq_left h] at v
      omega
    · have h1 : below (d::W) N = below W N := by simp [below,h]
      rw [h1]
      rw [ite_eq_right h] at v
      omega

/-- Linear dependence on the number of draws, with no exponential constant. -/
theorem below_draws {D : List Nat} {C H N : Nat}
    (hd : ∀ d ∈ D, 0 < d) (hh : ∀ x ∈ List.range' 1 N, hits D x ≤ H)
    (base : below D N ≤ C*N)
    (step : ∀ d, 0 < d → below (D.map (Nat.lcm d)) N ≤
      (if d ≤ N then H else 0) + C*(N/d)) (k : Nat) :
    below (draws D (k+1)) N ≤ (k+1)*C*N*H^k := by
  have aux (V : List Nat) (hv : V ⊆ List.range' 1 N) (j : Nat) :
      mass V (draws D j) ≤ V.length * H^j := by
    induction V with
    | nil => simp [mass]
    | cons x V ih =>
      have t := ih fun _ h => hv (List.mem_cons_of_mem _ h)
      unfold mass at *
      rw [List.map_cons,List.sum_cons,hits_draws,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add t (Nat.pow_le_pow_left (hh _ (hv (.head _))) _)
  induction k with
  | zero =>
    have e (U : List Nat) : draws U 1 = U := by
      simp [draws]
    simpa [e] using base
  | succ k ih =>
    have h := aux _ (fun _ hx => hx) (k+1)
    rw [List.length_range'] at h
    have le := Nat.le_trans (floor_bound N (draws_pos hd (k+1))) h
    rw [draws]
    refine Nat.le_trans (at_step step _ (draws_pos hd (k+1))) (Nat.le_trans
      (Nat.add_le_add (Nat.mul_le_mul_left H ih) (Nat.mul_le_mul_left C le)) ?_)
    rw [Nat.pow_succ H k]
    grind

theorem short_bound (N M : Nat) (W : List Nat) : short N M W ≤ M * below W N := by
  induction W with
  | nil => simp [short,below]
  | cons d W ih =>
    have e : short N M (d::W) = (if N/d < M then N/d else 0) + short N M W := by
      simp only [short,List.map_cons,List.sum_cons]
    rw [e]
    by_cases h : d ≤ N
    · have h1 : below (d::W) N = below W N + 1 := by simp [below,h]
      rw [h1,Nat.mul_succ]
      split <;> omega
    · have h1 : below (d::W) N = below W N := by simp [below,h]
      rw [h1,Nat.div_eq_of_lt (by omega : N < d)]
      simpa using ih

end Erdos1206.DivisorSampling
