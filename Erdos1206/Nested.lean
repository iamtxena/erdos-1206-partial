import Erdos1206.Cofactors

/-!
Prime-by-prime cofactor count with absolute error independent of the height.
A nested packing is given by rows with a height, and only needs its full
support checked for duplicates. All integer rounding of the gain is downward.
-/
namespace Erdos1206.Cofactors
open Families

private theorem mem_iff {Q N r : Nat} :
    r ∈ cofactors Q N ↔ 1 ≤ r ∧ r ≤ N ∧ Nat.Coprime r Q := by
  refine ⟨mem_cofactors, fun ⟨_,_,hc⟩ => ?_⟩
  exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),decide_eq_true hc⟩

private theorem times_nodup (p : Nat) (hp : 0 < p) (L : List Nat) (hd : L.Nodup) :
    (L.map (p * ·)).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    refine List.nodup_cons.mpr ⟨?_,ih ht⟩
    intro hy
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hy
    exact hn (Nat.eq_of_mul_eq_mul_left hp he ▸ hy)

def PrimeTest (p : Nat) : Prop :=
  1 < p ∧ ∀ d ∈ List.range (p+1), d ∣ p → d = 1 ∨ d = p

theorem count_prime_step {Q p : Nat} (hp : PrimeTest p) (hc : Nat.Coprime p Q) (X : Nat) :
    count (p*Q) X + count Q (X/p) = count Q X := by
  have pos : 0 < p := Nat.lt_trans (by decide) hp.1
  have eq (r : Nat) : Nat.Coprime r p ↔ ¬ p ∣ r := by
    constructor
    · intro h d
      have := (Nat.gcd_eq_right_iff_dvd.mpr d).symm.trans h
      have := hp.1
      omega
    · intro h
      have d := Nat.gcd_dvd_right r p
      rcases hp.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos d))) d with a|a
      · exact a
      · exact False.elim (h (a ▸ Nat.gcd_dvd_left r p))
  let T := (cofactors Q (X/p)).map (p * ·)
  have ht (r : Nat) : r ∈ T ↔ r ∈ cofactors Q X ∧ p ∣ r := by
    constructor
    · intro hr
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      obtain ⟨hs,hm,hu⟩ := mem_cofactors hs
      have := (Nat.le_div_iff_mul_le pos).mp hm
      rw [Nat.mul_comm] at this
      exact ⟨mem_iff.mpr ⟨Nat.mul_pos pos hs,this,hc.mul_left hu⟩,Nat.dvd_mul_right _ _⟩
    · rintro ⟨hr,s,rfl⟩
      obtain ⟨hs,hm,hu⟩ := mem_cofactors hr
      rw [Nat.mul_comm] at hm
      exact List.mem_map.mpr ⟨s,mem_iff.mpr ⟨Nat.pos_of_mul_pos_left hs,
        (Nat.le_div_iff_mul_le pos).mpr hm,(Nat.coprime_mul_iff_left.mp hu).2⟩,rfl⟩
  have hs (r : Nat) : r ∈ cofactors (p*Q) X ↔ r ∈ cofactors Q X ∧ ¬ p ∣ r := by
    simp only [mem_iff,Nat.coprime_mul_iff_right,eq]
    grind
  have hd : (cofactors (p*Q) X ++ T).Nodup := by
    refine List.nodup_append.mpr ⟨cofactors_nodup _ _,times_nodup p pos _ (cofactors_nodup _ _),?_⟩
    rintro a ha _ hb rfl
    exact ((hs a).mp ha).2 ((ht a).mp hb).2
  have h := List.perm_ext_iff_of_nodup hd (cofactors_nodup Q X) |>.mpr (by
    intro r
    rw [List.mem_append,hs,ht]
    grind)
  have := h.length_eq
  rw [List.length_append,show T = _ from rfl, List.length_map] at this
  exact this

/-- Two-sided estimate on the actual count at every height j. -/
def Estimate (Q c E : Nat) : Prop :=
  0 < Q ∧ ∀ N j, 0 < j →
    c*N ≤ Q*j*(count Q (N/j)+E) ∧ Q*j*count Q (N/j) ≤ c*N+Q*j*E

theorem estimate_one : Estimate 1 1 1 := by
  refine ⟨by decide,fun N j hj => ?_⟩
  have e : count 1 (N/j) = N/j := by
    unfold count
    rw [List.filter_eq_self.mpr (by simp [Nat.Coprime]),List.length_range']
  rw [e]
  have := Nat.div_add_mod N j
  have := Nat.mod_lt N hj
  simp only [Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem Estimate.step {Q c E p : Nat} (h : Estimate Q c E)
    (hp : PrimeTest p) (hc : Nat.Coprime p Q) :
    Estimate (p*Q) ((p-1)*c) (2*E) := by
  have pos : 0 < p := Nat.lt_trans (by decide) hp.1
  refine ⟨Nat.mul_pos pos h.1,fun N j hj => ?_⟩
  obtain ⟨a,b⟩ := h.2 N j hj
  obtain ⟨d,e⟩ := h.2 N (j*p) (Nat.mul_pos hj pos)
  rw [← Nat.div_div_eq_div_mul] at d e
  rw [← count_prime_step hp hc] at a b
  have pl := Nat.mul_le_mul_left p a
  have pu := Nat.mul_le_mul_left p b
  have pe : p-1+1 = p := by omega
  have pe' : (p-1)*c*N + c*N = p*c*N := by
    calc
      _ = (p-1+1)*c*N := by grind
      _ = _ := by rw [pe]
  constructor <;> grind

def goodPrimes : List Nat → Prop
  | [] => True
  | p :: ps => PrimeTest p ∧ Nat.Coprime p ps.prod ∧ goodPrimes ps

def phi (ps : List Nat) := (ps.map (· - 1)).prod

theorem estimate_primes (ps : List Nat) (hp : goodPrimes ps) :
    Estimate ps.prod (phi ps) (2^ps.length) := by
  induction ps with
  | nil => exact estimate_one
  | cons p ps ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact (ih hp.2.2).step hp.1 hp.2.1

/-- We can check the primes and the disjointness by kernel evaluation. -/
instance (p : Nat) : Decidable (PrimeTest p) := by unfold PrimeTest; infer_instance

def checkPrimes : List Nat → Bool
  | [] => true
  | p :: ps => decide (PrimeTest p) && decide (Nat.Coprime p ps.prod) && checkPrimes ps

theorem good_of_check {ps : List Nat} (h : checkPrimes ps = true) : goodPrimes ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    simp only [checkPrimes,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,ih h.2⟩

/-- Partition by low bits to keep kernel checks of long lists inexpensive.
Correctness uses only that both parts use the same test. -/
def distinct : Nat → List Nat → Bool
  | 0, L => decide L.Nodup
  | k+1, L =>
    let p := fun x : Nat => decide (x % (2 * 2^k) < 2^k)
    distinct k (L.filter p) && distinct k (L.filter fun x => !(p x))

theorem nodup_of_distinct {k : Nat} {L : List Nat} (h : distinct k L = true) : L.Nodup := by
  induction k generalizing L with
  | zero => exact of_decide_eq_true h
  | succ k ih =>
    let p := fun x : Nat => decide (x % (2 * 2^k) < 2^k)
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    apply (List.filter_append_perm p L).nodup
    refine List.nodup_append.mpr ⟨ih hl,ih hr,?_⟩
    rintro a ha _ hb rfl
    have := (List.mem_filter.mp ha).2
    have := (List.mem_filter.mp hb).2
    grind

abbrev Rows := List (Nat × Family)

def steps (L : Rows) := L.map fun u => (u.1,u.2.length-1)
def active (L : Rows) (N r : Nat) :=
  (L.filter fun u => decide (u.1*r ≤ N)).map Prod.snd

def Certified (P : Nat) (L : Rows) : Prop :=
  ∀ u ∈ L, 0 < u.1 ∧ Valid u.2 ∧ ∀ x ∈ bases u.2, 0 < x ∧ x ∣ P ∧ x ≤ u.1

theorem positive_steps {P : Nat} {L : Rows} (h : Certified P L) :
    ∀ z ∈ steps L, 0 < z.1 := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact (h u hu).1

theorem active_valid {P : Nat} {L : Rows} (h : Certified P L) (N r : Nat) :
    ∀ l ∈ active L N r, Valid l := by
  intro l hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact (h u (List.mem_filter.mp hu).1).2.1

theorem active_cert {P : Nat} {L : Rows} (h : Certified P L)
    (hd : (support (L.map Prod.snd)).Nodup) (N r : Nat) :
    (support (active L N r)).Nodup ∧
      ∀ x ∈ support (active L N r), 0 < x ∧ x ∣ P ∧ x*r ≤ N := by
  constructor
  · have sub : (support (active L N r)).Sublist (support (L.map Prod.snd)) := by
      clear h hd
      induction L with
      | nil => exact List.Sublist.refl _
      | cons u L ih =>
        simp only [active,List.filter_cons,List.map_cons,support,List.flatMap_cons] at ih ⊢
        split
        · exact (List.Sublist.refl _).append ih
        · exact ih.trans (List.sublist_append_right _ _)
    exact hd.sublist sub
  · intro x hx
    obtain ⟨l,hl,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    obtain ⟨hu,he⟩ := List.mem_filter.mp hu
    obtain ⟨hp,hq,hl⟩ := (h u hu).2.2 x hx
    exact ⟨hp,hq,Nat.le_trans (Nat.mul_le_mul_right r hl) (of_decide_eq_true he)⟩

theorem active_cost (L : Rows) (N r : Nat) :
    cost (active L N r) = score N (steps L) r := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    by_cases e : u.1*r ≤ N <;>
      simp [cost,active,steps,score,e] at ih ⊢ <;> exact ih

/-- B is the fixed-point denominator. We round down once at every height. -/
def gain (B Q c : Nat) (S : List (Nat × Nat)) :=
  (S.map fun z => z.2 * (B*c / (Q*z.1))).sum

theorem Estimate.lower {Q c E : Nat} (h : Estimate Q c E)
    (B N j : Nat) (hj : 0 < j) : B*c / (Q*j) * N ≤ B*(count Q (N/j)+E) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos h.1 hj)
  have := Nat.mul_le_mul_right N (Nat.mul_div_le (B*c) (Q*j))
  have := Nat.mul_le_mul_left B (h.2 N j hj).1
  grind

theorem Estimate.total {Q c E : Nat} (h : Estimate Q c E)
    (B N : Nat) (S : List (Nat × Nat)) (hp : ∀ z ∈ S, 0 < z.1) :
    gain B Q c S * N ≤ B * ((S.map fun z => z.2 * count Q (N/z.1)).sum +
      E * (S.map Prod.snd).sum) := by
  induction S with
  | nil => simp [gain]
  | cons z S ih =>
    have step := Nat.mul_le_mul_left z.2 (h.lower B N z.1 (hp z (.head _)))
    have tail := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw))
    simp only [gain,List.map_cons,List.sum_cons] at tail ⊢
    grind

end Erdos1206.Cofactors
