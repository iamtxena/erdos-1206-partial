import Erdos1206.Representative

/-!
For fixed r, a dense divisor-closed set can omit only a summable family
of integers d whose prime factors are all at least d^(1/r). No assumption
of pairwise coprimality is needed. Count products d*x with x a survivor.
Two labels d,e on the same product must share a prime. Consequently all
prime factors of e lie in a bounded range of powers of d. A typical x
has few prime factors in that range, by counting multiples.
-/

namespace Erdos1206.Rough
open Density Sieve Representative Classical

/-- All prime factors are large compared to the number. Includes 1. -/
def LargeFactors (r d : Nat) : Prop :=
  ∀ p, Prime p → p ∣ d → d ≤ p^r

variable {d r X k : Nat}

-- Elementary finite double counting.
private noncomputable def hits (l : List Nat) (P : Nat → Prop) :=
  l.filter fun t => decide (P t)

private theorem hit {l : List Nat} {P : Nat → Prop} {t : Nat} :
    t ∈ hits l P ↔ t ∈ l ∧ P t := by simp [hits]

private theorem distinct {l : List Nat} (hl : l.Nodup) (P : Nat → Prop) :
    (hits l P).Nodup := List.Nodup.sublist List.filter_sublist hl

private theorem inc (l : List Nat) (P : Nat → Prop) :
    (hits l P).length = (l.map fun t => if P t then 1 else 0).sum := by
  induction l with
  | nil => simp [hits]
  | cons x l ih =>
    by_cases h : P x <;> simp [hits,h] at ih ⊢ <;> omega

private theorem sumAdd (l : List Nat) (f g : Nat → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l <;> simp_all <;> omega

private theorem swap (l s : List Nat) (R : Nat → Nat → Prop) :
    (l.map fun x => (hits s (R x)).length).sum =
    (s.map fun y => (hits l (fun x => R x y)).length).sum := by
  induction l with
  | nil =>
    simp [hits]
    induction s with
    | nil => rfl
    | cons t s ih => rw [List.map_cons,List.sum_cons,Nat.zero_add,← ih]
  | cons a l ih =>
    have he (y : Nat) : (hits (a :: l) (fun x => R x y)).length =
        (if R a y then 1 else 0) + (hits l (fun x => R x y)).length := by
      by_cases h : R a y <;> simp [hits,h] <;> omega
    simp only [List.map_cons,List.sum_cons,ih,he]
    rw [sumAdd,inc]

private theorem compare (l : List Nat) (f g : Nat → Nat) (a b : Nat)
    (h : ∀ t ∈ l, a*f t ≤ b*g t) :
    a*(l.map f).sum ≤ b*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h t (.head _)) (ih fun _ ht => h _ (List.mem_cons_of_mem _ ht))

private theorem total (l : List Nat) (f : Nat → Nat) (B : Nat)
    (h : ∀ t ∈ l, f t ≤ B) : (l.map f).sum ≤ B*l.length := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih fun _ ht => h _ (List.mem_cons_of_mem _ ht)) (h t (.head _))

-- A list of distinct primes dividing x has product ≤ x. We only
-- need the version with a common lower bound on their powers.
private theorem few {x d s b : Nat} (hd : 1 < d) (hx : 0 < x) (hb : x ≤ d^b)
    (l : List Nat) (hl : l.Nodup)
    (hp : ∀ p ∈ l, Prime p ∧ p ∣ x ∧ d ≤ p^s) : l.length ≤ b*s := by
  have aux (n : Nat) (hn : 0 < n) (u : List Nat) (hu : u.Nodup)
      (h : ∀ p ∈ u, Prime p ∧ p ∣ n ∧ d ≤ p^s) : d^u.length ≤ n^s := by
    induction u generalizing n with
    | nil => simp only [List.length_nil,Nat.pow_zero]; exact Nat.pow_pos hn
    | cons p u ih =>
      obtain ⟨hne,hu⟩ := List.nodup_cons.mp hu
      obtain ⟨hpr,⟨a,rfl⟩,hle⟩ := h p (.head _)
      rw [List.length_cons,Nat.pow_succ',Nat.mul_pow]
      refine Nat.mul_le_mul hle (ih a (Nat.pos_of_mul_pos_left hn) hu ?_)
      intro q hq
      obtain ⟨hqr,hdiv,hb'⟩ := h q (List.mem_cons_of_mem _ hq)
      exact ⟨hqr,(hqr.split hdiv).resolve_left (fun e => hne ((hqr.eq hpr e) ▸ hq)),hb'⟩
  apply (Nat.pow_le_pow_iff_right hd).mp
  rw [Nat.pow_mul]
  exact Nat.le_trans (aux x hx l hl hp) (Nat.pow_le_pow_left hb s)

private def Window (r d p : Nat) := Prime p ∧ d ≤ p^(r*r) ∧ p ≤ d^r

private noncomputable def localPrimes (r d : Nat) := points (Window r d) (d^r)

private theorem local_mem {p : Nat} : p ∈ localPrimes r d ↔ Window r d p := by
  rw [localPrimes,mem]
  exact ⟨fun h => h.2.2,fun h => ⟨by have := h.1.1; omega,h.2.2,h⟩⟩

private noncomputable def primesAt (r d x : Nat) :=
  hits (localPrimes r d) (fun p => p ∣ x)

private theorem prime_mem {p x : Nat} :
    p ∈ primesAt r d x ↔ Window r d p ∧ p ∣ x := by rw [primesAt,hit,local_mem]

private theorem short (hd : 1 < d) {x : Nat} (hx : 0 < x) (hb : x ≤ d^r) :
    (primesAt r d x).length ≤ r*(r*r) :=
  few hd hx hb _ (distinct (nodup _ _) _) fun _ h =>
    ⟨(prime_mem.mp h).1.1,(prime_mem.mp h).2,(prime_mem.mp h).1.2.1⟩

private theorem num_multiples (p X : Nat) (hp : 0 < p) :
    (hits (List.range' 1 X) (fun x => p ∣ x)).length = X/p := by
  let l := (List.range' 1 (X/p)).map fun i => p*i
  have he : l.length = X/p := by simp [l]
  have hl : l.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [l,List.length_map] at hi hj
    simp only [l,List.getElem_map]
    exact fun h => List.pairwise_iff_getElem.mp (List.nodup_range' (s := 1) (n := X/p))
      _ _ hi hj hij (Nat.eq_of_mul_eq_mul_left hp h)
  rw [← he]
  apply Nat.le_antisymm
  · apply (distinct List.nodup_range' _).length_le_of_subset
    intro x h
    obtain ⟨h,⟨i,rfl⟩⟩ := hit.mp h
    obtain ⟨h1,h2⟩ := List.mem_range'_1.mp h
    have := Nat.pos_of_mul_pos_left h1
    have := (Nat.le_div_iff_mul_le hp).mpr (show i*p ≤ X by rw [Nat.mul_comm]; omega)
    exact List.mem_map.mpr ⟨i,List.mem_range'_1.mpr (by omega),rfl⟩
  · apply hl.length_le_of_subset
    intro x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨h1,h2⟩ := List.mem_range'_1.mp hi
    have := Nat.mul_pos hp h1
    have := Nat.le_trans (Nat.mul_le_mul_left p (show i ≤ X/p by omega)) (Nat.mul_div_le _ _)
    exact hit.mpr ⟨List.mem_range'_1.mpr (by omega),Nat.dvd_mul_right _ _⟩

private theorem mean_eq (r d X : Nat) :
    ((List.range' 1 X).map fun x => (primesAt r d x).length).sum =
      weight X (localPrimes r d) := by
  unfold primesAt
  rw [swap]
  unfold weight
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  exact num_multiples p X (by have := (local_mem.mp hp).1.1; omega)

-- At X ≤ d^r each individual x has a bounded count. For larger X
-- scale the number of multiples of each p from d^r up to X.
private theorem mean_bound (hd : 1 < d) (r X : Nat) :
    ((List.range' 1 X).map fun x => (primesAt r d x).length).sum ≤ 2*(r*(r*r))*X := by
  have small (Y : Nat) (hy : Y ≤ d^r) :
      ((List.range' 1 Y).map fun x => (primesAt r d x).length).sum ≤ r*(r*r)*Y := by
    have := total (List.range' 1 Y) (fun x => (primesAt r d x).length) (r*(r*r))
      (fun x hx => short hd (List.mem_range'_1.mp hx).1
        (by have := List.mem_range'_1.mp hx; omega))
    simpa using this
  by_cases h : X ≤ d^r
  · rw [Nat.mul_assoc]
    have := small X h
    omega
  have h1 := small (d^r) (Nat.le_refl _)
  rw [mean_eq] at h1 ⊢
  have he : d^r*weight X (localPrimes r d) ≤ 2*X*weight (d^r) (localPrimes r d) := by
    apply compare
    intro p hp
    obtain ⟨hpr,_,hle⟩ := local_mem.mp hp
    have hp1 := hpr.1
    have hl : 1 ≤ d^r/p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2 := Nat.lt_mul_div_succ (d^r) (show 0 < p by omega)
    have h3 := Nat.mul_le_mul_left p (show d^r/p+1 ≤ 2*(d^r/p) by omega)
    have h4 := Nat.mul_le_mul_right (X/p) (Nat.le_trans (Nat.le_of_lt h2) h3)
    have h5 := Nat.mul_le_mul_left (2*(d^r/p)) (Nat.mul_div_le X p)
    grind
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := r) (show 0 < d by omega))
  exact Nat.le_trans he (Nat.le_trans (Nat.mul_le_mul_left (2*X) h1) (by grind))

private def cutoff (k r : Nat) := 4*k*(r*(r*r))
private def Typical (k r d x : Nat) := (primesAt r d x).length ≤ cutoff k r

private theorem typical_many {P : Nat → Prop} (hd : 1 < d) (r : Nat)
    (hsize : X ≤ k*(points P X).length) :
    X ≤ 2*k*(points (fun x => P x ∧ Typical k r d x) X).length := by
  let L := points (fun x => P x ∧ Typical k r d x) X
  let bad := points (fun x => ¬ Typical k r d x) X
  have sub : points P X ⊆ L ++ bad := by
    intro x h
    obtain ⟨hx,hb,hp⟩ := mem.mp h
    apply List.mem_append.mpr
    by_cases ht : Typical k r d x
    · exact Or.inl (mem.mpr ⟨hx,hb,hp,ht⟩)
    · exact Or.inr (mem.mpr ⟨hx,hb,ht⟩)
  have he : (cutoff k r+1)*bad.length ≤ 2*(r*(r*r))*X := by
    let B (x : Nat) := ¬ Typical k r d x
    have eq : bad = hits (List.range' 1 X) B := rfl
    rw [eq,inc]
    apply Nat.le_trans _ (mean_bound hd r X)
    rw [← Nat.one_mul (((List.range' 1 X).map fun x => (primesAt r d x).length).sum)]
    apply compare
    intro x _
    by_cases h : B x
    · simp [h]
      exact Nat.lt_of_not_ge h
    · simp [h]
  have hb : 2*k*bad.length ≤ X := by
    by_cases h : r = 0
    · subst r
      simp [cutoff] at he
      simp [he]
    have hr : 0 < r := by omega
    have hu := Nat.mul_pos hr (Nat.mul_pos hr hr)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) hu)
    unfold cutoff at he
    grind
  have h1 := Nat.mul_le_mul_left k ((nodup _ _).length_le_of_subset sub)
  rw [List.length_append] at h1
  change X ≤ 2*k*L.length
  grind

-- Integers with at most r prime factors, including multiplicity, can
-- be encoded by r choices from the available primes together with 1.
private def Word (l : List Nat) : Nat → Nat → Prop
  | 0, e => e = 1
  | s+1, e => ∃ a ∈ (1 :: l), ∃ b, Word l s b ∧ e = a*b

private theorem words (l : List Nat) (r : Nat) :
    Count (Word l r) ((l.length+1)^r) := by
  induction r with
  | zero =>
    rw [Nat.pow_zero]
    exact Count.single (by simp [Word])
  | succ r ih =>
    rw [Nat.pow_succ']
    have cl : Count (fun p => p ∈ 1 :: l) (l.length+1) := ⟨_,by simp,fun _ h => h⟩
    apply cl.index (fun a e => ∃ b, Word l r b ∧ e = a*b)
    · exact fun _ h => h
    intro a _
    obtain ⟨u,hu,h⟩ := ih
    refine ⟨u.map (a * ·),by simpa,?_⟩
    rintro e ⟨_,b,hb,rfl⟩
    exact List.mem_map.mpr ⟨b,h _ hb,rfl⟩

private theorem represent {e : Nat} {l : List Nat} (he : 1 < e)
    (hr : LargeFactors r e) (hp : ∀ p, Prime p → p ∣ e → p ∈ l) : Word l r e := by
  obtain ⟨p,hpr,hpe⟩ := factor he
  obtain ⟨a,⟨ha,hdiv⟩,hmin⟩ := Divisors.least
    (P := fun p => Prime p ∧ p ∣ e) ⟨p,hpr,hpe⟩
  have aux (s n : Nat) (hn : 0 < n) (hd : n ∣ e) (hb : n ≤ a^s) : Word l s n := by
    induction s generalizing n with
    | zero => rw [Nat.pow_zero] at hb; exact (show n = 1 by omega)
    | succ s ih =>
      rw [Word]
      by_cases h : n = 1
      · subst n
        exact ⟨1,.head _,1,ih 1 hn hd (Nat.pow_pos (by have := ha.1; omega)),rfl⟩
      obtain ⟨q,hq,⟨t,rfl⟩⟩ := factor (show 1 < n by omega)
      have hd' := Nat.dvd_trans (Nat.dvd_mul_right q t) hd
      refine ⟨q,List.mem_cons_of_mem _ (hp q hq hd'),t,ih t (Nat.pos_of_mul_pos_left hn)
        (Nat.dvd_trans (Nat.dvd_mul_left t q) hd) ?_,rfl⟩
      rw [Nat.pow_succ'] at hb
      exact Nat.le_of_mul_le_mul_left
        (Nat.le_trans (Nat.mul_le_mul_right _ (hmin _ ⟨hq,hd'⟩)) hb) (by have := ha.1; omega)
  exact aux r e (by omega) (Nat.dvd_refl _) (hr a ha hdiv)

-- If e divides d*x but does not divide x, its prime factors are in
-- the window of d, even when e and d share just a single small factor.
private theorem nearby {e x : Nat} (hd : 1 < d) (he : 1 < e)
    (hr : LargeFactors r d) (hr' : LargeFactors r e)
    (hdiv : e ∣ d*x) (hmiss : ¬ e ∣ x) :
    Word (primesAt r d d ++ primesAt r d x) r e := by
  obtain ⟨i,j,hi,hj,hij⟩ := Nat.dvd_mul.mp hdiv
  have hi' : 1 < i := by
    have := Nat.pos_of_dvd_of_pos hi (show 0 < d by omega)
    by_cases h : i = 1
    · rw [h,Nat.one_mul] at hij
      exact False.elim (hmiss (hij ▸ hj))
    omega
  obtain ⟨a,ha,hai⟩ := factor hi'
  have had := Nat.dvd_trans hai hi
  have hae : a ∣ e := Nat.dvd_trans hai (hij ▸ Nat.dvd_mul_right i j)
  have hde := Nat.le_trans (hr a ha had)
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hae) r)
  have hed := Nat.le_trans (hr' a ha hae)
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) had) r)
  apply represent he hr'
  intro p hpr hp
  have hw : Window r d p := by
    refine ⟨hpr,?_,Nat.le_trans (Nat.le_of_dvd (by omega) hp) hed⟩
    rw [Nat.pow_mul]
    exact Nat.le_trans hde (Nat.pow_le_pow_left (hr' _ hpr hp) r)
  apply List.mem_append.mpr
  exact (hpr.split (Nat.dvd_trans hp hdiv)).imp (fun h => prime_mem.mpr ⟨hw,h⟩)
    (fun h => prime_mem.mpr ⟨hw,h⟩)

private def Mark (P : Nat → Prop) (k r d n : Nat) :=
  ∃ x, 0 < x ∧ P x ∧ Typical k r d x ∧ n = d*x

/-- Upper bound on the number of labels for one product. -/
def capacity (k r : Nat) := (r+4*k*(r*(r*r))+1)^r

private theorem column {P : Nat → Prop} {l : List Nat}
    (hl : l.Nodup) (hd : ∀ d ∈ l, 1 < d ∧ LargeFactors r d)
    (hfree : ∀ x, 0 < x → P x → ∀ e ∈ l, ¬ e ∣ x) (n k : Nat) :
    (hits l (fun d => Mark P k r d n)).length ≤ capacity k r := by
  by_cases h : ∃ d ∈ l, Mark P k r d n
  case neg =>
    have : hits l (fun d => Mark P k r d n) ⊆ [] :=
      fun e he => False.elim (h ⟨e,hit.mp he⟩)
    exact Nat.le_trans ((distinct hl _).length_le_of_subset this) (Nat.zero_le _)
  obtain ⟨d,hmem,x,hx,hpx,ht,rfl⟩ := h
  obtain ⟨hd1,hr⟩ := hd d hmem
  let u := primesAt r d d ++ primesAt r d x
  have hu : u.length ≤ r+cutoff k r := by
    rw [show u = _ ++ _ from rfl,List.length_append]
    refine Nat.add_le_add (Nat.le_trans (few hd1 (show 0 < d by omega) (b := 1) (s := r)
      (by simp) (primesAt r d d) (distinct (nodup _ _) _) ?_) (by simp)) ht
    intro p hp
    obtain ⟨⟨hpr,_,_⟩,hdiv⟩ := prime_mem.mp hp
    exact ⟨hpr,hdiv,hr _ hpr hdiv⟩
  apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) r)
  obtain ⟨w,hw,hcover⟩ := words u r
  apply Nat.le_trans _ hw
  apply (distinct hl _).length_le_of_subset
  intro e hmem'
  obtain ⟨he,y,_,_,_,heq⟩ := hit.mp hmem'
  exact hcover e (nearby hd1 (hd e he).1 hr (hd e he).2 ⟨y,heq⟩ (hfree x hx hpx e he))

private theorem row {P : Nat → Prop} (hd : 1 < d) (r : Nat)
    (hs : X/d ≤ k*(points P (X/d)).length) :
    X/d ≤ 2*k*(hits (List.range' 1 X) (Mark P k r d)).length := by
  apply Nat.le_trans (typical_many hd r hs)
  apply Nat.mul_le_mul_left
  let l := points (fun x => P x ∧ Typical k r d x) (X/d)
  have hl : (l.map (d * ·)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    exact fun h => List.pairwise_iff_getElem.mp (nodup _ _) _ _ hi hj hij
      (Nat.eq_of_mul_eq_mul_left (by omega) h)
  rw [← List.length_map (f := (d * ·))]
  apply hl.length_le_of_subset
  intro n hn
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
  obtain ⟨hpos,hb,hp,ht⟩ := mem.mp hx
  have := Nat.le_trans (Nat.mul_le_mul_left d hb) (Nat.mul_div_le X d)
  have := Nat.mul_pos (show 0 < d by omega) hpos
  exact hit.mpr ⟨List.mem_range'_1.mpr (by omega),x,hpos,hp,ht,rfl⟩

/-- The factor 2 accounts for discarding atypical multipliers. -/
def cost (k r : Nat) := 2*k*capacity k r

/-- Count the marks first by d, then by the product n. -/
theorem weight_le {P : Nat → Prop} (l : List Nat)
    (hl : l.Nodup) (hd : ∀ d ∈ l, 1 < d ∧ LargeFactors r d)
    (hfree : ∀ x, 0 < x → P x → ∀ e ∈ l, ¬ e ∣ x)
    (hs : ∀ d ∈ l, X/d ≤ k*(points P (X/d)).length) :
    weight X l ≤ cost k r*X := by
  let s := List.range' 1 X
  have h : 1*weight X l ≤ 2*k*(l.map fun d => (hits s (Mark P k r d)).length).sum :=
    compare _ _ _ _ _ (fun d hd' => by rw [Nat.one_mul]; exact row (hd d hd').1 r (hs d hd'))
  rw [Nat.one_mul,swap] at h
  have hc := total s (fun n => (hits l (fun d => Mark P k r d n)).length) (capacity k r)
    (fun n _ => column hl hd hfree n k)
  rw [show s.length = X by simp [s]] at hc
  exact Nat.le_trans h (by rw [cost,Nat.mul_assoc (2*k) (capacity k r)]; exact Nat.mul_le_mul_left _ hc)

/-- No disjointness condition on the prime supports, even across scales. -/
theorem forbidden_budget {P : Nat → Prop} (hc : Closed P)
    (hs : ∀ N, N ≤ k*(points P N).length) (r : Nat) :
    Budget (fun d => 1 < d ∧ LargeFactors r d ∧ ¬ P d) (cost k r) := by
  intro X _
  refine ⟨points (fun d => 1 < d ∧ LargeFactors r d ∧ ¬ P d) X,
    fun d hd hb => mem.mpr ⟨by have := hd.1; omega,hb,hd⟩,?_⟩
  apply weight_le (P := P) _ (nodup _ _)
  · intro d hd
    exact ⟨(mem.mp hd).2.2.1,(mem.mp hd).2.2.2.1⟩
  · intro x hx hpx e he hdiv
    exact (mem.mp he).2.2.2.2 (hc x e hx hpx hdiv)
  · exact fun _ _ => hs _

-- A single dense prefix suffices if its size exceeds a common period.
-- Repeat the prefix in consecutive intervals of length D, preserving
-- avoidance of the fixed finite list. No density at shorter scales is used.
private theorem repeat_prefix {P : Nat → Prop} {N D : Nat} {l : List Nat}
    (hd : N ≤ D) (hdiv : ∀ d ∈ l, d ∣ D)
    (hfree : ∀ x, 0 < x → x ≤ N → P x → ∀ d ∈ l, ¬d ∣ x)
    (t Y : Nat) (hle : t*D ≤ Y) :
    t*(points P N).length ≤ (points (Free (fun d => d ∈ l)) Y).length := by
  have hi : Blocks.Many (fun i => i < t) t :=
    ⟨List.range t,List.nodup_range,by simp,fun _ h => List.mem_range.mp h⟩
  have hx : Blocks.Many (fun x => 0 < x ∧ x ≤ N ∧ P x) (points P N).length :=
    ⟨_,nodup _ _,Nat.le_refl _,fun _ h => mem.mp h⟩
  have bound : Count (fun x => x ∈ points (Free (fun d => d ∈ l)) Y)
      (points (Free (fun d => d ∈ l)) Y).length := ⟨_,Nat.le_refl _,fun _ h => h⟩
  refine Blocks.Many.le_count ((Blocks.prod hi hx).map (fun z => z.1*D+z.2) ?_ ?_) bound
  · rintro ⟨i,x⟩ ⟨hi,hx,hb,hp⟩
    change i < t at hi
    have := Nat.mul_le_mul_right D hi
    rw [Nat.succ_mul] at this
    apply mem.mpr
    change 0 < i*D+x ∧ i*D+x ≤ Y ∧ _
    refine ⟨by omega,by omega,fun d hu he => hfree x hx hb hp d hu ?_⟩
    exact (Nat.dvd_add_iff_right (Nat.dvd_trans (hdiv d hu) (Nat.dvd_mul_left D i))).mpr he
  · rintro ⟨i,x⟩ ⟨_,hx,hb,_⟩ ⟨j,y⟩ ⟨_,hy,hc,_⟩ he
    change i*D+x = j*D+y at he
    have aux {a b : Nat} (h : a < b) : a*D+D ≤ b*D := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ h
    have : i = j := by
      rcases Nat.lt_trichotomy i j with h|h|h
      · have := aux h; omega
      · exact h
      · have := aux h; omega
    subst j
    have : x = y := by omega
    rw [this]

/-- At one terminal prefix of length N, a common multiple of the
tested moduli up to N suffices. The prefix need not be divisor-closed
if we assume that it avoids their multiples. -/
theorem terminal {P : Nat → Prop} {N Q : Nat} (l : List Nat)
    (hl : l.Nodup) (hd : ∀ d ∈ l, 1 < d ∧ LargeFactors r d)
    (hq : 0 < Q) (hN : Q ≤ N) (hdiv : ∀ d ∈ l, d ∣ Q)
    (hfree : ∀ x, 0 < x → x ≤ N → P x → ∀ d ∈ l, ¬d ∣ x)
    (hs : N ≤ k*(points P N).length) (M : Nat) :
    weight M l ≤ cost (4*k) r*M := by
  let D := Q*(N/Q+1)
  have hd1 : N < D := Nat.lt_mul_div_succ N hq
  have hd2 : D ≤ 2*N := by
    have := Nat.mul_div_le N Q
    unfold D
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hd3 (d : Nat) (h : d ∈ l) : d ∣ D :=
    Nat.dvd_trans (hdiv d h) (Nat.dvd_mul_right _ _)
  let A := Free (fun d => d ∈ l)
  by_cases hm : M = 0
  · subst M
    have hz : weight 0 l ≤ 0*l.length := total l (fun d => 0/d) 0 (by simp)
    simpa using hz
  have hmq := Nat.le_mul_of_pos_left Q (show 0 < M by omega)
  have hw : weight ((M*Q)*D) l ≤ cost (4*k) r*((M*Q)*D) := by
    apply weight_le (P := A) l hl hd (fun _ _ hp _ he => hp _ he)
    intro d h
    have hd' := (hd d h).1
    have hle := Nat.le_of_dvd hq (hdiv _ h)
    let t := (M*Q)/d
    let Y := (M*Q)*D/d
    have hlo : t*D ≤ Y := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right D (Nat.div_mul_le_self (M*Q) d)
    have hhi : Y ≤ 2*t*D := by
      have h1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
      have h2 : M*Q < d*(t+1) := Nat.lt_mul_div_succ _ (by omega)
      have h3 := Nat.mul_le_mul_left d (show t+1 ≤ 2*t by omega)
      have h4 := Nat.mul_le_mul_right D (Nat.le_trans (Nat.le_of_lt h2) h3)
      apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
      exact Nat.le_trans (Nat.div_mul_le_self _ _) (by grind)
    have h1 := repeat_prefix (Nat.le_of_lt hd1) hd3 hfree t Y hlo
    change Y ≤ 4*k*(points A Y).length
    have h2 := Nat.mul_le_mul_left t hs
    have h3 := Nat.mul_le_mul_left (2*t) hd2
    have h4 := Nat.mul_le_mul_left (4*k) h1
    unfold A
    grind
  have scale : (Q*D)*weight M l ≤ 1*weight ((M*Q)*D) l := by
    apply compare
    intro d h
    rw [Nat.one_mul]
    apply (Nat.le_div_iff_mul_le (by have := (hd d h).1; omega : 0 < d)).mpr
    rw [Nat.mul_assoc (Q*D),Nat.mul_assoc M,Nat.mul_comm M]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  rw [Nat.one_mul] at scale
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hq (show 0 < D by omega))
  exact Nat.le_trans scale (Nat.le_trans hw (by grind))

end Erdos1206.Rough
