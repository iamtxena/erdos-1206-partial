import Erdos1206.EscapeTable
import Erdos1206.ClosureFactors

/-!
Prime order, composite witnesses and the actual closed-tree loss.
The final member of a list is the first prime stripped. The correct
priority is c(p)/p. A composite witness can be used if we check all
branches obtained by deleting one of its prime factors.
-/
namespace Erdos1206.PrefixTree.PrimeEscape
open Sieve Collisions RowExcess PrimeCoupling
variable {N a b d p q r t u : Nat} {c : Nat → Nat} {L : List Nat}

private theorem prime_mem (hp : Prime p) (pr : ∀ q ∈ L, Prime q)
    (dvd : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => simp at dvd; have := hp.1; omega
  | cons q L ih =>
    rw [List.prod_cons] at dvd
    rcases hp.split dvd with h|h
    · have eq := ((pr q (.head _)).2 p h).resolve_left (Nat.ne_of_gt hp.1)
      exact List.mem_cons.mpr (.inl eq)
    exact .tail _ (ih (fun s hs => pr s (.tail _ hs)) h)

private theorem prod_positive (pr : ∀ p ∈ L, Prime p) : 0 < L.prod := by
  induction L with
  | nil => decide
  | cons p L ih =>
    exact Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one (pr p (.head _)).1)
      (ih fun q hq => pr q (.tail _ hq))

def Priority (c : Nat → Nat) (L : List Nat) : Prop :=
  L.Pairwise fun p q => c q * p ≤ c p * q

/-- All divisors, each allowed to use its own cheapest prime. -/
def Payable (c : Nat → Nat) (N d : Nat) : Prop :=
  d ≤ N ∧ ∀ t, 1 < t → t ∣ d → ∃ p u, Prime p ∧ t = u*p ∧ u*c p ≤ N

theorem payable_of_budget (pr : ∀ p ∈ L, Prime p) (h : budget c L ≤ N) :
    Payable c N L.prod := by
  refine ⟨Nat.le_trans prod_le_budget h,fun t ht dv => ?_⟩
  obtain ⟨p,hp,u,e,b⟩ := divisor (c := c) pr ht dv
  exact ⟨p,u,pr p hp,e,Nat.le_trans b h⟩

theorem priority_iff (pr : ∀ p ∈ L, Prime p) (ord : Priority c L) :
    budget c L ≤ N ↔ Payable c N L.prod := by
  refine ⟨payable_of_budget pr, fun h => budget_le_iff.mpr ⟨h.1,?_⟩⟩
  rintro pre p suf rfl
  have pp := pr p (List.mem_append.mpr (.inr (.head _)))
  have prv : ∀ q ∈ pre, Prime q := fun q hq => pr q (List.mem_append.mpr (.inl hq))
  have large := Nat.lt_of_lt_of_le pp.1 (Nat.le_mul_of_pos_left p (prod_positive prv))
  have dv : pre.prod * p ∣ (pre ++ p :: suf).prod := by
    rw [List.prod_append,List.prod_cons,← Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  obtain ⟨q,u,pq,e,b⟩ := h.2 _ large dv
  have cheap : c p * q ≤ c q * p := by
    rcases pq.split (show q ∣ pre.prod * p by rw [e]; exact Nat.dvd_mul_left _ _) with m|m
    · exact (List.pairwise_append.mp ord).2.2 q (prime_mem pq prv m) p (.head _)
    rw [(pp.2 q m).resolve_left (Nat.ne_of_gt pq.1)]
    exact Nat.le_refl _
  refine Nat.le_trans ?_ b
  apply Nat.le_of_mul_le_mul_right _ (Nat.lt_trans Nat.zero_lt_one pp.1)
  calc
    pre.prod * c p * p = pre.prod * p * c p := by ac_rfl
    _ = u * (c p * q) := by rw [e]; ac_rfl
    _ ≤ u * (c q * p) := Nat.mul_le_mul_left u cheap
    _ = u * c q * p := (Nat.mul_assoc ..).symm

theorem priority_min {M : List Nat} (pr : ∀ p ∈ L, Prime p) (ord : Priority c L)
    (pm : ∀ p ∈ M, Prime p) (same : L.prod = M.prod) :
    budget c L ≤ budget c M := by
  rw [priority_iff pr ord,same]
  exact payable_of_budget pm (Nat.le_refl _)

/-- Increasing *numerical* order beats decreasing order on this pair. -/
theorem reversed_example :
    budget esc [113,157] = 349735 ∧ budget esc [157,113] = 2004733 := by decide

/-- The non-primality case uses the coordinate a itself. -/
theorem exclude_factor (ha : 1 < a) (ok : Valid a b) (le : u*b ≤ N) :
    ¬Node N (u*a) := by
  intro node
  have pu := Nat.pos_of_mul_pos_right node.pos
  rcases ok with r|escapes
  · have m : a ≤ N/(u*a) := (Nat.le_div_iff_mul_le node.pos).mpr (by
      rw [Nat.mul_comm a,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ r) le)
    exact Nat.ne_of_gt ha ((node.rough a (by omega) m).symm.eq_one_of_dvd
      (Nat.dvd_mul_left a u))
  exact escapes (descends pu le node.closedRows)

theorem outside_down (h : d ∈ outside N) (pt : 0 < t) (dv : t ∣ d) :
    t ∈ outside N := by
  obtain ⟨pd,le,no⟩ := mem_outside.mp h
  exact mem_outside.mpr ⟨pt,Nat.le_trans (Nat.le_of_dvd pd dv) le,
    fun v hv w => no v hv (Nat.dvd_trans w dv)⟩

/-- Given any affordable factor, all and only the single-deletion
branches for its prime divisors need to pass. Repetitions are allowed. -/
theorem strip_iff (ran : 0 < r*a ∧ r*a ≤ N) (ha : 1 < a) (ok : Valid a b)
    (le : r*b ≤ N) :
    r*a ∈ outside N ↔ ∀ p, Prime p → p ∣ a → (r*a)/p ∈ outside N := by
  constructor
  · intro h p hp dv
    have dt := Nat.dvd_trans dv (Nat.dvd_mul_left a r)
    exact outside_down h (Nat.div_pos (Nat.le_of_dvd ran.1 dt)
      (Nat.lt_trans Nat.zero_lt_one hp.1)) (Nat.div_dvd_of_dvd dt)
  intro sub
  refine mem_outside.mpr ⟨ran.1,ran.2,?_⟩
  rintro t ht ⟨k,e⟩
  have node := (mem_children.mp ht).1
  by_cases dv : a ∣ t
  · obtain ⟨m,rfl⟩ := dv
    have mr : m ≤ r := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
      rw [Nat.mul_comm a r]
      exact Nat.le_of_dvd ran.1 ⟨k,e⟩
    rw [Nat.mul_comm] at node
    exact exclude_factor ha ok (Nat.le_trans (Nat.mul_le_mul_right _ mr) le) node
  have ax : a ∣ t*k := e ▸ Nat.dvd_mul_left a r
  obtain ⟨i,j,hi,hj,ij⟩ := Nat.dvd_mul.mp ax
  have one : j ≠ 1 := by rintro rfl; simp at ij; exact dv (ij ▸ hi)
  have pj := Nat.pos_of_mul_pos_left (show 0 < i*j by omega)
  obtain ⟨p,hp,v⟩ := Representative.factor (show 1 < j by omega)
  have pa := Nat.dvd_trans v (show j ∣ a from ⟨i,by rw [Nat.mul_comm,ij]⟩)
  obtain ⟨m,rfl⟩ := Nat.dvd_trans v hj
  apply (mem_outside.mp (sub p hp pa)).2.2 t ht
  rw [e,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (Nat.lt_trans Nat.zero_lt_one hp.1)]
  exact Nat.dvd_mul_right _ _

theorem strip_pair (hp : Prime p) (hq : Prime q) (ok : Valid (p*q) b)
    (le : r*b ≤ N) (ran : 0 < r*(p*q) ∧ r*(p*q) ≤ N) :
    r*(p*q) ∈ outside N ↔ r*p ∈ outside N ∧ r*q ∈ outside N := by
  have pp := Nat.lt_trans Nat.zero_lt_one hp.1
  have pq := Nat.lt_trans Nat.zero_lt_one hq.1
  rw [strip_iff ran (Nat.lt_of_lt_of_le hp.1 (Nat.le_mul_of_pos_right _ pq)) ok le]
  have ep : r*(p*q)/p = r*q := by rw [Nat.mul_left_comm,Nat.mul_div_cancel_left _ pp]
  have eq : r*(p*q)/q = r*p := by rw [Nat.mul_comm p q,Nat.mul_left_comm,Nat.mul_div_cancel_left _ pq]
  constructor
  · intro h
    exact ⟨eq ▸ h q hq (Nat.dvd_mul_left _ _),ep ▸ h p hp (Nat.dvd_mul_right _ _)⟩
  rintro ⟨l,m⟩ v hv dv
  rcases hv.split dv with a|a
  · rw [(hp.2 v a).resolve_left (Nat.ne_of_gt hv.1),ep]; exact m
  rw [(hq.2 v a).resolve_left (Nat.ne_of_gt hv.1),eq]; exact l

/-- If the budget at the pair is its certified row (or roughness),
combine the two single-deletion budgets by a maximum. -/
theorem pair_budget {M : List Nat} (hp : Prime p) (hq : Prime q)
    (ok : Valid (p*q) b) (lc : ∀ s ∈ L, Prime s ∧ Valid s (c s))
    (mc : ∀ s ∈ M, Prime s ∧ Valid s (c s))
    (e : L.prod = r*p) (f : M.prod = r*q)
    (ran : 0 < r*(p*q) ∧ r*(p*q) ≤ N)
    (h : max (r*b) (max (budget c L) (budget c M)) ≤ N) :
    r*(p*q) ∈ outside N := by
  obtain ⟨le,k⟩ := Nat.max_le.mp h
  obtain ⟨l,m⟩ := Nat.max_le.mp k
  apply (strip_pair hp hq ok le ran).mpr
  rw [← e,← f]
  exact ⟨outside_of_budget lc ⟨prod_positive (fun s hs => (lc s hs).1),
    Nat.le_trans prod_le_budget l⟩ l, outside_of_budget mc
      ⟨prod_positive (fun s hs => (mc s hs).1),Nat.le_trans prod_le_budget m⟩ m⟩

theorem large_sealed {h : Nat} (hp : Prime p) (big : 3*(h+1)^2 < p)
    (le : b < (h+1)*p) : Sealed b p := by
  have pp := Nat.lt_trans Nat.zero_lt_one hp.1
  have hh : h+1 ≤ (h+1)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have five : 5 ≤ p := by
    have := hp.2 2
    by_cases sm : p = 4
    · simp [sm] at this
    omega
  have free : Density.Free (ThinCopies.Bad h) p := by
    intro w bad dv
    have gt := bad.1
    have eq := (hp.2 w dv).resolve_left (Nat.ne_of_gt gt)
    subst w
    have same : ∀ q, Prime q → q ∣ p → q = p :=
      fun q hq qd => (hp.2 q qd).resolve_left (Nat.ne_of_gt hq.1)
    obtain ⟨u,v,x,y,_,_,pm,bx,by',⟨a⟩⟩ :=
      ClosureFactors.bad_code bad (fun q hq qd => (same _ hq qd).symm ▸ five)
    have small := ClosureFactors.rough_bound a pp pm bx by' big (K := p-1)
      (fun q hq qd => by have := same _ hq qd; omega)
    have pd := Nat.pos_of_mul_pos_left (show 0 < a.c*a.d by rwa [a.modulus])
    have one : a.d = 1 := by
      by_cases one : a.d = 1
      · exact one
      have := Nat.mul_le_mul_left (p-1) (show 2 ≤ a.d by omega)
      omega
    have linear := (a.size pm bx by').2
    rw [show a.c = p by simpa [one] using a.modulus,Nat.pow_succ p 2] at linear
    have := Nat.le_of_mul_le_mul_right linear pp
    have : p ≤ p^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pp
    omega
  intro q g x hx y hy n dx dy
  exact ThinCopies.closed le free g hx hy n dx dy

/-- At height below h+1 a prime with a valid discount is either
small or split and at most 3(h+1)^2. -/
theorem no_discount {h : Nat} (hp : Prime p) (small : b < (h+1)*p)
    (big : h+1 ≤ p) (safe : 3*(h+1)^2 < p ∨ (5 ≤ p ∧ p%3 = 2 ∧ 2*(h+1) < p^2)) :
    ¬Valid p b := by
  intro v
  rcases v with v|v
  · exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right p big) v) small
  apply v
  rcases safe with large|inert
  · exact large_sealed hp large small
  apply ClosureFactors.inert_sealed (Nat.lt_trans Nat.zero_lt_one hp.1)
  intro q hq dv
  rw [(hp.2 q dv).resolve_left (Nat.ne_of_gt hq.1)]
  have l := (Nat.div_lt_iff_lt_mul (Nat.lt_trans Nat.zero_lt_one hp.1)).mpr small
  exact ⟨inert.1,inert.2.1,by have := inert.2.2; omega⟩

theorem prime_failure {h : Nat} (hd : 1 < d) (upper : N < (h+1)*d)
    (safe : ∀ p, Prime p → p ∣ d → h+1 ≤ p ∧
      (3*(h+1)^2 < p ∨ (5 ≤ p ∧ p%3 = 2 ∧ 2*(h+1) < p^2)))
    (e : L.prod = d) (lc : ∀ s ∈ L, Prime s ∧ Valid s (c s)) :
    N < budget c L := by
  obtain ⟨p,hp,u,eq,le⟩ := divisor (c := c) (fun s hs => (lc s hs).1) hd (show d ∣ L.prod by rw [e]; exact Nat.dvd_refl _)
  obtain ⟨pr,ok⟩ := lc p hp
  obtain ⟨big,g⟩ := safe p pr (by rw [eq]; exact Nat.dvd_mul_left _ _)
  apply Nat.lt_of_not_ge
  intro l
  have lt := Nat.lt_of_le_of_lt (Nat.le_trans le l) upper
  rw [eq,Nat.mul_left_comm (h+1)] at lt
  exact no_discount pr (Nat.lt_of_mul_lt_mul_left lt) big g ok

theorem pair_cert : Valid (47*2389) 1017316 :=
  valid_of_cert (q := ⟨540029,1017316,785981,898264⟩) (by decide)

theorem pair_primes : Prime 47 ∧ Prime 2389 := by
  constructor <;> apply prime_of_small (K := 50) <;> decide

/-- No prime cost function and no ordering suffices, even with arbitrary
additional factors above 972. -/
theorem lifted_failure (pos : 0 < r) (large : ∀ p, Prime p → p ∣ r → 972 < p)
    (upper : N < 18*(r*112283)) (e : L.prod = r*112283)
    (lc : ∀ s ∈ L, Prime s ∧ Valid s (c s)) : N < budget c L := by
  apply prime_failure (h := 17) (by omega) upper _ e lc
  intro p hp dv
  rcases hp.split dv with a|a
  · have := large _ hp a
    exact ⟨by omega,Or.inl (by omega)⟩
  change p ∣ 47*2389 at a
  rcases hp.split a with m|m
  · rw [(pair_primes.1.2 p m).resolve_left (Nat.ne_of_gt hp.1)]
    decide
  rw [(pair_primes.2.2 p m).resolve_left (Nat.ne_of_gt hp.1)]
  decide

theorem strict_pair (low : 1017316 ≤ N) (high : N < 18*112283) :
    112283 ∈ outside N ∧ ∀ (c : Nat → Nat) (L : List Nat), L.prod = 112283 →
      (∀ s ∈ L, Prime s ∧ Valid s (c s)) → N < budget c L := by
  constructor
  · apply pair_budget (c := fun _ => 1017316) (L := [47]) (M := [2389]) (r := 1)
      pair_primes.1 pair_primes.2 pair_cert
    · intro s hs
      rw [show s = 47 by simpa using hs]
      exact ⟨pair_primes.1,Or.inl (by decide)⟩
    · intro s hs
      rw [show s = 2389 by simpa using hs]
      exact ⟨pair_primes.2,valid_of_cert (q := ⟨540029,1017316,785981,898264⟩) (by decide)⟩
    · decide
    · decide
    · omega
    exact Nat.le_trans (by decide) low
  intro c L e lc
  exact lifted_failure (r := 1) (by decide)
    (fun p hp dv => by have := Nat.dvd_one.mp dv; have := hp.1; omega) (by omega)
    (by simpa using e) lc

end Erdos1206.PrefixTree.PrimeEscape
