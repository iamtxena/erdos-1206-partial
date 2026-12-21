import Erdos1206.PrunedTree

/-!
The dilations of the first collision that are charged at the root.
A child of size at least twelve meeting such a row contains the whole row.
We count dilations with no proper rough divisor by products of bounded factors.
-/
namespace Erdos1206.PrefixTree
open Density
noncomputable section

/-- Dilations of (1,9,10,12) not contained in any proper child. -/
def seeds (N : Nat) :=
  points (fun d => ∀ t ∈ children N, ¬ t ∣ d) (N / 12)

def largeBlocks (N : Nat) := (children N).filter (fun t => 12 ≤ N/t)

theorem largeBlocks_pruning : Pruning largeBlocks := fun _ => List.filter_sublist

variable {N d K t b : Nat}

/-- Each 1729 dilation either crosses at this node or belongs to
exactly one child, where its index is divided by the child scale. -/
theorem seeds_split (N : Nat) :
    (seeds N).length + subtotal (fun h => h/12) N = N/12 := by
  let L := fun n : Nat => List.range' 1 (n/12)
  have rg (x : Nat) : x ∈ L N ↔ 0 < x ∧ x ≤ N/12 := by
    rw [show L N = List.range' 1 (N/12) from rfl,List.mem_range'_1]
    omega
  have sp (x : Nat) : x ∈ pick N L ↔ x ∈ L N ∧ ∃ t ∈ children N, t ∣ x := by
    rw [rg]
    constructor
    · intro m
      obtain ⟨t,mt,hm⟩ := List.mem_flatMap.mp m
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hm
      obtain ⟨p,h⟩ := List.mem_range'_1.mp ma
      have pt := (mem_children.mp mt).1.pos
      refine ⟨⟨Nat.mul_pos pt p,?_⟩,t,mt,Nat.dvd_mul_right _ _⟩
      have q : a ≤ N/12/t := by
        rw [Nat.div_div_eq_div_mul,Nat.mul_comm 12,← Nat.div_div_eq_div_mul]
        omega
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le pt).mp q
    · rintro ⟨⟨p,h⟩,t,mt,a,rfl⟩
      have q := (Nat.le_div_iff_mul_le (mem_children.mp mt).1.pos).mpr
        (show a*t ≤ N/12 by rwa [Nat.mul_comm])
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm 12,← Nat.div_div_eq_div_mul] at q
      exact List.mem_flatMap.mpr ⟨t,mt,List.mem_map.mpr ⟨a,List.mem_range'_1.mpr
        ⟨Nat.pos_of_mul_pos_left p,by omega⟩,rfl⟩⟩
  have nd : (seeds N ++ pick N L).Nodup := by
    refine List.nodup_append.mpr ⟨Density.nodup _ _,pick_nodup N L
      (fun _ => List.nodup_range') ?_,?_⟩
    · intro n x m
      obtain ⟨p,q⟩ := List.mem_range'_1.mp m
      have := Nat.div_le_self n 12
      exact List.mem_range'_1.mpr ⟨p,by omega⟩
    rintro x hx _ hy rfl
    obtain ⟨t,ht,dv⟩ := ((sp x).mp hy).2
    exact (Density.mem.mp hx).2.2 t ht dv
  have perm : (seeds N ++ pick N L).Perm (L N) := by
    apply (List.perm_ext_iff_of_nodup nd List.nodup_range').mpr
    intro x
    rw [List.mem_append,sp,rg,seeds,Density.mem]
    by_cases h : ∃ t ∈ children N, t ∣ x
    · grind
    · grind
  have z := perm.length_eq
  rw [List.length_append,pick_len] at z
  simpa only [L,List.length_range',subtotal] using z

theorem seeds_telescope {N : Nat} (p : 0 < N) :
    total (fun h => (seeds h).length) N = N/12 := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rw [split _ p,← seeds_split N]
    apply congrArg ((seeds N).length + ·)
    apply Half.congr_sum
    intro t ht
    have a := mem_children.mp ht
    exact ih _ (Nat.div_lt_self p a.2.1) (Nat.div_pos a.1.bound a.1.pos)

theorem seed_outside (m : d ∈ seeds N) {i : Nat} (pi : 0 < i) (hi : i ≤ 12) :
    0 < d*i ∧ d*i ≤ N ∧ d*i ∉ (retained largeBlocks N).flatten := by
  obtain ⟨p,h,out⟩ := Density.mem.mp m
  refine ⟨Nat.mul_pos p pi,Nat.le_trans (Nat.mul_le_mul_left d hi)
    ((Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp h),?_⟩
  intro mem
  obtain ⟨V,hV,inV⟩ := List.mem_flatten.mp mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hV
  obtain ⟨u,hu⟩ := List.mem_filter.mp ha
  obtain ⟨x,_,e⟩ := List.mem_map.mp inV
  exact out a u (((mem_children.mp u).1.rough i pi
    (Nat.le_trans hi (of_decide_eq_true hu))).dvd_of_dvd_mul_right ⟨x,e.symm⟩)

/-- The divisor test for K-dense divisors. No nontrivial divisor t of d
can have every prime factor larger than K*d/t. -/
def DenseDivisors (K d : Nat) : Prop :=
  ∀ t, 1 < t → t ∣ d → (∀ i, 0 < i → t*i ≤ K*d → Nat.Coprime t i) → False

theorem DenseDivisors.one (K : Nat) : DenseDivisors K 1 := by
  intro t ht dv _
  have := Nat.le_of_dvd Nat.zero_lt_one dv
  omega

theorem DenseDivisors.extend (h : DenseDivisors K d) (pd : 0 < d)
    (pb : 0 < b) (hb : b ≤ K*d) : DenseDivisors K (d*b) := by
  intro t pt dv r
  obtain ⟨u,v,ud,vb,rfl⟩ := Nat.dvd_mul.mp dv
  have vu := Nat.le_of_dvd pb vb
  by_cases e : 1 < u
  · apply h u e ud
    intro i p q
    apply (Nat.coprime_mul_iff_left.mp (r i p ?_)).1
    rw [Nat.mul_right_comm,← Nat.mul_assoc K]
    exact Nat.mul_le_mul q vu
  · have := Nat.pos_of_dvd_of_pos ud pd
    rw [show u = 1 by omega,Nat.one_mul] at pt r
    have g := r v (by omega) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) vu)
    unfold Nat.Coprime at g
    rw [Nat.gcd_self] at g
    omega

theorem DenseDivisors.seed (h : DenseDivisors K d) (pd : 0 < d)
    (size : 12*d ≤ N) (room : K*d ≤ N) : d ∈ seeds N := by
  refine Density.mem.mpr ⟨pd,(Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
    (by rwa [Nat.mul_comm]),?_⟩
  intro t ht dv
  have a := mem_children.mp ht
  apply h t a.2.1 dv
  intro i p q
  exact a.1.rough i p ((Nat.le_div_iff_mul_le a.1.pos).mpr
    (by rw [Nat.mul_comm]; exact Nat.le_trans q room))

variable {p : Nat}

/-- Sealing is the only row-dependent test for these prime scales.
The small-divisor condition on d excludes all larger proper ancestors. -/
theorem DenseDivisors.prime_child (h : DenseDivisors K d) (pd : 0 < d)
    (room : K*d ≤ N) (hp : Sieve.Prime p) (b : d*p ≤ N) (small : N/(d*p) < p)
    (rough : ∀ q, 1 < q → q ∣ d → p < q) (closed : Sealed N (d*p)) : Child N (d*p) := by
  have pp := hp.1
  have u := Nat.le_mul_of_pos_left p pd
  refine ⟨⟨by omega,b,?_,closed⟩,by omega,?_⟩
  · intro i pi hi
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · apply Nat.gcd_eq_one_iff.mpr
      intro q hd qi
      have := Nat.le_of_dvd pi qi
      have := Nat.pos_of_dvd_of_pos qi pi
      exact Classical.byContradiction fun ne =>
        Nat.not_lt_of_ge (by omega) (rough q (by omega) hd)
    · apply Nat.gcd_eq_one_iff.mpr
      intro q hq qi
      have := Nat.le_of_dvd pi qi
      exact (hp.2 q hq).resolve_right (by omega)
  · intro t n pt dv
    obtain ⟨a,c,ad,cp,rfl⟩ := Nat.dvd_mul.mp dv
    rcases hp.2 c cp with e|e
    · rw [e,Nat.mul_one] at n pt ⊢
      exact False.elim (h a pt ad fun i pi le => n.rough i pi
        ((Nat.le_div_iff_mul_le n.pos).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans le room)))
    subst c
    obtain ⟨v,hv⟩ := ad
    by_cases one : v = 1
    · simp [hv,one]
    have big := rough v (by have := Nat.pos_of_mul_pos_left (hv ▸ pd : 0 < a*v); omega)
      ⟨a,by rw [Nat.mul_comm];exact hv⟩
    have le : v ≤ N/(a*p) := by
      apply (Nat.le_div_iff_mul_le n.pos).mpr
      rw [← Nat.mul_assoc,Nat.mul_comm v,← hv]; exact b
    have no := (Nat.coprime_mul_iff_left.mp (n.rough p (by omega) (by omega))).2
    unfold Nat.Coprime at no
    rw [Nat.gcd_self] at no
    omega

theorem dense_count (N : Nat) :
    (points (DenseDivisors 12) (N/12)).length ≤ (seeds N).length := by
  apply (Density.nodup _ _).length_le_of_subset
  intro d hd
  obtain ⟨p,l,h⟩ := Density.mem.mp hd
  have b : 12*d ≤ N := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by decide)).mp l
  exact h.seed p b b

private def words (L : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => L.flatMap (fun x => (words L k).map (x :: ·))

private theorem words_len (L : List Nat) (k : Nat) : (words L k).length = L.length^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,List.length_flatMap,Nat.pow_succ',← ih]
    simpa only [List.length_map,Half.sum] using Half.const L (words L k).length

private theorem words_nd {L : List Nat} (nd : L.Nodup) (k : Nat) : (words L k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) ih
    refine List.Pairwise.imp_of_mem ?_ nd
    rintro a b _ _ ne X hx Y hy eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    exact ne (List.cons.inj eq).1

private theorem words_transfer {L R W : List Nat} {k : Nat} (m : W ∈ words L k)
    (h : ∀ x, x ∣ W.prod → x ∈ R) : W ∈ words R k := by
  induction k generalizing W with
  | zero => simpa only [words] using m
  | succ k ih =>
    rw [words] at m ⊢
    obtain ⟨x,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    rw [List.prod_cons] at h
    exact List.mem_flatMap.mpr ⟨x,h x (Nat.dvd_mul_right _ _),
      List.mem_map.mpr ⟨w,ih hw (fun i a => h i (Nat.dvd_trans a (Nat.dvd_mul_left _ _))),rfl⟩⟩

private theorem word_product {M k : Nat} {W : List Nat} (pm : 0 < M)
    (h : DenseDivisors 12 M) (m : W ∈ words (List.range' 1 M) k) :
    0 < M*W.prod ∧ M*W.prod ≤ M^(k+1) ∧ DenseDivisors 12 (M*W.prod) := by
  induction k generalizing W with
  | zero =>
    simp only [words,List.mem_singleton] at m
    simp [m,pm,h]
  | succ k ih =>
    rw [words] at m
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp m
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,q,dense⟩ := ih hw
    have xrg := List.mem_range'_1.mp hx
    have u := Nat.le_mul_of_pos_right M (Nat.pos_of_mul_pos_left p)
    rw [List.prod_cons,← Nat.mul_assoc,Nat.mul_right_comm,Nat.pow_succ M (k+1)]
    exact ⟨Nat.mul_pos p xrg.1,Nat.mul_le_mul q (by omega),dense.extend p xrg.1 (by omega)⟩

private theorem two_pow_dense (b : Nat) : DenseDivisors 12 (2^b) := by
  induction b with
  | zero => exact DenseDivisors.one _
  | succ b ih =>
    have p := Nat.two_pow_pos b
    rw [Nat.pow_succ]
    exact ih.extend p (by decide) (by omega)

private theorem dyadic_scale (k : Nat) (p : 12 ≤ N) :
    ∃ M, 0 < M ∧ DenseDivisors 12 M ∧ 12*M^(k+1) ≤ N ∧ N ≤ (12*2^(k+1))*M^(k+1) := by
  have hi : ∃ b, N < 12*(2^b)^(k+1) := by
    have := Nat.lt_two_pow_self (n := N)
    have : 2^N ≤ (2^N)^(k+1) := Nat.le_self_pow (Nat.succ_ne_zero k) (2^N)
    exact ⟨N,by omega⟩
  obtain ⟨b,h,l⟩ := Divisors.least hi
  cases b with
  | zero => simp at h; omega
  | succ b =>
    refine ⟨2^b,Nat.two_pow_pos _,two_pow_dense _,?_,?_⟩
    · exact Nat.le_of_not_gt fun gt => Nat.not_succ_le_self _ (l b gt)
    · rw [Nat.pow_succ 2 b,Nat.mul_comm (2^b),Nat.mul_pow,← Nat.mul_assoc] at h
      exact Nat.le_of_lt h

/-- At scale M^(k+1) use k factors bounded by M and start the product
at M, a power of two. At most O_k(M) words can give any one product. -/
private theorem product_count {k M C : Nat} (pk : 0 < k) (pm : 0 < M)
    (dense : DenseDivisors 12 M) (low : 12*M^(k+1) ≤ N) (high : N ≤ C*M^(k+1)) :
    let t := k*(k+1)
    M^k ≤ (seeds N).length * (((t^t)^(2^t-2)*C)*M) := by
  intro t
  let L := words (List.range' 1 M) k
  have h : Count (fun w => w ∈ L) ((seeds N).length * (((t^t)^(2^t-2)*C)*M)) := by
    have all : Count (fun d => d ∈ seeds N) (seeds N).length :=
      ⟨_,Nat.le_refl _,fun _ hx => hx⟩
    apply all.index (fun d w => M*w.prod = d)
    · intro w hw
      obtain ⟨p,b,u⟩ := word_product pm dense hw
      have l := Nat.le_trans (Nat.mul_le_mul_left 12 b) low
      exact ⟨_,u.seed p l l,rfl⟩
    intro d hd
    obtain ⟨p,b,_⟩ := Density.mem.mp hd
    obtain ⟨D,s,dv⟩ := Divisors.cover t (Nat.mul_pos pk (Nat.succ_pos _)) d p
    refine ⟨words D k,?_,?_⟩
    · rw [words_len]
      apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp
      rw [← Nat.pow_mul,Nat.mul_pow _ M]
      have le := Nat.le_trans b (Nat.le_trans (Nat.div_le_self _ _) high)
      refine Nat.le_trans s (Nat.le_trans (Nat.mul_le_mul_left _ le) ?_)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero k) _)
    · rintro w ⟨hw,rfl⟩
      exact words_transfer hw (fun x a => dv x (Nat.dvd_trans a (Nat.dvd_mul_left _ _)))
  obtain ⟨W,b,sub⟩ := h
  have le := Nat.le_trans ((words_nd List.nodup_range' k).length_le_of_subset
    (show L ⊆ W from fun _ m => sub _ m)) b
  simpa only [words_len,List.length_range'] using le

/-- Uniform in N, giving a root contribution of every exponent below one.
The coefficient is deliberately crude. -/
theorem seeds_power (q : Nat) : ∃ C : Nat, ∀ N : Nat, 12 ≤ N →
    N^q ≤ C*(seeds N).length^(q+1) := by
  let k := 2*q+1
  let B := 12*2^(k+1)
  let t := k*(k+1)
  let A := (t^t)^(2^t-2)*B
  refine ⟨B^q * A^(q+1),?_⟩
  intro n hn
  obtain ⟨M,p,h,l,u⟩ := dyadic_scale k hn
  have e : M^(2*q) ≤ A*(seeds n).length := by
    apply Nat.le_of_mul_le_mul_right _ p
    rw [← Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm]
    exact product_count (C := B) (k := k) (by unfold k; omega) p h l u
  have a := Nat.pow_le_pow_left u q
  rw [Nat.mul_pow,← Nat.pow_mul,show (k+1)*q = (2*q)*(q+1) by unfold k; grind,
    Nat.pow_mul] at a
  have b := Nat.pow_le_pow_left e (q+1)
  rw [Nat.mul_pow] at b
  rw [Nat.mul_assoc]
  exact Nat.le_trans a (Nat.mul_le_mul_left _ b)

end
end Erdos1206.PrefixTree
