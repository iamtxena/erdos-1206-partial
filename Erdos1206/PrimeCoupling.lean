import Erdos1206.Coupling
import Erdos1206.RootSeeds

/-!
Prime losses inside a closed prefix tree. A term of the full prime
decomposition indexed by d belongs to the root precisely when d is
outside the proper child blocks. No test on the other vertices of
the corresponding smooth set is required.
-/
namespace Erdos1206.PrefixTree.PrimeCoupling
open Half Sieve Density FiniteSlices GlobalDensity GlobalDensity.PrimeLayers Classical
noncomputable section

/-- Primes above a prefix contribute nothing, even before summing over d. -/
theorem beyond {p X : Nat} (gt : X < p) : gap p X = 0 := by
  have le : old p X ≤ full p X := by
    apply PrimeLayers.mono
    intro x h
    obtain ⟨l,u,s⟩ := Density.mem.mp h
    exact Density.mem.mpr ⟨l,u,fun q prime dv => Nat.le_trans (s q prime dv) (Nat.sub_le _ _)⟩
  have z : full p 0 = 0 := by
    obtain ⟨nd,sub,_⟩ := Classical.choose_spec (cubeSidon_maximum (points (LogTickets.SmallFactors p) 0))
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (nd.length_le_of_subset sub) (by simp [points]))
  rw [PrimeLayers.gap,Nat.div_eq_of_lt gt,z,Nat.add_zero,Nat.sub_eq_zero_of_le le]

/-- At height X, d contributes the sum of gaps up to its least prime
factor, inclusive. For d = 1 there is no cutoff other than P. -/
def weight (P X d : Nat) :=
  sum (points (fun p => Prime p ∧ 0 < p) P)
    (fun p => if RoughPart (p-1) d then gap p X else 0)

def charge (P N d : Nat) := weight P (N/d) d

/-- A common prime bound P can be used at every node. -/
theorem all (P N : Nat) (le : N ≤ P) :
    best N + sum (List.range' 1 N) (charge P N) = N := by
  have e := ledger (Nat.zero_le P) N
  rw [at_top le,trivial_cut] at e
  have s : sum (List.range' 1 N) (charge P N) = paid lossAt N 0 P := by
    unfold charge weight
    rw [Half.transpose]
    apply Half.congr_sum
    intro p _
    exact (Half.filter_sum (List.range' 1 N) (RoughPart (p-1)) (fun d => gap p (N/d))).symm
  rw [s]
  exact e

/-- A node scale has no prime that could lower a nonzero cutoff. -/
theorem lift {N t : Nat} (node : Node N t) (P i : Nat) :
    charge P N (t*i) = charge P (N/t) i := by
  unfold charge weight
  rw [Nat.div_div_eq_div_mul]
  apply Half.congr_sum
  intro p _
  by_cases h : N/t < p
  · have le : N/(t*i) ≤ N/t := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_self _ _
    have z := beyond (Nat.lt_of_le_of_lt le h)
    simp [z]
  have iff : RoughPart (p-1) (t*i) ↔ RoughPart (p-1) i := by
    refine ⟨fun a q pr dv => a q pr (Nat.dvd_trans dv (Nat.dvd_mul_left _ _)),?_⟩
    intro a q pr dv
    rcases pr.split dv with qt|qi
    · have lg := pr.1
      apply Nat.lt_of_not_ge
      intro sm
      have := (node.rough q (by omega) (by omega)).symm.eq_one_of_dvd qt
      omega
    exact a q pr qi
  simp only [iff]

def outside (N : Nat) :=
  (List.range' 1 N).filter (fun d => decide (d ∉ (blocks N).flatten))

theorem mem_outside {N d : Nat} :
    d ∈ outside N ↔ 0 < d ∧ d ≤ N ∧ ∀ t ∈ children N, ¬ t ∣ d := by
  rw [outside,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,b⟩,no⟩
    refine ⟨p,by omega,?_⟩
    rintro t ht ⟨i,rfl⟩
    have le := (Nat.le_div_iff_mul_le (mem_children.mp ht).1.pos).mpr
      (show i*t ≤ N by rw [Nat.mul_comm]; omega)
    exact no (List.mem_flatten.mpr ⟨block N t,List.mem_map.mpr ⟨t,ht,rfl⟩,
      List.mem_map.mpr ⟨i,List.mem_range'_1.mpr ⟨Nat.pos_of_mul_pos_left p,by omega⟩,rfl⟩⟩)
  · rintro ⟨p,b,free⟩
    refine ⟨⟨p,by omega⟩,?_⟩
    intro m
    obtain ⟨U,hu,h⟩ := List.mem_flatten.mp m
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact free t ht (Nat.dvd_mul_right _ _)

theorem split (N : Nat) :
    (List.range' 1 N).Perm (outside N ++ (blocks N).flatten) := by
  obtain ⟨nd,sub,_⟩ := union_spec N
  have dis : (outside N ++ (blocks N).flatten).Nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',nd,?_⟩
    rintro x hx _ hy rfl
    exact (of_decide_eq_true (List.mem_filter.mp hx).2) hy
  apply (List.perm_ext_iff_of_nodup List.nodup_range' dis).mpr
  intro x
  rw [List.mem_append,outside,List.mem_filter,decide_eq_true_eq]
  by_cases h : x ∈ (blocks N).flatten
  · simp [h,sub h]
  simp [h]

private theorem sum_blocks (N : Nat) (L : List Nat) (f : Nat → Nat) :
    sum (L.map (block N)).flatten f = sum L (fun t => sum (block N t) f) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    simp only [sum,List.map_cons,List.flatten_cons,List.map_append,List.sum_append,
      List.sum_cons] at *
    rw [ih]

/-- Exact, nonnegative decomposition of the root coupling. -/
theorem exact_loss (N : Nat) :
    loss best N = sum (outside N) (charge N N) := by
  have h := all N N (Nat.le_refl _)
  have e : sum (List.range' 1 N) (charge N N) =
      sum (outside N) (charge N N) + sum (blocks N).flatten (charge N N) := by
    simpa only [sum,List.map_append,List.sum_append] using ((split N).map (charge N N)).sum_nat
  rw [e] at h
  have b : subtotal best N + sum (blocks N).flatten (charge N N) = volume N := by
    rw [blocks,sum_blocks,subtotal,volume,← Half.add]
    apply Half.congr_sum
    intro t ht
    have a : sum (block N t) (charge N N) =
        sum (List.range' 1 (N/t)) (charge N (N/t)) := by
      unfold block sum
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left fun i _ => lift (mem_children.mp ht).1 N i)
    rw [a]
    exact all N _ (Nat.div_le_self _ _)
  have := volume_le N
  rw [loss,separate]
  omega

/-- Optimize separately according to the largest prime of each smooth
integer, with 1 in its own part. Removing p leaves a p-smooth integer. -/
def largest (Y X : Nat) := full 0 X +
  sum (points (fun p => Prime p ∧ 0 < p) Y) (fun p => full p (X/p))

def gain (Y X : Nat) := largest Y X - full Y X

private theorem next (y : Nat) (f : Nat → Nat) :
    sum (points (fun p => Prime p ∧ 0 < p) (y+1)) f =
    sum (points (fun p => Prime p ∧ 0 < p) y) f + if Prime (y+1) then f (y+1) else 0 := by
  unfold sum points
  rw [List.range'_1_concat,List.filter_append,List.map_append,List.sum_append,Nat.add_comm 1]
  by_cases pr : Prime (y+1) <;> simp [pr]

theorem telescope (Y X : Nat) :
    full Y X + sum (points (fun p => Prime p ∧ 0 < p) Y) (fun p => gap p X) =
    largest Y X := by
  unfold largest
  induction Y with
  | zero => rfl
  | succ y ih =>
    rw [next,next]
    by_cases pr : Prime (y+1)
    · simp only [pr,↓reduceIte]
      have h : full (y+1) X + gap (y+1) X = full y X + full (y+1) (X/(y+1)) := exact_gap pr X
      omega
    simp only [pr,↓reduceIte,Nat.add_zero]
    simpa only [full,(RoughSums.unchanged pr).2] using ih

theorem gain_eq (Y X : Nat) :
    gain Y X = sum (points (fun p => Prime p ∧ 0 < p) Y) (fun p => gap p X) := by
  rw [gain,← telescope,Nat.add_sub_cancel_left]

private theorem restrict {L M : List Nat} (nd : L.Nodup) (nm : M.Nodup)
    (sub : L ⊆ M) (f : Nat → Nat) : sum L f ≤ sum M f := by
  have perm : L.Perm (M.filter fun x => decide (x ∈ L)) :=
    (List.perm_ext_iff_of_nodup nd (nm.sublist List.filter_sublist)).mpr
      (by intro x; simp; exact fun h => sub h)
  have e : sum L f = sum M (fun x => if x ∈ L then f x else 0) := by
    rw [← Half.filter_sum]
    exact (perm.map f).sum_nat
  rw [e]
  exact Half.mono fun x _ => by split <;> simp

/-- Each multiplier can use a different cutoff, including its least
prime factor. The smooth sets for different multipliers may overlap. -/
theorem price {N d Y : Nat} (size : Y ≤ N) (rough : RoughPart (Y-1) d) :
    gain Y (N/d) ≤ charge N N d := by
  rw [gain_eq]
  let P := fun p => Prime p ∧ 0 < p
  have sub : points P Y ⊆ points P N := by
    intro x h
    obtain ⟨p,b,r⟩ := Density.mem.mp h
    exact Density.mem.mpr ⟨p,Nat.le_trans b size,r⟩
  refine Nat.le_trans ?_ (restrict (Density.nodup _ _) (Density.nodup _ _) sub _)
  refine Half.mono fun p hp => ?_
  have l := (Density.mem.mp hp).2.1
  have a : RoughPart (p-1) d := fun q pr dv =>
    Nat.lt_of_le_of_lt (Nat.sub_le_sub_right l 1) (rough q pr dv)
  simp only [a,↓reduceIte,Nat.le_refl]

theorem outside_bound {N : Nat} {D : List Nat} (Y : Nat → Nat)
    (nd : D.Nodup) (sub : D ⊆ outside N)
    (cut : ∀ d ∈ D, Y d ≤ N ∧ RoughPart (Y d - 1) d) :
    sum D (fun d => gain (Y d) (N/d)) ≤ loss best N := by
  rw [exact_loss]
  refine Nat.le_trans ?_ (restrict nd (List.Nodup.sublist List.filter_sublist
    List.nodup_range') sub _)
  exact Half.mono fun d hd => price (cut d hd).1 (cut d hd).2

/-- It suffices to find a common divisor for each potential block
scale and one of its coordinates. This is the exact finite floor
test used by the counter, allowing the last incomplete interval. -/
theorem divisor_bound {N : Nat} {D : List Nat} (Y : Nat → Nat)
    (nd : D.Nodup) (ran : ∀ d ∈ D, 0 < d ∧ d ≤ N)
    (no : ∀ d ∈ D, ∀ t, 1 < t → t ∣ d → ∃ q, 1 < q ∧ q ∣ t ∧ t*q ≤ N)
    (cut : ∀ d ∈ D, Y d ≤ N ∧ RoughPart (Y d - 1) d) :
    sum D (fun d => gain (Y d) (N/d)) ≤ loss best N := by
  refine outside_bound Y nd (fun d hd => mem_outside.mpr
    ⟨(ran d hd).1,(ran d hd).2,?_⟩) cut
  intro t ht dv
  have c := mem_children.mp ht
  obtain ⟨q,hq,qt,le⟩ := no d hd t c.2.1 dv
  have := (c.1.rough q (by omega)
    ((Nat.le_div_iff_mul_le c.1.pos).mpr (by rwa [Nat.mul_comm]))).symm.eq_one_of_dvd qt
  omega

theorem dense_bound {N : Nat} {D : List Nat} (Y : Nat → Nat)
    (nd : D.Nodup) (pad : ∀ d ∈ D, 0 < d ∧ d ≤ N ∧ DenseDivisors (N/d) d)
    (cut : ∀ d ∈ D, Y d ≤ N ∧ RoughPart (Y d - 1) d) :
    sum D (fun d => gain (Y d) (N/d)) ≤ loss best N := by
  apply outside_bound Y nd _ cut
  intro d hd
  obtain ⟨p,b,den⟩ := pad d hd
  refine mem_outside.mpr ⟨p,b,?_⟩
  intro t ht dv
  have c := mem_children.mp ht
  apply den t c.2.1 dv
  intro i pi hi
  have a := Nat.le_trans hi (Nat.div_mul_le_self N d)
  exact c.1.rough i pi ((Nat.le_div_iff_mul_le c.1.pos).mpr (by rwa [Nat.mul_comm]))

def rest (N : Nat) := sum ((outside N).filter (fun d => decide (d ≠ 1))) (charge N N)

theorem one {N : Nat} (hn : 0 < N) : loss best N = gain N N + rest N := by
  have m : 1 ∈ outside N := by
    refine mem_outside.mpr ⟨by decide,hn,?_⟩
    intro t ht dv
    exact Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one dv) (mem_children.mp ht).2.1
  have nd : (outside N).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range'
  have perm : (outside N).Perm (1 :: (outside N).filter (fun d => decide (d ≠ 1))) := by
    refine (List.perm_ext_iff_of_nodup nd
      (List.nodup_cons.mpr ⟨by simp,nd.sublist List.filter_sublist⟩)).mpr ?_
    intro x
    by_cases h : x = 1 <;> simp [h,m]
  have eq : charge N N 1 = gain N N := by
    rw [gain_eq,charge,Nat.div_one,weight]
    apply Half.congr_sum
    intro p _
    have a : RoughPart (p-1) 1 := by
      intro q hq dv
      exact False.elim (Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one dv) hq.1)
    simp only [a,↓reduceIte]
  rw [exact_loss,sum,(perm.map (charge N N)).sum_nat,List.map_cons,List.sum_cons,eq]
  rfl

theorem largest_add {N : Nat} (hn : 0 < N) :
    largest N N + rest N = separate best N := by
  have e : full N N = best N := by
    have s : points (LogTickets.SmallFactors N) N = List.range' 1 N := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨p,b⟩ := List.mem_range'_1.mp hx
      exact decide_eq_true (fun _ _ dv => Nat.le_trans (Nat.le_of_dvd p dv) (by omega))
    rw [full,s]
    rfl
  have t := telescope N N
  rw [e,← gain_eq] at t
  have l := one hn
  have b := (best_cap N hn).2
  unfold loss at l
  omega

open LogTickets

theorem full_step (Y X : Nat) :
    full Y X ≤ full Y (X+1) ∧
    full Y (X+1) ≤ full Y X + if SmallFactors Y (X+1) then 1 else 0 := by
  refine ⟨?_,opt_succ _ _⟩
  apply PrimeLayers.mono
  intro x hx
  obtain ⟨p,b,s⟩ := Density.mem.mp hx
  exact Density.mem.mpr ⟨p,by omega,s⟩

private theorem next_largest (Y X : Nat) :
    largest (Y+1) X = largest Y X +
      if Prime (Y+1) then full (Y+1) (X/(Y+1)) else 0 := by
  unfold largest
  rw [next,Nat.add_assoc]

/-- At fixed cutoff, the newly admitted integer can raise only
one of the individual capacities in the largest-prime partition. -/
theorem largest_step (Y X : Nat) :
    largest Y X ≤ largest Y (X+1) ∧
    largest Y (X+1) ≤ largest Y X + if SmallFactors Y (X+1) then 1 else 0 := by
  induction Y with
  | zero =>
    simpa [largest,sum,points] using full_step 0 X
  | succ y ih =>
    rw [next_largest,next_largest y (X+1)]
    have inc : (if SmallFactors y (X+1) then 1 else 0 : Nat) ≤
        if SmallFactors (y+1) (X+1) then 1 else 0 := by
      by_cases m : SmallFactors y (X+1)
      · have m' : SmallFactors (y+1) (X+1) := fun q hq dv => Nat.le_succ_of_le (m q hq dv)
        simp [m,m']
      simp [m]
    by_cases pr : Prime (y+1)
    · simp only [pr,↓reduceIte,Nat.succ_div]
      by_cases dv : y+1 ∣ X+1
      · have no : ¬ SmallFactors y (X+1) :=
          fun m => Nat.not_succ_le_self _ (m (y+1) pr dv)
        have eq : X+1 = (y+1) * (X/(y+1)+1) := by
          have a := Nat.mul_div_cancel' dv
          simpa [Nat.succ_div,dv] using a.symm
        have step := full_step (y+1) (X/(y+1))
        simp only [dv,no,↓reduceIte] at ih ⊢
        by_cases m : SmallFactors (y+1) (X/(y+1)+1)
        · have m' : SmallFactors (y+1) (X+1) := eq.symm ▸
            small_mul (Nat.succ_pos y) (Nat.le_refl _) m
          rw [ite_eq_left m']
          rw [ite_eq_left m] at step
          omega
        rw [ite_eq_right m] at step
        omega
      simp only [dv,↓reduceIte,Nat.add_zero]
      omega
    simp only [pr,↓reduceIte,Nat.add_zero]
    omega

/-- Uniform in the smooth cutoff, in both directions. -/
theorem gain_lipschitz (Y : Nat) {a b : Nat} (h : a ≤ b) :
    gain Y b ≤ gain Y a + (b-a) ∧ gain Y a ≤ gain Y b + (b-a) := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases l : a ≤ b
    · have r := ih l
      have u := largest_step Y b
      have v := full_step Y b
      unfold gain at *
      by_cases m : SmallFactors Y (b+1) <;> simp only [m,↓reduceIte] at u v <;> omega
    simp [show a = b+1 by omega]

theorem gain_mono (X : Nat) {a b : Nat} (h : a ≤ b) : gain a X ≤ gain b X := by
  rw [gain_eq,gain_eq]
  refine restrict (Density.nodup _ _) (Density.nodup _ _) ?_ _
  intro p hp
  obtain ⟨l,u,g⟩ := Density.mem.mp hp
  exact Density.mem.mpr ⟨l,Nat.le_trans u h,g⟩

/-- The height or any prime divisor supplies an upper cutoff. -/
theorem upper {X d Y : Nat} (P : Nat)
    (cut : X ≤ Y ∨ ∃ q, Prime q ∧ q ∣ d ∧ q ≤ Y) :
    PrimeCoupling.weight P X d ≤ gain Y X := by
  by_cases le : P ≤ Y
  · apply Nat.le_trans _ (gain_mono X le)
    rw [gain_eq]
    exact Half.mono fun _ _ => by split <;> simp
  induction P with
  | zero => omega
  | succ p ih =>
    rw [PrimeCoupling.weight,next]
    have z : (if Prime (p+1) then
        (if RoughPart (p+1-1) d then gap (p+1) X else 0) else 0) = 0 := by
      rcases cut with h|⟨q,hq,m,b⟩
      · simp [beyond (show X < p+1 by omega)]
      have no : ¬ RoughPart (p+1-1) d := fun r => by have := r q hq m; omega
      simp only [no,↓reduceIte,ite_self]
    rw [z,Nat.add_zero]
    by_cases h : p ≤ Y
    · apply Nat.le_trans _ (gain_mono X h)
      rw [gain_eq]
      exact Half.mono fun _ _ => by split <;> simp
    exact ih h

/-- Average on a cell of quotient heights. No distribution assumption
on how often the multipliers visit a particular height within I. -/
theorem cell {N Y w : Nat} {I D : List Nat}
    (cut : ∀ d ∈ D, N/d ≤ Y ∨ ∃ q, Prime q ∧ q ∣ d ∧ q ≤ Y)
    (near : ∀ d ∈ D, ∀ h ∈ I, N/d ≤ h+w ∧ h ≤ N/d+w) :
    I.length * sum D (charge N N) ≤
      D.length * (sum I (gain Y) + I.length*w) := by
  rw [← Half.mul,← Half.const D]
  apply Half.mono
  intro d hd
  rw [← Half.const I,← Half.const I w,← Half.add]
  apply Half.mono
  intro h hh
  have b := near d hd h hh
  refine Nat.le_trans (upper N (cut d hd)) ?_
  rcases Nat.le_total (N/d) h with l|l
  · have := (gain_lipschitz Y l).2
    omega
  have := (gain_lipschitz Y l).1
  omega

/-- Expand a weighted stack of cutoffs and pay just the cumulative
coefficient of each prime, as in the final summation of (494). -/
theorem by_prime {P : Nat} (X : Nat) (L : List Nat) (a c : Nat → Nat)
    (bounded : ∀ y ∈ L, y ≤ P)
    (budget : ∀ p, Prime p → p ≤ P → sum L (fun y => if p ≤ y then a y else 0) ≤ c p) :
    sum L (fun y => a y * gain y X) ≤
      sum (points (fun p => Prime p ∧ 0 < p) P) (fun p => c p * gap p X) := by
  let V := points (fun p => Prime p ∧ 0 < p) P
  have eq (y : Nat) (hy : y ∈ L) :
      a y * gain y X = sum V (fun p => (if p ≤ y then a y else 0) * gap p X) := by
    have perm : (points (fun p => Prime p ∧ 0 < p) y).Perm
        (V.filter fun p => decide (p ≤ y)) := by
      refine (List.perm_ext_iff_of_nodup (Density.nodup _ _)
        ((Density.nodup _ _).sublist List.filter_sublist)).mpr ?_
      intro p
      simp only [Density.mem,List.mem_filter,decide_eq_true_eq]
      have := bounded y hy
      grind
    rw [gain_eq,← Half.mul]
    have e := (perm.map (fun p => a y * gap p X)).sum_nat
    rw [show sum (points (fun p => Prime p ∧ 0 < p) y) (fun p => a y * gap p X) =
      sum (V.filter fun p => decide (p ≤ y)) (fun p => a y * gap p X) from e, Half.filter_sum]
    exact Half.congr_sum fun p _ => by split <;> simp
  rw [Half.congr_sum eq,Half.transpose]
  apply Half.mono
  intro p hp
  obtain ⟨_,u,pr,_⟩ := Density.mem.mp hp
  simp only [Nat.mul_comm _ (gap p X),Half.mul]
  exact Nat.mul_le_mul_left _ (budget p pr u)

/-- Only the largest prime of the newly admitted integer can change a
separate capacity. All higher cutoffs see exactly the same increment. -/
theorem largest_increment {X p Y : Nat} (pr : Prime p) (dv : p ∣ X+1)
    (top : SmallFactors p (X+1)) (le : p ≤ Y) :
    largest Y (X+1) + full p (X/p) = largest Y X + full p ((X+1)/p) := by
  induction Y with
  | zero => have := pr.1; omega
  | succ y ih =>
    rw [next_largest,next_largest]
    by_cases e : p = y+1
    · subst p
      have no : ¬SmallFactors y (X+1) :=
        fun h => Nat.not_succ_le_self _ (h _ pr dv)
      have a := largest_step y X
      simp only [no,pr,↓reduceIte] at a ⊢
      omega
    have old := ih (by omega)
    by_cases q : Prime (y+1)
    · have nd : ¬y+1 ∣ X+1 := fun d => by have := top _ q d; omega
      have div : (X+1)/(y+1) = X/(y+1) := by simp [Nat.succ_div,nd]
      rw [div]
      omega
    simp only [q,↓reduceIte,Nat.add_zero,old]

/-- A drop means the joint optimum extends by one while the optimum
in the single affected prime part stays fixed. -/
theorem drop_iff {X p Y : Nat} (pr : Prime p) (dv : p ∣ X+1)
    (top : SmallFactors p (X+1)) (le : p ≤ Y) :
    gain Y (X+1) < gain Y X ↔
      full p ((X+1)/p) = full p (X/p) ∧ full Y (X+1) = full Y X + 1 := by
  have a := largest_increment pr dv top le
  have b := full_step Y X
  have c := (largest_step Y X).1
  have d := telescope Y X
  have e := telescope Y (X+1)
  have sm : SmallFactors Y (X+1) := fun q h m => Nat.le_trans (top q h m) le
  rw [ite_eq_left sm] at b
  unfold gain
  omega

/-- No sieve or closure check is needed for these multipliers. -/
theorem short_outside {d N : Nat} (pd : 0 < d) (sm : d ≤ N/d) : d ∈ outside N := by
  refine mem_outside.mpr ⟨pd,Nat.le_trans sm (Nat.div_le_self _ _),?_⟩
  intro t ht dv
  have node := (mem_children.mp ht).1
  have b := Nat.le_of_dvd pd dv
  have l := Nat.le_trans b (Nat.le_trans sm (Nat.div_le_div_left b node.pos))
  have a := (node.rough t node.pos l).eq_one_of_dvd (Nat.dvd_refl t)
  exact Nat.ne_of_gt (mem_children.mp ht).2.1 a

def short (K N : Nat) :=
  sum (List.range' 1 K) (fun d => if d ≤ N/d then weight (N/d) (N/d) d else 0)

theorem short_le (K N : Nat) : short K N ≤ loss best N := by
  let L := (List.range' 1 K).filter (fun d => decide (d ≤ N/d))
  have sub : L ⊆ outside N := by
    intro d hd
    obtain ⟨m,e⟩ := List.mem_filter.mp hd
    exact short_outside (List.mem_range'_1.mp m).1 (of_decide_eq_true e)
  rw [exact_loss,short,← Half.filter_sum]
  refine Nat.le_trans ?_ (restrict (L := L) (List.Nodup.sublist List.filter_sublist
    List.nodup_range') (List.Nodup.sublist List.filter_sublist List.nodup_range') sub _)
  apply Half.mono
  intro d _
  unfold charge weight
  apply restrict (Density.nodup _ _) (Density.nodup _ _)
  intro p hp
  obtain ⟨lo,hi,r⟩ := Density.mem.mp hp
  exact Density.mem.mpr ⟨lo,Nat.le_trans hi (Nat.div_le_self _ _),r⟩

/-- Discrete integration against the integer potential floor(B/n). -/
def stepWeight (B n : Nat) := B/n - B/(n+1)

theorem interval_weight (B s k : Nat) (ps : 0 < s) :
    sum (List.range' s k) (stepWeight B) = B/s - B/(s+k) := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    rw [List.range'_1_concat,show sum (List.range' s k ++ [s+k]) (stepWeight B) =
      sum (List.range' s k) (stepWeight B) + stepWeight B (s+k) by simp [sum],ih,stepWeight,
      ← Nat.add_assoc]
    have h := Nat.div_le_div_left (a := B) (Nat.le_add_right s k) ps
    have e := Nat.div_le_div_left (a := B) (Nat.le_succ (s+k)) (by omega)
    simp only [Nat.succ_eq_add_one] at e
    omega

private theorem bucket_weight {d h M : Nat} (pd : 0 < d) (ph : 0 < h)
    (b : (h+1)*d ≤ M+1) (B : Nat) :
    sum ((List.range' 1 M).filter fun n => decide (n/d = h)) (stepWeight B) =
      B/(h*d) - B/((h+1)*d) := by
  have pos := Nat.mul_pos ph pd
  have perm : ((List.range' 1 M).filter fun n => decide (n/d = h)).Perm
      (List.range' (h*d) d) := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
      List.nodup_range') List.nodup_range').mpr
    intro n
    simp only [List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
    rw [Nat.succ_mul] at b
    constructor
    · rintro ⟨_,e⟩
      have lo := Nat.div_mul_le_self n d
      have hi := Nat.lt_mul_div_succ n pd
      rw [e] at lo
      rw [e,Nat.mul_comm,Nat.succ_mul] at hi
      omega
    intro e
    exact ⟨by omega,Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)⟩
  have eq := (perm.map (stepWeight B)).sum_nat
  change sum _ _ = sum _ _ at eq
  rw [eq,interval_weight B _ _ pos,Nat.succ_mul]

theorem at_most_one {L : List Nat} (nd : L.Nodup) (x : Nat) (g : Nat → Nat) :
    sum L (fun h => if x = h then g h else 0) ≤ g x := by
  rw [← Half.filter_sum]
  have sub : L.filter (fun h => decide (x = h)) ⊆ [x] := by
    intro h m
    exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp m).2).symm
  simpa [sum] using restrict (nd.sublist List.filter_sublist) (by simp) sub g

/-- Lower bound by complete quotient intervals. For B divisible by all
positive integers through M+1 the right-hand weight is B/(n(n+1)),
and the left-hand weight is B/(d h(h+1)). -/
theorem weighted_short {L : List Nat} {K M : Nat} (nd : L.Nodup)
    (ran : ∀ h ∈ L, 0 < h ∧ (h+1)*h ≤ M+1) (B : Nat) :
    sum L (fun h => sum (List.range' 1 K) (fun d =>
      if d ≤ h then (B/(h*d) - B/((h+1)*d)) * weight h h d else 0)) ≤
    sum (List.range' 1 M) (fun n => stepWeight B n * short K n) := by
  let g (d h : Nat) := if d ≤ h then weight h h d else 0
  let I := List.range' 1 M
  have pair (d : Nat) (pd : 0 < d) (h : Nat) (hh : h ∈ L) :
      (if d ≤ h then (B/(h*d) - B/((h+1)*d)) * weight h h d else 0) =
      sum I (fun n => stepWeight B n * (if n/d = h then g d h else 0)) := by
    have eq : sum I (fun n => stepWeight B n * (if n/d = h then g d h else 0)) =
        g d h * sum (I.filter fun n => decide (n/d = h)) (stepWeight B) := by
      rw [Half.filter_sum,← Half.mul]
      apply Half.congr_sum
      intro n _
      split <;> simp [Nat.mul_comm]
    rw [eq]
    by_cases sm : d ≤ h
    · have r := ran h hh
      rw [bucket_weight pd r.1 (Nat.le_trans (Nat.mul_le_mul_left _ sm) r.2)]
      simp [g,sm,Nat.mul_comm]
    simp [g,sm]
  rw [Half.transpose]
  simp only [short,← Half.mul]
  rw [Half.transpose I (List.range' 1 K)]
  apply Half.mono
  intro d hd
  rw [Half.congr_sum (pair d (List.mem_range'_1.mp hd).1),Half.transpose]
  apply Half.mono
  intro n _
  rw [Half.mul]
  exact Nat.mul_le_mul_left _ (at_most_one nd (n/d) (g d))

end
end Erdos1206.PrefixTree.PrimeCoupling
