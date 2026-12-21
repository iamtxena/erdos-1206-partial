import Erdos1206.TicketWindow

/-!
Prime multipliers q ≤ h carry the full loss up to prime q from height h
to every N with N/q = h.  The contributions add after reoptimization.
We allow arbitrary weights on the target prefixes and an arbitrary
prime cutoff at each source.  All weights may be cleared of denominators.
-/
namespace Erdos1206.PrefixTree.PrimeCoupling
open Half Sieve Density FiniteSlices GlobalDensity GlobalDensity.PrimeLayers Classical
noncomputable section

variable {N h q M K : Nat}

/-- A child test using just one division. Here q is the least prime of q*r.
A proper divisor containing q violates roughness unless it divides r. -/
theorem child_iff_remove {r : Nat} (pr : Prime q)
    (least : ∀ p, Prime p → p ∣ r → q ≤ p) :
    Child N (q*r) ↔ Node N (q*r) ∧ r ∈ outside N := by
  have pq := Nat.lt_trans Nat.zero_lt_one pr.1
  constructor
  · intro c
    have pos := Nat.pos_of_mul_pos_left c.1.pos
    have lt : r < q*r := by simpa using Nat.mul_lt_mul_of_pos_right pr.1 pos
    refine ⟨c.1,mem_outside.mpr ⟨pos,Nat.le_trans (Nat.le_of_lt lt) c.1.bound,?_⟩⟩
    intro t ht dv
    have a := mem_children.mp ht
    have le := c.2.2 t a.1 a.2.1 (Nat.dvd_trans dv (Nat.dvd_mul_left _ _))
    exact Nat.not_lt_of_ge (Nat.le_trans le (Nat.le_of_dvd pos dv)) lt
  rintro ⟨node,m⟩
  have pos := (mem_outside.mp m).1
  refine ⟨node,Nat.lt_of_lt_of_le pr.1 (Nat.le_mul_of_pos_right _ pos),?_⟩
  rintro t ht pt ⟨i,hi⟩
  by_cases e : i = 1
  · rw [e,Nat.mul_one] at hi
    exact Nat.le_of_eq hi
  have pi := Nat.pos_of_mul_pos_left (show 0 < t*i by rw [← hi]; exact node.pos)
  obtain ⟨p,hp,dv⟩ := Representative.factor (show 1 < i by omega)
  have le : q ≤ p := by
    rcases hp.split (show p ∣ q*r by rw [hi]; exact Nat.dvd_trans dv (Nat.dvd_mul_left _ _)) with a|a
    · have := hp.1
      have := pr.2 p a
      omega
    exact least p hp a
  have small : q ≤ N/t := Nat.le_trans le (Nat.le_trans (Nat.le_of_dvd pi dv)
    ((Nat.le_div_iff_mul_le ht.pos).mpr (by rw [Nat.mul_comm,← hi]; exact node.bound)))
  have d : t ∣ r := (ht.rough q pq small).dvd_of_dvd_mul_left ⟨i,hi⟩
  obtain ⟨u,hu,ut⟩ := ht.parent_child pt
  exact False.elim ((mem_outside.mp m).2.2 _ (mem_children.mpr hu) (Nat.dvd_trans ut d))

theorem gap_capacity (q h : Nat) :
    gap q h ≤ best (h/q) ∧ best (h/q) ≤ h/q := by
  have prev : old q h ≤ full q h := by
    apply PrimeLayers.mono
    intro x hx
    obtain ⟨l,u,g⟩ := Density.mem.mp hx
    exact Density.mem.mpr ⟨l,u,fun p hp d => Nat.le_trans (g p hp d) (Nat.sub_le _ _)⟩
  have le : full q (h/q) ≤ best (h/q) := PrimeLayers.mono List.filter_sublist.subset
  obtain ⟨nd,sub,_⟩ := Classical.choose_spec (cubeSidon_maximum (List.range' 1 (h/q)))
  have cap : best (h/q) ≤ h/q := by
    simpa only [best, opt, List.length_range'] using nd.length_le_of_subset sub
  unfold PrimeLayers.gap
  omega

def primeList (K : Nat) := points (fun p => Prime p ∧ 0 < p) K

private theorem next_sum (k : Nat) (f : Nat → Nat) :
    sum (primeList (k+1)) f =
      sum (primeList k) f + if Prime (k+1) then f (k+1) else 0 := by
  unfold primeList sum points
  rw [List.range'_1_concat,List.filter_append,List.map_append,List.sum_append,Nat.add_comm 1]
  by_cases pr : Prime (k+1) <;> simp [pr]

/-- Every surviving prime q is a different nonunit multiplier. -/
theorem prime_rest (N K : Nat) :
    sum (primeList K) (fun q => if q ≤ N/q then gain q (N/q) else 0) ≤ rest N := by
  by_cases z : N = 0
  · subst N
    have e : sum (primeList K) (fun q => if q ≤ 0/q then gain q (0/q) else 0) =
        sum (primeList K) (fun _ => 0) := by
      apply Half.congr_sum
      intro q hq
      have := (Density.mem.mp hq).1
      simp [show ¬ q ≤ 0 by omega]
    rw [e,Half.const,Nat.mul_zero]
    exact Nat.zero_le _
  let D := (primeList K).filter (fun q => decide (q ≤ N/q))
  have sub : D ⊆ outside N := by
    intro q hv
    obtain ⟨l,b⟩ := List.mem_filter.mp hv
    exact short_outside (Density.mem.mp l).1 (of_decide_eq_true b)
  have oneM : 1 ∈ outside N := short_outside (by decide) (by rw [Nat.div_one]; omega)
  have nd : (1::D).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,(Density.nodup _ _).sublist List.filter_sublist⟩
    intro a
    exact Nat.lt_irrefl 1 (Density.mem.mp (List.mem_filter.mp a).1).2.2.1.1
  let Y := fun q => if q = 1 then N else q
  have cut : ∀ q ∈ 1::D, Y q ≤ N ∧ RoughPart (Y q - 1) q := by
    intro q a
    rcases List.mem_cons.mp a with e|a
    · subst q
      refine ⟨by simp [Y],fun p hp d => ?_⟩
      exact False.elim (Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one d) hp.1)
    have pr := (Density.mem.mp (List.mem_filter.mp a).1).2.2.1
    have gt := pr.1
    rw [show Y q = q by simp [Y,show q ≠ 1 by omega]]
    refine ⟨(mem_outside.mp (sub a)).2.1,fun p hp d => ?_⟩
    have := pr.2 p d
    have := hp.1
    omega
  have pay := outside_bound Y nd (List.cons_subset.mpr ⟨oneM,sub⟩) cut
  have e : sum D (fun q => gain (Y q) (N/q)) = sum D (fun q => gain q (N/q)) := by
    apply Half.congr_sum
    intro q hq
    have := (Density.mem.mp (List.mem_filter.mp hq).1).2.2.1.1
    simp [Y,show q ≠ 1 by omega]
  rw [one (by omega)] at pay
  change gain (Y 1) (N/1) + sum D (fun q => gain (Y q) (N/q)) ≤ _ at pay
  rw [e,Nat.div_one,show Y 1 = N by simp [Y]] at pay
  rw [← Half.filter_sum]
  exact Nat.le_of_add_le_add_left pay

/-- The factor 2 accounts for the two possible orders of a pair of primes. -/
theorem triangle (k h : Nat) :
    gain k h ^ 2 + sum (primeList k) (fun q => gap q h ^ 2) =
      2 * sum (primeList k) (fun q => gap q h * gain q h) := by
  induction k with
  | zero => rw [gain_eq]; simp [primeList,points,sum]
  | succ k ih =>
    have e : gain (k+1) h = gain k h + if Prime (k+1) then gap (k+1) h else 0 := by
      rw [gain_eq,gain_eq]
      exact next_sum k _
    rw [next_sum,next_sum,e]
    by_cases p : Prime (k+1)
    · simp only [p,↓reduceIte]
      grind
    simp [p,ih]

/-- Total target weight for one quotient interval, with arbitrary truncation. -/
def intervalMass (w : Nat → Nat) (M h q : Nat) :=
  sum (List.range' 1 M) (fun n => if n/q = h then w n else 0)

def source (z : Nat → Nat) (h q : Nat) := if q ≤ z h then gain q h else 0

theorem transfer {L : List Nat} (nd : L.Nodup) (z : Nat → Nat)
    (small : ∀ h ∈ L, z h ≤ h) (w : Nat → Nat) (M K : Nat) :
    sum L (fun h => sum (primeList K) (fun q => intervalMass w M h q * source z h q)) ≤
      sum (List.range' 1 M) (fun n => w n * rest n) := by
  have expand (h q : Nat) : intervalMass w M h q * source z h q =
      sum (List.range' 1 M) (fun n => w n * (if n/q = h then source z h q else 0)) := by
    rw [Nat.mul_comm,intervalMass,← Half.mul]
    apply Half.congr_sum
    intro n _
    split <;> simp [Nat.mul_comm]
  simp only [expand]
  rw [Half.transpose]
  simp only [Half.transpose L (List.range' 1 M)]
  rw [Half.transpose]
  apply Half.mono
  intro n _
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (prime_rest n K))
  rw [← Half.mul]
  apply Half.mono
  intro q _
  rw [Half.mul]
  apply Nat.mul_le_mul_left
  let g := fun h => if q ≤ h then gain q h else 0
  refine Nat.le_trans ?_ (at_most_one nd (n/q) g)
  apply Half.mono
  intro h hh
  have := small h hh
  unfold g source
  split
  · split
    · rw [ite_eq_left (by omega)]
      exact Nat.le_refl _
    exact Nat.zero_le _
  exact Nat.le_refl _

private theorem cut_primes (h k : Nat) (le : k ≤ K) (f : Nat → Nat) :
    sum (primeList k) (fun q => f q * gain q h) =
      sum (primeList K) (fun q => f q * (if q ≤ k then gain q h else 0)) := by
  have perm : (primeList k).Perm ((primeList K).filter (fun q => decide (q ≤ k))) := by
    refine (List.perm_ext_iff_of_nodup (Density.nodup _ _)
      ((Density.nodup _ _).sublist List.filter_sublist)).mpr ?_
    intro q
    simp only [List.mem_filter,decide_eq_true_eq,Density.mem]
    grind
  have e := (perm.map (fun q => f q * gain q h)).sum_nat
  change sum _ _ = sum _ _ at e
  rw [e,Half.filter_sum]
  apply Half.congr_sum
  intro q _
  split <;> simp

/-- Cleared quadratic bound, retaining the positive diagonal. The cap only
needs to be checked at q ≤ z h. It suffices to replace gap q h by best (h/q).
For complete intervals and w(n)=B/(n(n+1)), intervalMass is B/(q h(h+1)). -/
theorem square_transfer {L : List Nat} (nd : L.Nodup) (z : Nat → Nat)
    (small : ∀ h ∈ L, z h ≤ h ∧ z h ≤ K) (w b : Nat → Nat) (a : Nat)
    (cap : ∀ h ∈ L, ∀ q, Prime q → q ≤ z h → b h * gap q h ≤ a * intervalMass w M h q) :
    sum L (fun h => b h * (gain (z h) h ^ 2 +
      sum (primeList (z h)) (fun q => gap q h ^ 2))) ≤
      2 * a * sum (List.range' 1 M) (fun n => w n * rest n) := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left (2*a)
    (transfer nd z (fun h hh => (small h hh).1) w M K))
  rw [← Half.mul]
  apply Half.mono
  intro h hh
  rw [triangle,show sum (primeList K) (fun q => intervalMass w M h q * source z h q) =
      sum (primeList (z h)) (fun q => intervalMass w M h q * gain q h)
      from (cut_primes h (z h) (small h hh).2 (intervalMass w M h)).symm,
    ← Nat.mul_assoc,← Half.mul,← Half.mul]
  apply Half.mono
  intro q hq
  obtain ⟨_,u,pr,_⟩ := Density.mem.mp hq
  calc
    _ = 2 * (b h * gap q h) * gain q h := by ac_rfl
    _ ≤ 2 * (a * intervalMass w M h q) * gain q h := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (cap h hh q pr u))
    _ = _ := by ac_rfl

theorem intervalMass_step {B : Nat} (ph : 0 < h) (pq : 0 < q) (le : (h+1)*q ≤ M+1) :
    intervalMass (stepWeight B) M h q = B/(h*q) - B/((h+1)*q) := by
  rw [intervalMass,← Half.filter_sum]
  have eq : ((List.range' 1 M).filter fun n => decide (n/q = h)).Perm
      (List.range' (h*q) q) := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist
      List.nodup_range') List.nodup_range').mpr ?_
    intro n
    simp only [List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
    have := Nat.mul_pos ph pq
    rw [Nat.succ_mul] at le
    constructor
    · rintro ⟨_,e⟩
      have lo := Nat.div_mul_le_self n q
      have hi := Nat.lt_mul_div_succ n pq
      rw [e] at lo
      rw [e,Nat.mul_comm,Nat.succ_mul] at hi
      omega
    intro e
    exact ⟨by omega,Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)⟩
  rw [show sum _ _ = sum _ _ from (eq.map (stepWeight B)).sum_nat,interval_weight B _ _
    (Nat.mul_pos ph pq),Nat.succ_mul]

/-- For step weights only the left endpoint needs exact divisibility. -/
theorem step_cap {B : Nat} (ph : 0 < h) (pq : 0 < q)
    (le : (h+1)*q ≤ M+1) (dv : h*q ∣ B) :
    B/(h*h*(h+1)) * gap q h ≤ intervalMass (stepWeight B) M h q := by
  rw [intervalMass_step ph pq le]
  let b := B/(h*h*(h+1))
  let D := h*(h+1)*q
  have pos : 0 < D := Nat.mul_pos (Nat.mul_pos ph (Nat.succ_pos _)) pq
  have left : b * gap q h * D ≤ B := by
    have cap := gap_capacity q h
    have g : gap q h * q ≤ h := Nat.le_trans
      (Nat.mul_le_mul_right q (Nat.le_trans cap.1 cap.2)) (Nat.div_mul_le_self _ _)
    calc
      _ = b * ((gap q h * q) * h * (h+1)) := by unfold D; ac_rfl
      _ ≤ b * (h*h*(h+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ g))
      _ ≤ B := Nat.div_mul_le_self _ _
  have top : B/(h*q) * D = B * (h+1) := by
    unfold D
    rw [Nat.mul_right_comm h,← Nat.mul_assoc,Nat.div_mul_cancel dv]
  have low : B/((h+1)*q) * D ≤ B*h := by
    rw [show D = (h+1)*q*h by unfold D; ac_rfl,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.sub_mul,top,Nat.mul_succ B h]
  exact Nat.le_trans left (by omega)

/-- A finite inequality for the actual optimized losses. If B is a common
multiple through M+1 and h²(h+1) divides B on L, division by B gives
Σ (W(h)² + Σ G_q(h)²)/(h²(h+1)) ≤ 2 Σ R(n)/(n(n+1)). -/
theorem square_rest {L : List Nat} (nd : L.Nodup)
    (ran : ∀ h ∈ L, 0 < h ∧ (h+1)*h ≤ M+1) (B : Nat)
    (dv : ∀ i, 0 < i → i ≤ M+1 → i ∣ B) :
    sum L (fun h => B/(h*h*(h+1)) * (gain h h ^ 2 +
      sum (primeList h) (fun q => gap q h ^ 2))) ≤
      2 * sum (List.range' 1 M) (fun n => stepWeight B n * rest n) := by
  have cut (h) (hh : h ∈ L) : h ≤ h ∧ h ≤ M+1 := by
    exact ⟨Nat.le_refl _,Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (ran h hh).2⟩
  refine square_transfer nd (fun h => h) cut (stepWeight B)
    (fun h => B/(h*h*(h+1))) 1 ?_
  intro h hh q hp qh
  have pq := Nat.lt_trans Nat.zero_lt_one hp.1
  have le := Nat.le_trans (Nat.mul_le_mul_left (h+1) qh) (ran h hh).2
  rw [Nat.one_mul]
  exact step_cap (ran h hh).1 pq le (dv _ (Nat.mul_pos (ran h hh).1 pq)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ h)) le))

end
end Erdos1206.PrefixTree.PrimeCoupling
