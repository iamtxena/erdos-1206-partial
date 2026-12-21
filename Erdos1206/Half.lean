import Erdos1206.Exposure

/-!
A fixed-size restriction, at any sampling fraction between 1/3 and 2/3.
All sums are counts with the common denominator (2^N)!.
-/
namespace Erdos1206.Half
noncomputable section
open Classical Partition Swap

variable {α β : Type}

def sum (L : List α) (f : α → Nat) := (L.map f).sum

theorem mono {L : List α} {f g : α → Nat} (h : ∀ a ∈ L, f a ≤ g a) :
    sum L f ≤ sum L g := sum_le_map h

theorem congr_sum {L : List α} {f g : α → Nat} (h : ∀ a ∈ L, f a = g a) :
    sum L f = sum L g := congrArg List.sum (List.map_congr_left h)

theorem add (L : List α) (f g : α → Nat) :
    sum L (fun x => f x + g x) = sum L f + sum L g := sum_add _ _ _

theorem mul (L : List α) (a : Nat) (f : α → Nat) :
    sum L (fun x => a * f x) = a * sum L f := by
  induction L <;> simp_all [sum,Nat.mul_add]

theorem const (L : List α) (a : Nat) : sum L (fun _ => a) = L.length * a := by
  induction L <;> simp_all [sum,Nat.succ_mul,Nat.add_comm]

theorem transpose (L : List α) (M : List β) (f : α → β → Nat) :
    sum L (fun x => sum M (f x)) = sum M (fun y => sum L fun x => f x y) := by
  induction L with
  | nil => simp [sum,sum_zero]
  | cons x L ih =>
    simp only [sum,List.map_cons,List.sum_cons] at *
    rw [ih,sum_add]

theorem filter_sum (L : List α) (p : α → Prop) [DecidablePred p] (f : α → Nat) :
    sum (L.filter fun x => decide (p x)) f = sum L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih => by_cases h : p x <;> simp_all [sum]

theorem sum_total (L : List β) (V : List α) (f : β → List α → Nat) :
    sum L (fun x => total V (f x)) = total V (fun A => sum L fun x => f x A) := by
  induction L with
  | nil =>
    simp only [sum,List.map_nil,List.sum_nil]
    induction V with
    | nil => rfl
    | cons x V ih => simp only [total,← ih,Nat.add_zero]
  | cons x L ih =>
    simp only [sum,List.map_cons,List.sum_cons] at *
    rw [ih,total_add]

variable {V A S : List α} {x : α} {F : List (List α)} {j L : Nat}

theorem sublist_sets (h : S ∈ sets V) : S.Sublist V := by
  induction V generalizing S with
  | nil => simp [sets] at h; simp [h]
  | cons x V ih =>
    rw [sets] at h
    rcases List.mem_append.mp h with h|h
    · exact (ih h).cons _
    obtain ⟨T,ht,rfl⟩ := List.mem_map.mp h
    exact (ih ht).cons_cons _

private theorem eq_total {f g : List α → Nat} (V : List α)
    (h : ∀ A : List α, A.Sublist V → f A = g A) : total V f = total V g :=
  Nat.le_antisymm (total_le _ (fun A a => Nat.le_of_eq (h A a)))
    (total_le _ (fun A a => Nat.le_of_eq (h A a).symm))

theorem restrict_total (nd : V.Nodup) (hs : S.Sublist V) (f : List α → Nat) :
    total S f = total V (fun A => if A ⊆ S then f A else 0) := by
  induction hs generalizing f with
  | slnil => simp [total]
  | @cons T U y s ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp nd
    rw [total,ih n]
    have z : total U (fun A => if y::A ⊆ T then f (y::A) else 0) = 0 := by
      have hy : y ∉ T := fun h => out (s.subset h)
      simp only [List.cons_subset,hy,false_and,↓reduceIte]
      clear ih out n s
      induction U <;> simp_all [total]
    rw [z,Nat.add_zero]
  | @cons_cons T U y s ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp nd
    rw [total,total,ih n,ih n (fun A => f (y::A))]
    congr 1 <;> apply eq_total <;> intro A a <;>
      have e : A ⊆ y::T ↔ A ⊆ T := ⟨fun h z hz => (List.mem_cons.mp (h hz)).resolve_left
        (fun eq => out (eq ▸ a.subset hz)),List.subset_cons_of_subset _⟩ <;>
      simp only [List.cons_subset,List.mem_cons_self,true_and,e]

def slices (V : List α) (j : Nat) := slice V j [] []
def cost (V : List α) (F : List (List α)) (S : List α) :=
  denominator V.length / Z 1 1 S F

theorem sum_cost (V : List α) (F : List (List α)) (j : Nat) (R B : List α) :
    weight V F j R B = sum (slices V j) (fun S =>
      if R ⊆ S ∧ Away B S then cost V F S else 0) := by
  have eq : slice V j R B =
      (slices V j).filter (fun S => decide (R ⊆ S ∧ Away B S)) := by
    unfold slices slice
    rw [List.filter_filter]
    congr 1; funext S; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Away,List.not_mem_nil,List.nil_subset]
    grind
  unfold weight
  rw [eq]
  exact filter_sum (slices V j) (fun S => R ⊆ S ∧ Away B S) (cost V F)

/-- All full nonsingleton minimal remainders at x, with x removed. -/
def tails (V : List α) (F : List (List α)) (x : α) (A : List α) :=
  (sets V).filter fun T => decide (x ∉ T ∧ T ≠ [] ∧ Residual F (x::T) A)

theorem mem_tails {T : List α} :
    T ∈ tails V F x A ↔ T ∈ sets V ∧ x ∉ T ∧ T ≠ [] ∧ Residual F (x::T) A := by
  simp [tails]

def deg (V : List α) (F : List (List α)) (x : α) (A S : List α) :=
  ((tails V F x A).filter fun T => decide (T ⊆ S)).length

theorem tail_pay (nd : V.Nodup) (ok : free F []) (four : ∀ f ∈ F, f.length ≤ 4)
    (na : A.Nodup) (ax : x ∉ A) (jj : j ≤ V.length)
    (room : 2*V.length ≤ 48 * (j - (A.length+3))) :
    (tails V F x A).length * weight V F j (x::A) [] ≤
      48^3 * sum (slices V j) (fun S =>
        if x::A ⊆ S then cost V F S * deg V F x A S else 0) := by
  let D := tails V F x A
  let r := x::A
  have nr : r.Nodup := List.nodup_cons.mpr ⟨ax,na⟩
  have step (T) (h : T ∈ D) :
      weight V F j r [] ≤ 48^3 * (sum (slices V j) fun S =>
        if r ⊆ S then (if T ⊆ S then cost V F S else 0) else 0) := by
    obtain ⟨m,out,_,res⟩ := mem_tails.mp h
    obtain ⟨nt,sub⟩ := sets_valid nd m
    have sz := critical_size F four ((residual_iff F out A).mp res).2 nt out
    have away : Away T r := fun z hz u =>
      res.1 z (.tail _ hz) ((List.mem_cons.mp u).resolve_left (fun e => out (e ▸ hz)))
    have q := force_in nd ok nr nt sub away jj (k := 48)
      (Nat.le_trans room (Nat.mul_le_mul_left _ (by simp [r]; omega)))
    refine Nat.le_trans q (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) sz) ?_)
    rw [sum_cost]
    apply mono
    intro S _
    simp only [List.append_subset]
    by_cases h : r ⊆ S <;> simp [h,Away]
  have h := mono step
  rw [const,mul,transpose] at h
  refine Nat.le_trans h (Nat.mul_le_mul_left _ (mono ?_))
  intro S _
  by_cases yes : r ⊆ S
  · have eq : sum D (fun T => if T ⊆ S then cost V F S else 0) =
        deg V F x A S * cost V F S := by
      rw [← filter_sum D (fun T => T ⊆ S) (fun _ => cost V F S), const]
      rfl
    change sum D (fun T => if r ⊆ S then _ else _) ≤ (if r ⊆ S then _ else _)
    simp only [yes,↓reduceIte,eq,Nat.mul_comm]
    exact Nat.le_refl _
  · unfold r at yes
    simp [r,yes,sum,sum_zero]

theorem isolate_pay (nd : V.Nodup) (ok : free F []) (na : A.Nodup) (ax : x ∉ A)
    (fr : free F (x::A)) (small : (tails V F x A).length ≤ L)
    (room : 2*V.length ≤ 12 * (V.length - j + 1 - L)) :
    weight V F j (x::A) [] ≤ 12^L * sum (slices V j) (fun S =>
      if x::A ⊆ S ∧ Isolated S F x A then cost V F S else 0) := by
  let D := tails V F x A
  let B := D.filterMap List.head?
  have spec (y) (hy : y ∈ B) : y ∈ V ∧ y ∉ x::A := by
    obtain ⟨T,ht,e⟩ := List.mem_filterMap.mp hy
    obtain ⟨m,out,_,res⟩ := mem_tails.mp ht
    have yt := List.mem_of_mem_head? (show y ∈ T.head? from e)
    exact ⟨(sets_valid nd m).2 yt, fun h => res.1 y (.tail _ yt)
      ((List.mem_cons.mp h).resolve_left (fun eq => out (eq ▸ yt)))⟩
  have sub : B ⊆ V := fun y hy => (spec y hy).1
  obtain ⟨C,hc,cb,bc⟩ := sets_cover V B sub
  obtain ⟨nc,cv⟩ := sets_valid nd hc
  have le : C.length ≤ L := Nat.le_trans (nc.length_le_of_subset cb)
    (Nat.le_trans (List.length_filterMap_le _ D) small)
  have ex := force_out nd ok (List.nodup_cons.mpr ⟨ax,na⟩) nc cv
    (fun z hz => (spec z (cb hz)).2) (j := j) (k := 12)
    (Nat.le_trans room (Nat.mul_le_mul_left _ (by omega)))
  refine Nat.le_trans ex (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) ?_)
  rw [sum_cost]
  apply mono
  intro S hs
  split
  · rename_i h
    obtain ⟨s,a⟩ := h
    have iso : Isolated S F x A := by
      refine ⟨ax,fr,fun T st out ne res => ?_⟩
      have sv := (sets_valid nd (mem_slice.mp hs).1).2
      obtain ⟨U,hu,ut,tu⟩ := sets_cover V T (List.Subset.trans st sv)
      have nu : U ≠ [] := by rintro rfl; simp at tu; contradiction
      have m := List.cons_subset_cons x ut
      have n := List.cons_subset_cons x tu
      have ext {U W : List α} (e : U ⊆ W) : U ++ A ⊆ W ++ A :=
        List.append_subset.mpr ⟨List.Subset.trans e (List.subset_append_left _ _),
          List.subset_append_right _ _⟩
      have u : U ∈ D := mem_tails.mpr ⟨hu,fun h => out (ut h),nu,
        fun z hz => res.1 z (m hz),fun yes => res.2.1 (free_down F (ext n) yes),
        fun f hf sub => List.Subset.trans m (res.2.2 f hf (List.Subset.trans sub (ext m)))⟩
      cases U with
      | nil => contradiction
      | cons y U => exact a y (bc (List.mem_filterMap.mpr ⟨_,u,rfl⟩)) (st (ut (.head _)))
    simp only [s,iso,and_self,↓reduceIte,Nat.le_refl]
  · exact Nat.zero_le _

/-- On each fixed S, restrict the list of full tails to S, then
apply the per-root switching theorem. -/
theorem deg_total (nd : V.Nodup) (four : ∀ f ∈ F, f.length ≤ 4) (s : S.Sublist V) (x : α) :
    total S (fun A => deg V F x A S) ≤ 7 * Z 1 1 S F := by
  let U := (sets V).filter fun T => decide (x ∉ T ∧ T ≠ [] ∧ T ⊆ S)
  have valid (T) (h : T ∈ U) : T.Nodup ∧ T ⊆ S ∧ x ∉ T ∧ T ≠ [] := by
    obtain ⟨m,b⟩ := List.mem_filter.mp h
    obtain ⟨u,v,w⟩ := of_decide_eq_true b
    exact ⟨(sets_valid nd m).1,w,u,v⟩
  have le := degree F (s.nodup nd) four x U valid ((sets_diff nd).filter _)
  have eq (A) : deg V F x A S =
      sum U (fun T => if Residual F (x::T) A then 1 else 0) := by
    rw [← filter_sum U (fun T => Residual F (x::T) A) (fun _ => 1), const,Nat.mul_one]
    unfold U deg tails
    rw [List.filter_filter,List.filter_filter]
    congr 2; funext T; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]; grind
  simp only [eq]
  rw [← sum_total U S (fun T => fun A => if Residual F (x::T) A then 1 else 0)]
  simp only [total_event]
  exact Nat.le_trans le (Nat.mul_le_mul_left _ (mass_mono _ _ S (fun _ h => h.1)))

/-- Truncating at 3j/4 keeps at least one third of all live incidences,
even for each fixed S and x, because the live event is decreasing. -/
def Live (F : List (List α)) (x : α) (A : List α) :=
  x ∉ A ∧ free F (x::A)

def Short (F : List (List α)) (x : α) (j : Nat) (A : List α) :=
  Live F x A ∧ 4*A.length ≤ 3*j

private theorem mean_down (V : List α) (g : Event α) (d : Down g) :
    2 * total V (fun A => if g A then A.length else 0) ≤ V.length * mass 1 1 V g := by
  induction V generalizing g with
  | nil => simp [total]
  | cons x V ih =>
    let f := fun A => g (x :: A)
    have df : Down f := fun _ _ s => d (List.cons_subset_cons x s)
    have le : mass 1 1 V f ≤ mass 1 1 V g :=
      mass_mono 1 1 V (fun _ => d (List.subset_cons_of_subset _ (List.Subset.refl _)))
    have eq : total V (fun A => if g (x::A) then (x::A).length else 0) =
        total V (fun A => if f A then A.length else 0) + mass 1 1 V f := by
      rw [← total_event,← total_add]
      congr 1; funext A; by_cases h : f A <;> simp [show g (x::A) = f A from rfl,h]
    have l := ih g d
    have r := ih f df
    rw [total,eq,mass,List.length_cons,Nat.one_mul,Nat.one_mul,Nat.succ_mul V.length,Nat.mul_add V.length]
    unfold f at *
    omega

theorem short_hit (nd : S.Nodup) (hx : x ∈ S) (F : List (List α)) :
    hit 1 1 S F [x] ≤ 3 * mass 1 1 S (Short F x S.length) := by
  have ins := move 1 1 nd (T := [x]) (by simp) (by simp [hx])
    (g := free F) (fun _ _ s _ => free_down F s)
  have eq : hit 1 1 S F [x] = mass 1 1 S (Live F x) := by
    unfold Live; simpa [hit,Away] using ins.symm
  rw [eq]
  have d : Down (Live F x) := fun _ _ s h =>
    ⟨fun a => h.1 (s a),free_down F (List.cons_subset_cons x s) h.2⟩
  have m := mean_down S _ d
  have k : 3*S.length*mass 1 1 S (Live F x) ≤
      3*S.length*mass 1 1 S (Short F x S.length) +
      4*total S (fun A => if Live F x A then A.length else 0) := by
    rw [← total_event,← total_event,← total_mul,← total_mul,← total_mul,← total_add]
    apply total_le
    intro A _
    by_cases h : Live F x A <;> by_cases b : 4*A.length ≤ 3*S.length <;>
      simp [Short,h,b] <;> omega
  apply Nat.le_of_mul_le_mul_left _ (List.length_pos_of_mem hx)
  rw [Nat.mul_left_comm S.length]
  rw [Nat.mul_assoc,Nat.mul_assoc] at k
  omega

/-- Integrate a function of S and A with x required in S. -/
def joint (V : List α) (F : List (List α)) (j : Nat) (x : α)
    (f : List α → List α → Nat) :=
  sum (slices V j) (fun S => if x ∈ S then cost V F S * total S (f S) else 0)

def fibre (V : List α) (F : List (List α)) (j : Nat) (x : α) (A : List α)
    (f : List α → List α → Nat) :=
  sum (slices V j) (fun S => if x::A ⊆ S then cost V F S * f S A else 0)

theorem via_A (nd : V.Nodup) (F : List (List α)) (j : Nat) (x : α)
    (f : List α → List α → Nat) :
    joint V F j x f = total V (fun A => fibre V F j x A f) := by
  unfold joint fibre
  rw [← sum_total (slices V j) V (fun S A => if x::A ⊆ S then cost V F S * f S A else 0)]
  apply congr_sum
  intro S hs
  have s := sublist_sets (mem_slice.mp hs).1
  rw [restrict_total nd s]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx,← total_mul]
    apply eq_total
    intro A _
    by_cases h : A ⊆ S <;> simp [hx,h]
  · simp only [List.cons_subset,hx,false_and,↓reduceIte]
    clear nd s hs
    induction V with
    | nil => rfl
    | cons x V ih => simp only [total,← ih,Nat.add_zero]

def shortScore (F : List (List α)) (j : Nat) (x : α) (_ A : List α) :=
  if Short F x j A then 1 else 0

def isoScore (F : List (List α)) (x : α) (S A : List α) :=
  if Isolated S F x A then 1 else 0

def degScore (V : List α) (F : List (List α)) (x : α) (S A : List α) :=
  deg V F x A S

theorem fibre_pay (nd : V.Nodup) (ok : free F []) (four : ∀ f ∈ F, f.length ≤ 4)
    (na : A.Nodup) (x : α) (lo : V.length ≤ 3*j) (hi : 3*j ≤ 2*V.length)
    (big : 72 ≤ V.length) (lim : 6*L ≤ V.length) :
    L * fibre V F j x A (shortScore F j x) ≤
      L * 12^L * fibre V F j x A (isoScore F x) +
      48^3 * fibre V F j x A (degScore V F x) := by
  by_cases h : Short F x j A
  · have eq : fibre V F j x A (shortScore F j x) = weight V F j (x::A) [] := by
      rw [sum_cost]
      apply congr_sum
      intro S _
      simp [shortScore,h,Away]
    rw [eq]
    obtain ⟨⟨ax,fr⟩,le⟩ := h
    rcases Nat.le_total (tails V F x A).length L with small|large
    · have z := isolate_pay nd ok na ax fr small (j := j) (by omega)
      apply Nat.le_add_right_of_le
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.le_trans z (Nat.mul_le_mul_left _ (mono ?_)))
      intro S _
      by_cases yes : x::A ⊆ S <;> by_cases i : Isolated S F x A <;>
        simp only [isoScore,yes,i,and_self,true_and,false_and,↓reduceIte,Nat.mul_one,Nat.mul_zero,
          Nat.le_refl]
    · apply Nat.le_add_left_of_le
      exact Nat.le_trans (Nat.mul_le_mul_right _ large)
        (tail_pay nd ok four na ax (j := j) (by omega) (by omega))
  · simp [fibre,shortScore,h,sum,sum_zero]

theorem joint_pay (nd : V.Nodup) (ok : free F []) (four : ∀ f ∈ F, f.length ≤ 4)
    (x : α) (lo : V.length ≤ 3*j) (hi : 3*j ≤ 2*V.length)
    (big : 72 ≤ V.length) (lim : 6*L ≤ V.length) :
    L * joint V F j x (shortScore F j x) ≤
      L * 12^L * joint V F j x (isoScore F x) +
      48^3 * joint V F j x (degScore V F x) := by
  rw [via_A nd,via_A nd,via_A nd,← total_mul,← total_mul,← total_mul,← total_add]
  exact total_le _ fun A ha => fibre_pay nd ok four (ha.nodup nd) x lo hi big lim

def normal (V : List α) (j : Nat) := (slices V j).length * denominator V.length

theorem cost_Z (_nd : V.Nodup) (ok : free F []) (hs : S ∈ slices V j) :
    cost V F S * Z 1 1 S F = denominator V.length :=
  Nat.div_mul_cancel (divides_denominator (sublist_sets (mem_slice.mp hs).1).length_le ok)

theorem degree_bound (nd : V.Nodup) (ok : free F []) (four : ∀ f ∈ F, f.length ≤ 4)
    (j : Nat) (x : α) :
    joint V F j x (degScore V F x) ≤ 7 * normal V j := by
  unfold joint normal
  rw [← const,← mul]
  apply mono
  intro S hs
  split
  · have le := deg_total nd four (sublist_sets (mem_slice.mp hs).1) x
    exact Nat.le_trans (Nat.mul_le_mul_left _ le)
      (Nat.le_of_eq (by rw [Nat.mul_left_comm,cost_Z nd ok hs]))
  · exact Nat.zero_le _

def root (V : List α) (F : List (List α)) (j : Nat) (x : α) :=
  sum (slices V j) fun S => if x ∈ S then cost V F S * hit 1 1 S F [x] else 0

/-- A fixed root estimate. Normalize by (2^N)! times the number of
j-sets. The left side counts occupation and the right counts isolates. -/
theorem root_bound (nd : V.Nodup) (ok : free F []) (four : ∀ f ∈ F, f.length ≤ 4)
    (x : α) (lo : V.length ≤ 3*j) (hi : 3*j ≤ 2*V.length)
    (big : 72 ≤ V.length) (lim : 6*L ≤ V.length) :
    L * root V F j x ≤ 3 * (L * 12^L * joint V F j x (isoScore F x) +
      48^3 * (7 * normal V j)) := by
  have h : root V F j x ≤ 3 * joint V F j x (shortScore F j x) := by
    unfold joint root
    rw [← mul]
    apply mono
    intro S hs
    by_cases hx : x ∈ S
    · obtain ⟨m,e,_⟩ := mem_slice.mp hs
      have l := short_hit (sets_valid nd m).1 hx F
      rw [e,← total_event] at l
      simp only [hx,↓reduceIte,Nat.mul_left_comm 3]
      exact Nat.mul_le_mul_left _ l
    · simp [hx]
  refine Nat.le_trans (Nat.mul_le_mul_left L h) ?_
  rw [Nat.mul_left_comm L 3]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (joint_pay nd ok four x lo hi big lim)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (degree_bound nd ok four j x)) _))

def mean (V : List α) (F : List (List α)) (j : Nat) :=
  sum (slices V j) fun S => cost V F S * used S F

def idleCount (V : List α) (F : List (List α)) (j : Nat) :=
  sum (slices V j) fun S => cost V F S * incidences S F

private theorem restrict_sum (nd : V.Nodup) (s : S.Sublist V) (f : α → Nat) :
    sum V (fun x => if x ∈ S then f x else 0) = sum S f := by
  rw [← filter_sum V (fun x => x ∈ S) f]
  have p := (List.perm_ext_iff_of_nodup (nd.filter (fun x => decide (x ∈ S)))
    (s.nodup nd)).mpr (by intro x; simp; exact fun h => s.subset h)
  exact (p.map f).sum_nat

theorem sum_root (nd : V.Nodup) (F : List (List α)) (j : Nat) :
    sum V (root V F j) = mean V F j := by
  unfold root mean
  rw [transpose]
  apply congr_sum
  intro S hs
  have s := sublist_sets (mem_slice.mp hs).1
  rw [restrict_sum nd s (fun x => cost V F S * hit 1 1 S F [x]),mul]
  exact congrArg _ (used_hits (s.nodup nd) F)

theorem sum_iso (nd : V.Nodup) (F : List (List α)) (j : Nat) :
    sum V (fun x => joint V F j x (isoScore F x)) = idleCount V F j := by
  unfold joint idleCount isoScore
  rw [transpose]
  apply congr_sum
  intro S hs
  have s := sublist_sets (mem_slice.mp hs).1
  simp only [total_event]
  rw [restrict_sum nd s (fun x => cost V F S * mass 1 1 S (Isolated S F x)),mul]
  rfl

/-- Finite fixed-size transfer. The two statistics, divided by normal,
are the expected occupation and expected number of residual isolates. -/
theorem transfer (nd : V.Nodup) (ok : free F []) (four : ∀ f ∈ F, f.length ≤ 4)
    (lo : V.length ≤ 3*j) (hi : 3*j ≤ 2*V.length)
    (big : 72 ≤ V.length) (lim : 6*L ≤ V.length) :
    L * mean V F j ≤ 3 * L * 12^L * idleCount V F j + 2322432 * V.length * normal V j := by
  have b := mono (L := V) fun x _ => root_bound nd ok four x lo hi big lim
  rw [mul,mul,add,mul,const,sum_iso nd,sum_root nd] at b
  exact Nat.le_trans b (Nat.le_of_eq (by grind))

theorem idle_le (nd : V.Nodup) (ok : free F []) {f : Nat}
    (bound : ∀ B : List α, B.Nodup → B ⊆ V → free F B → B.length ≤ f) (j : Nat) :
    2 * idleCount V F j ≤ f * normal V j := by
  unfold idleCount normal
  rw [← const,← mul,← mul]
  apply mono
  intro S hs
  have s := sublist_sets (mem_slice.mp hs).1
  have l := twice_incidences (s.nodup nd)
    (fun B nb sub => bound B nb (List.Subset.trans sub s.subset))
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ l)
    (Nat.le_of_eq (by rw [← Nat.mul_assoc,cost_Z nd ok hs,Nat.mul_comm]))

theorem normal_pos (nd : V.Nodup) (le : j ≤ V.length) : 0 < normal V j := by
  obtain ⟨S,hs,a,b⟩ := sets_cover V (V.take j) (List.take_subset _ _)
  have e : S.length = j := by
    have eq := Nat.le_antisymm ((sets_valid nd hs).1.length_le_of_subset a)
      (((List.take_sublist j V).nodup nd).length_le_of_subset b)
    simpa [List.length_take,Nat.min_eq_left le] using eq
  have m : S ∈ slices V j := mem_slice.mpr ⟨hs,e,by simp [Away]⟩
  exact Nat.mul_pos (List.length_pos_of_mem m) (orders_pos _)

private theorem freq (nd : V.Nodup) (x : α) (hx : x ∈ V)
    (lo : V.length ≤ 3*j) (le : j ≤ V.length) :
    (slices V j).length ≤ 6 * sum (slices V j) (fun S => if x ∈ S then 1 else 0) := by
  let c := denominator V.length / 2^j
  have eq (S) (hs : S ∈ slices V j) : cost V [] S = c := by
    unfold cost c
    rw [empty,(mem_slice.mp hs).2.1]
  have ok : free ([] : List (List α)) [] := by simp [free]
  have p : 0 < c := by
    have u := normal_pos nd le
    unfold normal at u
    cases e : slices V j with
    | nil => simp [e] at u
    | cons S l =>
      have h : S ∈ slices V j := by simp [e]
      have r := cost_Z nd ok h
      rw [eq S h] at r
      exact Nat.pos_of_ne_zero (fun z => by rw [z,Nat.zero_mul] at r; rw [← r] at u; omega)
  have ex := force_in nd ok (R := []) (T := [x]) (by simp) (by simp)
    (by simp [hx]) (by simp [Away]) le (k := 6) (by simp; omega)
  rw [sum_cost,sum_cost] at ex
  have one : sum (slices V j) (fun S => if [] ⊆ S ∧ Away [] S then cost V [] S else 0) =
      c * (slices V j).length := by
    rw [Nat.mul_comm,← const]
    apply congr_sum
    intro S hs
    simp [eq S hs,Away]
  have two : sum (slices V j) (fun S =>
        if [x] ++ [] ⊆ S ∧ Away [] S then cost V [] S else 0) =
      c * sum (slices V j) (fun S => if x ∈ S then 1 else 0) := by
    rw [← mul]
    apply congr_sum
    intro S hs
    by_cases h : x ∈ S <;> simp [eq S hs,h,Away]
  rw [one,two,List.length_singleton,Nat.pow_one,Nat.mul_left_comm] at ex
  exact Nat.le_of_mul_le_mul_left ex p

variable {B : List α} {k d : Nat}

/-- Intersect a fixed independent set with a uniform j-set. The
conservative factor 6 suffices for the stated range of j. -/
theorem density_mean (nd : V.Nodup) (nb : B.Nodup) (sub : B ⊆ V) (fr : free F B)
    (pk : 0 < k) (pd : 0 < d) (big : 8*(12*k) ≤ 2^d) (dense : V.length ≤ k*B.length)
    (lo : V.length ≤ 3*j) (le : j ≤ V.length) :
    V.length * normal V j ≤ (12*k)*(8*(12*k)*d) * mean V F j := by
  let M := slices V j
  let a := 12*k
  let b := a*(8*a*d)
  let inter (S : List α) := B.filter fun x => decide (x ∈ S)
  have e : B.length * M.length ≤ 6 * sum M (fun S => (inter S).length) := by
    have g := mono (L := B) (fun x hx => freq nd x (sub hx) lo le)
    rw [const,mul,transpose] at g
    refine Nat.le_trans g (Nat.mul_le_mul_left _ (mono ?_))
    intro S _
    rw [← filter_sum B (fun x => x ∈ S) (fun _ => 1),const,Nat.mul_one]
    exact Nat.le_refl _
  have ok := free_down F (List.nil_subset _) fr
  have per (S) (hs : S ∈ M) : a * (inter S).length * denominator V.length ≤
      V.length * denominator V.length + b * (cost V F S * used S F) := by
    have s := sublist_sets (mem_slice.mp hs).1
    have n : (inter S).Nodup := nb.filter _
    have ss : inter S ⊆ S := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    have fr' := free_down F (show inter S ⊆ B from List.filter_sublist.subset) fr
    rcases Nat.le_total (a*(inter S).length) S.length with small|large
    · exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (Nat.le_trans small s.length_le))
    have l := occupancy_lower (k := a) (by unfold a;omega) pd big n ss fr' large
    have m := Nat.mul_le_mul_left (cost V F S) l
    rw [Nat.mul_left_comm,cost_Z nd ok hs,Nat.mul_left_comm (cost V F S)] at m
    -- The term on the right must cover a times the intersection size.
    have sz := n.length_le_of_subset ss
    exact Nat.le_add_left_of_le (Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left a sz)) (by unfold b; rw [Nat.mul_assoc,Nat.mul_assoc a]; exact Nat.mul_le_mul_left a m))
  have u := mono (L := M) (fun S (hs : S ∈ M) => show
    denominator V.length * (a * (inter S).length) ≤ _ from
      Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (per S hs))
  rw [mul,mul,add,const,mul] at u
  have q := Nat.mul_le_mul_right M.length dense
  have w := Nat.mul_le_mul_left k e
  have r : 2 * V.length * M.length ≤ a * sum M (fun S => (inter S).length) := by
    unfold a; grind
  have t := Nat.le_trans (Nat.mul_le_mul_left (denominator V.length) r) u
  change V.length * (M.length * denominator V.length) ≤
    b * sum M (fun S => cost V F S * used S F)
  grind

def budget (k d : Nat) := (12*k)*(8*(12*k)*d)
def cutoff (k d : Nat) := 2*2322432 * budget k d
def loss (k d : Nat) := 6 * budget k d * 12^cutoff k d

theorem loss_pos (pk : 0 < k) (pd : 0 < d) : 0 < loss k d := by
  unfold loss budget
  repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | assumption | decide

/-- Positive independence density forces positive mean isolate density
on a single fixed size. The loss is independent of the ambient size. -/
theorem density_idle (nd : V.Nodup) (nb : B.Nodup) (sub : B ⊆ V) (fr : free F B)
    (four : ∀ f ∈ F, f.length ≤ 4) (pk : 0 < k) (pd : 0 < d) (big : 8*(12*k) ≤ 2^d)
    (dense : V.length ≤ k*B.length) (lo : V.length ≤ 3*j) (hi : 3*j ≤ 2*V.length)
    (n : 72 ≤ V.length) (lim : 6*cutoff k d ≤ V.length) :
    V.length * normal V j ≤ loss k d * idleCount V F j := by
  have l : V.length * normal V j ≤ budget k d * mean V F j :=
    density_mean nd nb sub fr pk pd big dense lo (by omega)
  have h := transfer nd (free_down F (List.nil_subset _) fr) four lo hi n lim
  have u := Nat.mul_le_mul_left (cutoff k d) l
  have v := Nat.mul_le_mul_left (budget k d) h
  have p : 0 < cutoff k d := by
    unfold cutoff budget
    repeat' first | apply Nat.mul_pos | assumption | decide
  apply Nat.le_of_mul_le_mul_left _ p
  let c := 3 * cutoff k d * 12^cutoff k d * idleCount V F j
  have e : cutoff k d * (V.length * normal V j) ≤ budget k d *
      (c + 2322432 * V.length * normal V j) := by
    rw [Nat.mul_left_comm (cutoff k d) (budget k d)] at u
    exact Nat.le_trans u v
  have r : cutoff k d * (V.length * normal V j) ≤ 2 * budget k d * c := by
    unfold cutoff at e ⊢
    grind
  unfold c at r
  exact Nat.le_trans r (Nat.le_of_eq (by unfold loss; grind))

end
end Erdos1206.Half
