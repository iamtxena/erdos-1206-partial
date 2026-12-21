import Erdos1206.BranchCover

/-!
Integer version of finite fractional cover duality. A list with repetitions
represents a nonnegative rational vector after division by a common denominator.
We first eliminate columns in a strict system of inequalities, keeping the
actual multiset of input rows for every derived inequality.
-/
namespace Erdos1206.MinimalCover.Fractional
open Mixture Branch

section Elimination
variable {α β : Type}

private theorem bound (L : List α) (a : α → Int) :
    ∃ C : Int, 0 < C ∧ ∀ i ∈ L, a i < C := by
  induction L with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons i L ih =>
    obtain ⟨C,pos,h⟩ := ih
    refine ⟨max C (a i + 1),by omega,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|m
    · omega
    · have := h j m; omega

private theorem minRatio (a b : α → Int) (L : List α)
    (ex : ∃ i ∈ L, a i < 0) :
    ∃ j ∈ L, a j < 0 ∧ ∀ i ∈ L, a i < 0 → (-a i)*b j ≤ (-a j)*b i := by
  induction L with
  | nil => simp at ex
  | cons k L ih =>
    by_cases h : ∃ i ∈ L, a i < 0
    · obtain ⟨j,hj,neg,best⟩ := ih h
      by_cases better : a k < 0 ∧ (-a k)*b j > (-a j)*b k
      · refine ⟨k,.head _,better.1,fun i hi ni => ?_⟩
        rcases List.mem_cons.mp hi with rfl|m
        · exact Int.le_refl _
        · have u := Int.mul_le_mul_of_nonneg_left (best i m ni) (show 0 ≤ -a k by omega)
          have v := Int.mul_lt_mul_of_pos_left better.2 (show 0 < -a i by omega)
          apply Int.le_of_mul_le_mul_left (a := -a j) _ (by omega)
          grind
      · refine ⟨j,.tail _ hj,neg,fun i hi ni => ?_⟩
        rcases List.mem_cons.mp hi with rfl|m
        · omega
        · exact best i m ni
    · obtain ⟨j,m,neg⟩ := ex
      refine ⟨j,m,neg,fun i hi ni => ?_⟩
      have e : j = k := (List.mem_cons.mp m).resolve_right (fun u => h ⟨j,u,neg⟩)
      have f : i = k := (List.mem_cons.mp hi).resolve_right (fun u => h ⟨i,u,ni⟩)
      simp [e,f]

/-- Lift from the inequalities with nonpositive coefficient and the
positive-negative pairs. Just below the tightest upper bound works. -/
private theorem liftColumn (L : List α) (a b : α → Int)
    (h : ∀ i ∈ L, a i ≤ 0 → 0 < b i)
    (mix : ∀ i ∈ L, 0 < a i → ∀ j ∈ L, a j < 0 →
      0 < (-a j)*b i + a i*b j) :
    ∃ n m : Nat, ∀ i ∈ L, 0 < (n:Int)*a i + (m:Int)*b i := by
  by_cases neg : ∃ i ∈ L, a i < 0
  · obtain ⟨j,hj,nj,best⟩ := minRatio a b L neg
    obtain ⟨C,pc,large⟩ := bound L a
    have pb := h j hj (by omega)
    have pn := Int.mul_pos pc pb
    have pm := Int.mul_pos pc (show 0 < -a j by omega)
    refine ⟨(C*b j-1).toNat,(C*(-a j)).toNat,fun i hi => ?_⟩
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    by_cases pos : 0 < a i
    · have t : 1 ≤ (-a j)*b i + a i*b j := mix i hi pos j hj nj
      have u := Int.mul_le_mul_of_nonneg_left t (show 0 ≤ C by omega)
      have v := large i hi
      grind
    · by_cases z : a i = 0
      · have := Int.mul_pos pm (h i hi (by omega))
        rw [z,Int.mul_zero,Int.zero_add]
        exact this
      · have u := Int.mul_le_mul_of_nonneg_left (best i hi (by omega)) (show 0 ≤ C by omega)
        grind
  · obtain ⟨C,pc,large⟩ := bound L (fun i => -b i)
    refine ⟨C.toNat,1,fun i hi => ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    by_cases pos : 0 < a i
    · have u := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a i from pos) (show 0 ≤ C by omega)
      have v := large i hi
      simp only [Int.mul_one] at u
      omega
    · have u := h i hi (by omega)
      have v : 0 ≤ a i := Int.le_of_not_gt (fun n => neg ⟨i,hi,n⟩)
      rw [show a i = 0 by omega,Int.mul_zero]
      omega

private def copies (n : Nat) (L : List α) := (List.replicate n L).flatten

private theorem sumCopies (n : Nat) (L : List α) (f : α → Int) :
    ((copies n L).map f).sum = (n:Int)*(L.map f).sum := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies,List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append] at *
    rw [ih]
    grind

private theorem sumFlatten (R : List (List α)) (f : α → Int) :
    (R.flatten.map f).sum = (R.map fun L => (L.map f).sum).sum := by
  induction R with
  | nil => rfl
  | cons i R ih => rw [List.flatten_cons,List.map_append,List.sum_append,ih]; rfl

private theorem sumSwap (L : List α) (V : List β) (g : α → β → Int) :
    (L.map fun i => (V.map (g i)).sum).sum =
      (V.map fun x => (L.map fun i => g i x).sum).sum := by
  induction L with
  | nil => simp [List.map_const',List.sum_replicate_int]
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction V with
    | nil => simp
    | cons x V ih =>
      simp only [List.map_cons,List.sum_cons] at *
      omega

/-- Gordan's alternative for a finite integer matrix with nonnegative
column multipliers. Both witnesses use only integer multiplicities. -/
theorem alternative (L : List α) (V : List β) (g : α → β → Int) :
    (∃ W : List β, W ⊆ V ∧ ∀ i ∈ L, 0 < (W.map (g i)).sum) ∨
    (∃ R : List α, R ≠ [] ∧ R ⊆ L ∧ ∀ x ∈ V, (R.map fun i => g i x).sum ≤ 0) := by
  induction V generalizing α with
  | nil =>
    cases L with
    | nil => exact Or.inl ⟨[],by simp,by simp⟩
    | cons i L => exact Or.inr ⟨[i],by simp,by simp,by simp⟩
  | cons x V ih =>
    let a := fun i => g i x
    let pair := fun i j => List.replicate (-a j).toNat i ++ List.replicate (a i).toNat j
    let S := (L.filter fun i => decide (a i ≤ 0)).map (fun i => [i])
    let P := (L.filter fun i => decide (0 < a i)).flatMap fun i =>
      (L.filter fun j => decide (a j < 0)).map (pair i)
    let f := fun (r : List α) y => (r.map (fun i => g i y)).sum
    have single (i) (hi : i ∈ L) (ai : a i ≤ 0) : [i] ∈ S ++ P :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true ai⟩,rfl⟩)
    have double (i) (hi : i ∈ L) (pi : 0 < a i) (j) (hj : j ∈ L) (nj : a j < 0) :
        pair i j ∈ S ++ P :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true pi⟩,
        List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,decide_eq_true nj⟩,rfl⟩⟩)
    have pairSum (i j) (pi : 0 < a i) (nj : a j < 0) (u : α → Int) :
        ((pair i j).map u).sum = (-a j)*u i + a i*u j := by
      simp only [pair,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate_int]
      rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    rcases ih (S ++ P) f with ⟨W,sub,h⟩|⟨R,ne,sub,h⟩
    · let b := fun i => (W.map (g i)).sum
      have pos (r) (hr : r ∈ S ++ P) : 0 < (r.map b).sum := by
        rw [show (r.map b).sum = _ from sumSwap r W g]
        exact h r hr
      obtain ⟨n,m,good⟩ := liftColumn L a b
        (fun i hi ai => by simpa using pos _ (single i hi ai))
        (fun i hi pi j hj nj => by
          rw [← pairSum i j pi nj b]
          exact pos _ (double i hi pi j hj nj))
      refine Or.inl ⟨List.replicate n x ++ copies m W,?_,fun i hi => ?_⟩
      · intro y hy
        rcases List.mem_append.mp hy with u|u
        · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp u).2)
        · obtain ⟨Z,hz,hy⟩ := List.mem_flatten.mp u
          rw [(List.mem_replicate.mp hz).2] at hy
          exact .tail _ (sub hy)
      · rw [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate_int,sumCopies]
        exact good i hi
    · have info (r) (hr : r ∈ R) : r ≠ [] ∧ r ⊆ L ∧ (r.map a).sum ≤ 0 := by
        rcases List.mem_append.mp (sub hr) with u|u
        · obtain ⟨i,m,rfl⟩ := List.mem_map.mp u
          obtain ⟨hi,t⟩ := List.mem_filter.mp m
          exact ⟨by simp,by simpa using hi,by simpa using (of_decide_eq_true t)⟩
        · obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp u
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
          obtain ⟨mi,pi⟩ := List.mem_filter.mp hi
          obtain ⟨mj,nj⟩ := List.mem_filter.mp hj
          have pi' : 0 < a i := of_decide_eq_true pi
          have nj' : a j < 0 := of_decide_eq_true nj
          refine ⟨?_,?_,?_⟩
          · have mem : i ∈ pair i j :=
              List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
            exact List.ne_nil_of_mem mem
          · intro k hk
            rcases List.mem_append.mp hk with l|l
            · exact (List.mem_replicate.mp l).2.symm ▸ mi
            · exact (List.mem_replicate.mp l).2.symm ▸ mj
          · rw [pairSum i j pi' nj' a]
            grind
      refine Or.inr ⟨R.flatten,?_,?_,fun y hy => ?_⟩
      · obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil R ne
        exact List.flatten_ne_nil_iff.mpr ⟨r,hr,(info r hr).1⟩
      · intro i hi
        obtain ⟨r,hr,m⟩ := List.mem_flatten.mp hi
        exact (info r hr).2.1 m
      · rw [sumFlatten]
        rcases List.mem_cons.mp hy with rfl|u
        · have le : ∀ r ∈ R, (r.map a).sum ≤ 0 := fun r hr => (info r hr).2.2
          change (R.map fun r => (r.map a).sum).sum ≤ 0
          clear ne sub info h
          induction R with
          | nil => exact Int.le_refl _
          | cons r R ih =>
            rw [List.map_cons,List.sum_cons]
            have := le r (.head _)
            have := ih (fun s hs => le s (.tail _ hs))
            omega
        · exact h y u

end Elimination

/-- The vertex weight at v is its multiplicity in Y divided by q. -/
def CoverQ (T : Rows) (Y : List Nat) (q : Nat) :=
  ∀ e ∈ T, q ≤ cnt Y e

/-- A rational fractional packing of value at least s/d. -/
def Pack (T : Rows) (s d : Nat) :=
  ∃ (L : Prices) (Q : Nat), 0 < Q ∧ (∀ u ∈ L, u.1 ∈ T) ∧
    (∀ v, load L v ≤ Q) ∧ Q*s ≤ d*(L.map (·.2)).sum

theorem weak {L : Prices} {Q q : Nat} {T : Rows} {Y : List Nat}
    (sub : ∀ u ∈ L, u.1 ∈ T) (cap : ∀ v, load L v ≤ Q) (h : CoverQ T Y q) :
    (L.map (·.2)).sum * q ≤ Q * Y.length := by
  have eq : (L.map (·.2)).sum * q = (L.map fun u => u.2 * q).sum := by
    clear sub cap
    induction L with
    | nil => simp
    | cons u L ih => simp only [List.map_cons,List.sum_cons,Nat.add_mul,ih]
  have low : (L.map (·.2)).sum * q ≤ wcnt L Y := by
    rw [eq]
    exact sum_le_sum _ _ _ (fun u hu => Nat.mul_le_mul_left _ (h _ (sub u hu)))
  rw [swap] at low
  exact Nat.le_trans low (sum_const_le _ _ _ cap)

private def gain (s d : Nat) (e : List Nat) (v : Nat) : Int :=
  (if v ∈ e then (s:Int) else 0) - d

private theorem gainRow (s d : Nat) (e Y : List Nat) :
    (Y.map (gain s d e)).sum = (↑(s * cnt Y e) : Int) - ↑(d * Y.length) := by
  induction Y with
  | nil => simp [cnt]
  | cons v Y ih =>
    rw [List.map_cons,List.sum_cons,ih,cnt_cons,List.length_cons]
    by_cases h : v ∈ e <;> simp [gain,h,Nat.mul_add] <;> omega

private theorem gainCol (s d : Nat) (R : Rows) (v : Nat) :
    (R.map fun e => gain s d e v).sum =
      (↑(load (R.map fun e => (e,s)) v) : Int) - ↑(d * R.length) := by
  induction R with
  | nil => simp [load]
  | cons e R ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons]
    by_cases h : v ∈ e <;> simp [load,gain,h,Nat.mul_add] <;> omega

/-- Exact LP duality at every rational threshold, including equality.
No compactness, numerical solver, or existence of a real optimum is used. -/
theorem duality (T : Rows) (s d : Nat) (hd : 0 < d) :
    Pack T s d ↔ ∀ Y q, 0 < q → CoverQ T Y q → q*s ≤ d*Y.length := by
  constructor
  · rintro ⟨L,Q,pos,sub,cap,big⟩ Y q _ h
    have u := Nat.mul_le_mul_left d (weak sub cap h)
    have v := Nat.mul_le_mul_right q big
    apply Nat.le_of_mul_le_mul_left _ pos
    grind
  · intro h
    rcases alternative T T.flatten (gain s d) with ⟨Y,_,pos⟩|⟨R,ne,sub,cap⟩
    · have lt (e) (he : e ∈ T) : d*Y.length < s*cnt Y e := by
        have u := pos e he
        rw [gainRow] at u
        omega
      by_cases empty : T = []
      · subst T
        have k := h [] 1 (by decide) (by simp [CoverQ])
        exact ⟨[],1,by decide,by simp,by simp [load],by simpa using k⟩
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil T empty
      obtain ⟨q,⟨r,hr,eq⟩,le⟩ := Divisors.least
        (P := fun k => ∃ f ∈ T, cnt Y f = k) ⟨_,e,he,rfl⟩
      have u := lt r hr
      rw [eq,Nat.mul_comm s] at u
      have pq : 0 < q := by
        by_cases z : q = 0
        · simp [z] at u
        · omega
      exact (Nat.not_le_of_lt u (h Y q pq (fun f hf => le _ ⟨f,hf,rfl⟩))).elim
    · refine ⟨R.map (fun e => (e,s)),d*R.length,
        Nat.mul_pos hd (List.length_pos_iff.mpr ne),?_,?_,?_⟩
      · intro u hu
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
        exact sub he
      · intro v
        by_cases m : v ∈ T.flatten
        · have u := cap v m
          rw [gainCol] at u
          omega
        · have z : ∀ e ∈ R, v ∉ e :=
            fun e he hv => m (List.mem_flatten.mpr ⟨e,sub he,hv⟩)
          clear ne sub cap
          induction R with
          | nil => simp [load]
          | cons e R ih =>
            have u := ih (fun f hf => z f (.tail _ hf))
            simp only [load,List.map_cons,List.sum_cons,ite_eq_right (z e (.head _)),
              Nat.zero_add,List.length_cons,Nat.mul_succ] at u ⊢
            omega
      · simp only [List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat,
          Nat.mul_assoc,Nat.le_refl]

/-- The internal variables are the indicator of D. Y encodes the additional
fractional variables in units of 1/q. Membership counts slots of D or Y,
never repeated slots of a row. -/
def Feasible (I T : Rows) (D Y : List Nat) (q : Nat) :=
  D.Nodup ∧ Covers D I ∧ 0 < q ∧ ∀ e ∈ T, q ≤ q * cnt D e + cnt Y e

/-- All feasible objective values are at least s/d, including the internal
cover cost. For an increment r/d use s = d * tau I + r. -/
def MixedBound (I T : Rows) (s d : Nat) :=
  ∀ D Y q, Feasible I T D Y q → q*s ≤ d*(q*D.length + Y.length)

theorem residual (T : Rows) (D Y : List Nat) (q : Nat) :
    (∀ e ∈ T, q ≤ q * cnt D e + cnt Y e) ↔ CoverQ (missed T D) Y q := by
  constructor
  · intro h e he
    obtain ⟨m,avoid⟩ := mem_missed.mp he
    have z : cnt D e = 0 := by
      unfold cnt
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by
        have no : x ∉ e := fun a => avoid x a hx
        simp [no])]
      rfl
    simpa [z] using h e m
  · intro h e he
    by_cases hit : ∃ x ∈ e, x ∈ D
    · obtain ⟨x,hx,dx⟩ := hit
      have l : 1 ≤ cnt D e := List.length_pos_of_mem
        (List.mem_filter.mpr ⟨dx,decide_eq_true hx⟩)
      have := Nat.mul_le_mul_left q l
      omega
    · have a := h e (mem_missed.mpr ⟨he,fun x hx dx => hit ⟨x,hx,dx⟩⟩)
      omega

/-- Equivalence with the adaptive fractional packing test. The row weights
and denominator can depend on the internal cover. -/
theorem mixed_iff (I T : Rows) (s d : Nat) (hd : 0 < d) :
    MixedBound I T s d ↔
      ∀ D, D.Nodup → Covers D I → Pack (missed T D) (s - d*D.length) d := by
  have eq (D Y : List Nat) (q : Nat) :
      q*(s-d*D.length) ≤ d*Y.length ↔ q*s ≤ d*(q*D.length+Y.length) := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add,Nat.mul_add,
      Nat.mul_left_comm q d D.length,Nat.add_comm]
  constructor
  · intro h D nd cov
    apply (duality _ _ _ hd).mpr
    exact fun Y q pos c => (eq D Y q).mpr
      (h D Y q ⟨nd,cov,pos,(residual T D Y q).mpr c⟩)
  · rintro h D Y q ⟨nd,cov,pos,c⟩
    exact (eq D Y q).mp ((duality _ _ _ hd).mp (h D nd cov) Y q pos
      ((residual T D Y q).mp c))

/-- The unrounded mixed bound gives the rounded single-row test in BranchCover. -/
theorem wins {I T : Rows} {s d k : Nat} (hd : 0 < d)
    (h : MixedBound I T s d) (round : d*k < s+d)
    {D : List Nat} (nd : D.Nodup) (cov : Covers D I) :
    Wins T D (k-D.length) := by
  obtain ⟨L,Q,pos,sub,cap,big⟩ := (mixed_iff I T s d hd).mp h D nd cov
  refine ⟨L,Q,sub,cap,?_⟩
  have lt : d*(k-D.length) < (s-d*D.length)+d := by rw [Nat.mul_sub]; omega
  have u := Nat.mul_lt_mul_of_pos_left lt pos
  rw [Nat.mul_add,Nat.mul_left_comm Q d] at u
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  rw [Nat.mul_add,Nat.mul_comm d Q]
  omega

end Erdos1206.MinimalCover.Fractional
