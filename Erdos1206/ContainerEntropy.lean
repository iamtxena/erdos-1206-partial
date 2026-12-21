import Erdos1206.Decoder

/-! Exact entropy upper bound for a list of containers. We work with
products so that neither real numbers nor logarithm rounding is needed. -/
namespace Erdos1206.Half
noncomputable section
open Classical Partition

variable {α β : Type}

private theorem extend_mean (n x s : Nat) (pos : 0 < n) :
    (n+1)^(n+1) * (x * s^n) ≤ n^n * (x+s)^(n+1) := by
  have t := Polarization.tangent n ((n+1)*s) (n*(x+s))
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.pow_succ n n,
    Nat.pow_succ (n+1) n,Nat.pow_succ s n] at t
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.pow_succ (n+1) n]
  grind

/-- AM-GM with the length cleared, also for the empty list. -/
theorem list_amgm (L : List Nat) : L.length^L.length * L.prod ≤ L.sum^L.length := by
  induction L with
  | nil => decide
  | cons x L ih =>
    rw [List.length_cons,List.prod_cons,List.sum_cons]
    rcases Nat.eq_zero_or_pos L.length with z|p
    · simp [List.length_eq_zero_iff.mp z]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := L.length) p)
    refine Nat.le_trans ?_ (extend_mean L.length x L.sum p)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left x ih))

theorem sum_sets (S : List α) (f : List α → Nat) : sum (sets S) f = total S f := by
  induction S generalizing f with
  | nil => simp [sum,sets,total]
  | cons x S ih =>
    rw [total,← ih,← ih]
    simp [sum,sets,List.map_map,Function.comp_def]

private theorem weighted_total (p q : Nat) (T : List α) :
    total T (fun A => p^A.length * q^(T.length-A.length)) = (p+q)^T.length := by
  induction T with
  | nil => simp [total]
  | cons x T ih =>
    rw [total,List.length_cons,Nat.pow_succ',Nat.add_mul,← ih,← total_mul,← total_mul,
      Nat.add_comm]
    congr 1
    · simp only [List.length_cons,Nat.add_sub_add_right,Nat.pow_succ',Nat.mul_assoc]
    · apply Nat.le_antisymm <;> apply total_le <;> intro A s <;>
        have l := s.length_le <;>
        rw [show T.length+1-A.length = T.length-A.length+1 by omega,Nat.pow_succ] <;> grind

variable [DecidableEq α] {S V : List α} {F Cs : List (List α)} {C : List α → List α}

def footprint (S D : List α) := S.filter fun x => decide (x ∈ D)

def tickets (p q : Nat) (S D A : List α) :=
  p^A.length * q^((footprint S D).length-A.length) *
    (p+q)^(S.length-(footprint S D).length)

/-- One container, allowing every subset of its footprint. -/
theorem ticket_budget (ns : S.Nodup) (p q : Nat) (D : List α) :
    total S (fun A => if A ⊆ D then tickets p q S D A else 0) = (p+q)^S.length := by
  let T := footprint S D
  have st : T.Sublist S := List.filter_sublist
  have e : total S (fun A => if A ⊆ D then tickets p q S D A else 0) =
      total T (fun A => (p+q)^(S.length-T.length)*(p^A.length*q^(T.length-A.length))) := by
    rw [restrict_total ns st]
    apply Nat.le_antisymm <;> apply total_le <;> intro A s <;>
      have h : A ⊆ T ↔ A ⊆ D := ⟨fun a _ m =>
        of_decide_eq_true (List.mem_filter.mp (a m)).2,fun a _ m =>
          List.mem_filter.mpr ⟨s.subset m,decide_eq_true (a m)⟩⟩ <;>
      simp only [h,tickets,T,Nat.mul_comm ((p+q)^_)] <;> exact Nat.le_refl _
  rw [e,total_mul,weighted_total,Nat.pow_sub_mul_pow _ st.length_le]

def states (S : List α) (F : List (List α)) :=
  (sets S).filter fun A => decide (free F A)

omit [DecidableEq α] in
theorem states_sum (S : List α) (F : List (List α)) (f : List α → Nat) :
    sum (states S F) f = total S (fun A => if free F A then f A else 0) := by
  rw [states,filter_sum,sum_sets]

omit [DecidableEq α] in
theorem states_count (S : List α) (F : List (List α)) : (states S F).length = Z 1 1 S F := by
  have h := states_sum S F (fun _ => 1)
  rwa [Half.const,Nat.mul_one,total_event] at h

private theorem single_sum (L : List β) (f : β → Nat) {x : β} (hx : x ∈ L) :
    f x ≤ sum L f := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rw [sum,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left_of_le (ih h)

theorem covered_budget (ns : S.Nodup) (p q : Nat)
    (cover : ∀ A : List α, A.Sublist S → free F A → A ⊆ C A ∧ C A ∈ Cs) :
    sum (states S F) (fun A => tickets p q S (C A) A) ≤ Cs.length * (p+q)^S.length := by
  let g (D A : List α) := if A ⊆ D then tickets p q S D A else 0
  have eq : sum Cs (fun D => total S (g D)) = Cs.length * (p+q)^S.length := by
    rw [← Half.const Cs]
    exact congr_sum fun D _ => ticket_budget ns p q D
  rw [states_sum,← eq,sum_total]
  apply total_le
  intro A s
  by_cases a : free F A
  · obtain ⟨sub,mem⟩ := cover A s a
    simpa only [g,sub,a,↓reduceIte] using single_sum Cs (fun D => g D A) mem
  · simp [a]

omit [DecidableEq α] in
private theorem sum_gap (L : List β) (f g : β → Nat) (le : ∀ a ∈ L, g a ≤ f a) :
    sum L (fun x => f x - g x) = sum L f - sum L g := by
  have e : sum L (fun x => f x - g x) + sum L g = sum L f := by
    rw [← Half.add]
    exact congr_sum fun x h => Nat.sub_add_cancel (le x h)
  omega

omit [DecidableEq α] in
private theorem prod_three (L : List β) (a b c : Nat) (f g h : β → Nat) :
    (L.map fun x => a^(f x) * b^(g x) * c^(h x)).prod =
      a^(sum L f) * b^(sum L g) * c^(sum L h) := by
  induction L with
  | nil => simp [sum]
  | cons x L ih =>
    rw [List.map_cons,List.prod_cons,ih]
    simp only [sum,List.map_cons,List.sum_cons,Nat.pow_add]; ac_rfl

def area (S : List α) (F : List (List α)) (C : List α → List α) :=
  sum (states S F) fun A => (footprint S (C A)).length

theorem area_bounds (ns : S.Nodup) (cov : ∀ A : List α, A.Sublist S → free F A → A ⊆ C A) :
    used S F ≤ area S F C ∧ area S F C ≤ (states S F).length*S.length := by
  unfold area
  have occ : sum (states S F) List.length = used S F := states_sum S F _
  rw [← occ,← Half.const _ S.length]
  refine ⟨mono fun A h => ?_,mono fun _ _ => List.length_filter_le _ _⟩
  have s := sublist_sets (List.mem_filter.mp h).1
  have a := cov A s (of_decide_eq_true (List.mem_filter.mp h).2)
  exact (s.nodup ns).length_le_of_subset fun _ m =>
    List.mem_filter.mpr ⟨s.subset m,decide_eq_true (a m)⟩

/-- A is uniform among the Z states. Taking logs and dividing by Z gives
the entropy bound at arbitrary trial odds p:q for the bits inside C(A). -/
theorem entropy (ns : S.Nodup) {p q : Nat} (pos : 0 < p+q)
    (cover : ∀ A : List α, A.Sublist S → free F A → A ⊆ C A ∧ C A ∈ Cs) :
    (Z 1 1 S F)^(Z 1 1 S F) * (p^used S F * q^(area S F C-used S F)) ≤
      Cs.length^(Z 1 1 S F) * (p+q)^area S F C := by
  let L := states S F
  let f (A : List α) := (footprint S (C A)).length
  have lo (A) (h : A ∈ L) : A.length ≤ f A := by
    have s := sublist_sets (List.mem_filter.mp h).1
    have a := (cover A s (of_decide_eq_true (List.mem_filter.mp h).2)).1
    exact (s.nodup ns).length_le_of_subset fun _ m =>
      List.mem_filter.mpr ⟨s.subset m,decide_eq_true (a m)⟩
  have up (A) (_ : A ∈ L) : f A ≤ S.length := List.length_filter_le _ _
  have occ : sum L List.length = used S F := states_sum S F _
  have ar : sum L f = area S F C := rfl
  have eq := prod_three L p q (p+q) List.length (fun A => f A-A.length)
    (fun A => S.length-f A)
  rw [sum_gap L f List.length lo,sum_gap L (fun _ => S.length) f up,Half.const,occ,ar] at eq
  have h := list_amgm (L.map fun A => tickets p q S (C A) A)
  rw [List.length_map] at h
  have u := Nat.le_trans h (Nat.pow_le_pow_left (covered_budget ns p q cover) L.length)
  change L.length^L.length * (L.map fun A =>
    p^A.length * q^(f A-A.length) * (p+q)^(S.length-f A)).prod ≤ _ at u
  rw [eq,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm S.length] at u
  have a : area S F C ≤ L.length * S.length := (area_bounds ns
    (F := F) (C := C) fun A s h => (cover A s h).1).2
  rw [← states_count]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := L.length*S.length-area S F C) pos)
  rw [Nat.mul_assoc (Cs.length^_),← Nat.pow_add,Nat.add_sub_of_le a,Nat.mul_assoc (L.length^_)]
  exact u

theorem inside_area (nd : V.Nodup) (F : List (List α)) (C : List α → List α) (j : Nat) :
    inside V F C j = sum (slices V j) (fun S => cost V F S * area S F C) := by
  rw [inside,transpose]
  apply congr_sum
  intro S hs
  have s := sublist_sets (Swap.mem_slice.mp hs).1
  have e := (List.perm_ext_iff_of_nodup (nd.filter (fun x => decide (x ∈ S)))
    (s.nodup nd)).mpr (by intro x; simp; exact fun h => s.subset h)
  rw [← filter_sum V (fun x => x ∈ S) (fun x => predicted V F C x S),
    show sum (V.filter (fun x => decide (x ∈ S))) (fun x => predicted V F C x S) =
      sum S (fun x => predicted V F C x S) from (e.map _).sum_nat]
  unfold predicted area
  rw [Half.mul]
  congr 1
  have one (A : List α) : (footprint S (C A)).length = sum S (fun x => if x ∈ C A then 1 else 0) := by
    rw [← filter_sum _ (fun x => x ∈ C A) (fun _ => 1),Half.const,Nat.mul_one]; rfl
  simp only [one]
  rw [transpose]
  apply congr_sum
  intro x _
  rw [states_sum,← total_event]
  congr 1
  funext A
  by_cases a : free F A <;> simp [mark,a]

omit [DecidableEq α] in
private theorem multiply (L : List β) (z w i : β → Nat) (p q m d : Nat)
    (lo : ∀ x ∈ L, w x ≤ i x)
    (step : ∀ x ∈ L, z x^d * (p^w x * q^(i x-w x)) ≤ m^d * (p+q)^i x) :
    (L.map z).prod^d * (p^sum L w * q^(sum L i-sum L w)) ≤
      m^(L.length*d) * (p+q)^sum L i := by
  rw [← sum_gap L i w lo]
  clear lo
  induction L with
  | nil => simp [sum]
  | cons x L ih =>
    have h := Nat.mul_le_mul (step x (.head _)) (ih fun y hy => step y (.tail _ hy))
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.succ_mul,Nat.mul_pow,
      sum,List.sum_cons,Nat.pow_add] at h ⊢
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

/-- The expected log partition bound, with exactly the counts from
Half.decoder. Optimize the integer trial weights by taking p = mean
and q = inside - mean when inside is positive. -/
theorem slice_entropy (nd : V.Nodup) (ok : free F []) {p q : Nat} (pos : 0 < p+q)
    (cover : ∀ A : List α, A.Sublist V → free F A → A ⊆ C A ∧ C A ∈ Cs) (j : Nat) :
    ((slices V j).map (fun S => Z 1 1 S F)).prod ^ denominator V.length *
      (p ^ mean V F j * q ^ (inside V F C j - mean V F j)) ≤
      Cs.length ^ normal V j * (p+q) ^ inside V F C j := by
  rw [inside_area nd]
  apply multiply
  · intro S hs
    have s := sublist_sets (Swap.mem_slice.mp hs).1
    exact Nat.mul_le_mul_left _ (area_bounds (s.nodup nd)
      (fun A u a => (cover A (u.trans s) a).1)).1
  · intro S hs
    have s := sublist_sets (Swap.mem_slice.mp hs).1
    have h := Nat.pow_le_pow_left (entropy (s.nodup nd) pos
      (fun A u a => cover A (u.trans s) a)) (cost V F S)
    simp only [Nat.mul_pow,← Nat.pow_mul] at h
    rw [Nat.mul_comm (Z _ _ _ _),cost_Z nd ok hs,Nat.mul_comm (used _ _),
      Nat.mul_comm (_-_),Nat.mul_comm (area _ _ _),Nat.mul_sub] at h
    exact h

end
end Erdos1206.Half
