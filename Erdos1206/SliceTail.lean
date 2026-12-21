import Erdos1206.Concentration
import Erdos1206.Half

/-! Two tails on a uniform slice. Adding one marked point costs at most
the Bernoulli factor at j/N, by exchanging it with an unmarked point
of the sample or with another marked point. No loss at odd N or j-1.
-/
namespace Erdos1206.Concentration
noncomputable section
open Classical Partition Swap Half
variable {α β : Type}

/-- Complement the entire sample, including points outside P. -/
theorem reflect_count (P : α → Prop) (V : List α) (g : Nat → Prop) :
    mass 1 1 V (fun A => g (cnt P A)) =
    mass 1 1 V (fun A => g (cnt P V - cnt P A)) := by
  induction V generalizing g with
  | nil => rfl
  | cons x V ih =>
    rw [mass,mass]
    by_cases h : P x
    · simp only [cnt_cons_pos h,Nat.add_sub_add_right,Nat.one_mul]
      rw [ih g,ih (fun n => g (n+1)),Nat.add_comm]
      congr 1
      rw [← total_event,← total_event]
      apply Nat.le_antisymm <;> apply total_le <;> intro A s <;>
        have le : cnt P A ≤ cnt P V := s.countP_le <;>
        rw [show cnt P V + 1 - cnt P A = cnt P V - cnt P A + 1 by omega] <;> exact Nat.le_refl _
    · simp only [cnt_cons_neg h,ih g]

theorem lower_tail (P : α → Prop) {p q : Nat} (le : p ≤ q)
    (V : List α) (K M : Nat) (size : K + M = cnt P V) :
    mass 1 1 V (fun A => cnt P A ≤ K) * (p^K * q^M) ≤
      2 ^ out P V * (p+q) ^ cnt P V := by
  rw [reflect_count P V (fun n => n ≤ K),Nat.mul_comm (p^K),Nat.add_comm p]
  have e : (fun A => cnt P V - cnt P A ≤ K) = (fun A => M ≤ cnt P A) := by
    funext A; apply propext; omega
  rw [e]
  exact tail_le P le V M K (by omega)

theorem power_compare {p q a b n : Nat} (le : q ≤ p) (ab : a ≤ b) (bn : b ≤ n) :
    p^a * q^(n-a) ≤ p^b * q^(n-b) := by
  rw [show n-a = b-a+(n-b) by omega,Nat.pow_add,← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le (b-a))) ?_)
  rw [← Nat.pow_add,Nat.add_sub_of_le ab]
  exact Nat.le_refl _

private theorem incidence (I O : List β) (e : β → β → Bool) (d : Nat)
    (deg : ∀ i ∈ I, (O.filter (e i)).length = d) (f : β → Nat) :
    sum I (fun i => sum O (fun o => if e i o then f i else 0)) = d * sum I f := by
  rw [← Half.mul]
  apply congr_sum
  intro i hi
  unfold sum
  rw [sum_ite,deg i hi]

private theorem cross (I O : List β) (e : β → β → Bool) (a b p q : Nat)
    (di : ∀ i ∈ I, (O.filter (e i)).length = b)
    (do' : ∀ o ∈ O, (I.filter fun i => e i o).length = a)
    (f : β → Nat) (le : ∀ i ∈ I, ∀ o ∈ O, e i o = true →
      p*f i + q*f o ≤ q*f i + p*f o) :
    (a+b)*(p*sum I f + q*sum O f) ≤ (a*p+b*q)*(sum I f + sum O f) := by
  have one (u v : Nat) :
      sum I (fun i => sum O (fun o => if e i o then u*f i + v*f o else 0)) =
      b*(u*sum I f) + a*(v*sum O f) := by
    have d := incidence I O e b di (fun i => u*f i)
    have h := incidence O I (fun o i => e i o) a do' (fun o => v*f o)
    rw [transpose] at h
    rw [Half.mul I u f] at d
    rw [Half.mul O v f] at h
    rw [← d,← h,← Half.add]
    apply congr_sum
    intro i _
    rw [← Half.add]
    apply congr_sum
    intro o _
    by_cases t : e i o = true <;> simp [t]
  have h : b*(p*sum I f) + a*(q*sum O f) ≤ b*(q*sum I f) + a*(p*sum O f) := by
    rw [← one,← one]
    apply mono
    intro i hi
    apply mono
    intro o ho
    by_cases t : e i o = true
    · simpa only [t,↓reduceIte] using le i hi o ho t
    · simp [t]
  grind

/-- Count elements of C lying in the sample S. -/
def meets (C S : List α) := cnt (fun x => x ∈ S) C

def sliceWeight (p q : Nat) (C S : List α) := p^meets C S * q^(C.length - meets C S)

theorem meets_le (C S : List α) : meets C S ≤ C.length := by
  have := cnt_add_out (fun x => x ∈ S) C
  unfold meets; omega

private theorem score_cons (p q : Nat) (C S : List α) (y : α) :
    sliceWeight p q (y::C) S = (if y ∈ S then p else q) * sliceWeight p q C S := by
  have h := meets_le C S
  unfold sliceWeight meets
  rw [List.length_cons]
  by_cases t : y ∈ S
  · rw [cnt_cons_pos (P := fun x => x ∈ S) t,Nat.add_sub_add_right,Nat.pow_succ,ite_eq_left t]
    ac_rfl
  · unfold meets at h
    rw [cnt_cons_neg (P := fun x => x ∈ S) t,ite_eq_right t,
      show C.length+1-cnt (fun x => x ∈ S) C = C.length-cnt (fun x => x ∈ S) C+1 by omega,
      Nat.pow_succ]
    ac_rfl

private theorem move_score {y w : α} {i o C : List α} (hy : y ∉ C)
    (h : Move y w i o) (p q : Nat) :
    p*sliceWeight p q C i + q*sliceWeight p q C o ≤ q*sliceWeight p q C i + p*sliceWeight p q C o := by
  have ab : meets C i ≤ meets C o := by
    induction C with
    | nil => exact Nat.le_refl 0
    | cons x C ih =>
      simp only [List.mem_cons,not_or] at hy
      have := ih hy.2
      unfold meets cnt at *
      rw [List.countP_cons,List.countP_cons]
      by_cases yes : x ∈ i
      · have ho := (h.2.2 x).mpr (.inr ⟨Ne.symm hy.1,yes⟩)
        simp [yes,ho,this]
      · simp [yes]; exact Nat.le_add_right_of_le this
  rcases Nat.le_total q p with l|l
  · have s : sliceWeight p q C i ≤ sliceWeight p q C o := power_compare l ab (meets_le C o)
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
    have := Nat.mul_le_mul_left d s
    rw [e]; grind
  · have s : sliceWeight p q C o ≤ sliceWeight p q C i := by
      unfold sliceWeight
      rw [Nat.mul_comm (p^_),Nat.mul_comm (p^meets C i)]
      have b := meets_le C o
      have g := power_compare l (show C.length - meets C o ≤ C.length - meets C i by omega)
        (show C.length - meets C i ≤ C.length by omega)
      rwa [Nat.sub_sub_self (Nat.le_trans ab b),Nat.sub_sub_self b] at g
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
    have := Nat.mul_le_mul_left d s
    rw [e]; grind

variable [DecidableEq α] {V C : List α} {j : Nat}

theorem slice_moment (nd : V.Nodup) (nc : C.Nodup) (sub : C ⊆ V) (hj : j ≤ V.length)
    (p q : Nat) :
    V.length ^ C.length * sum (slices V j) (sliceWeight p q C) ≤
      (j*p+(V.length-j)*q) ^ C.length * (slices V j).length := by
  induction C with
  | nil =>
    have e : sliceWeight (α := α) p q [] = fun _ => 1 := by funext S; rfl
    simp [e,Half.const]
  | cons y C ih =>
    obtain ⟨hy,nc⟩ := List.nodup_cons.mp nc
    obtain ⟨yv,sub⟩ := List.cons_subset.mp sub
    let I := slice V j [y] []
    let O := slice V j [] [y]
    let f := sliceWeight p q C
    have di (i) (hi : i ∈ I) : (O.filter (exchange y i)).length = V.length-j :=
      out_degree nd (by simp) (by simp) (by simp) hi
    have do' (o) (ho : o ∈ O) : (I.filter fun i => exchange y i o).length = j :=
      in_degree nd (by simp) yv (by simp) ho
    have h := cross I O (exchange y) j (V.length-j) p q di do' f (by
      intro i _ o _ e
      obtain ⟨w,m⟩ := of_decide_eq_true (p := ∃ w, Move y w i o) e
      exact move_score hy m p q)
    rw [Nat.add_sub_of_le hj] at h
    let test := fun S : List α => decide (y ∈ S)
    have perm : (I ++ O).Perm (slices V j) := by
      have a : (slices V j).filter test = I := by
        unfold slices I slice; rw [List.filter_filter]
        congr 1; funext S; apply Bool.eq_iff_iff.mpr; simp [test,Away,and_comm]
      have b : (slices V j).filter (fun S => !test S) = O := by
        unfold slices O slice; rw [List.filter_filter]
        congr 1; funext S; apply Bool.eq_iff_iff.mpr; simp [test,Away,and_comm]
      rw [← a,← b]; exact List.filter_append_perm _ _
    have comb (g : List α → Nat) : sum (slices V j) g = sum I g + sum O g := by
      simpa only [sum,List.map_append,List.sum_append] using (perm.map g).sum_nat.symm
    have s : sum (slices V j) (sliceWeight p q (y::C)) = p*sum I f + q*sum O f := by
      rw [comb,← Half.mul,← Half.mul]
      congr 1
      · apply congr_sum
        intro i hi
        have m : y ∈ i := (mem_slice.mp hi).2.2.1 (.head _)
        rw [score_cons,ite_eq_left m]
      · apply congr_sum
        intro o ho
        have m : y ∉ o := (mem_slice.mp ho).2.2.2 y (.head _)
        rw [score_cons,ite_eq_right m]
    rw [← s,← comb] at h
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
    have e := Nat.mul_le_mul_left (j*p+(V.length-j)*q) (ih nc sub)
    simp only [f] at *
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans e (Nat.le_of_eq (by ac_rfl)))

/-- Both hypergeometric tails. Use the first alternative when p ≥ q,
and the second when p ≤ q. -/
theorem slice_tail (nd : V.Nodup) (nc : C.Nodup) (sub : C ⊆ V) (hj : j ≤ V.length)
    (p q K M : Nat) (size : K+M = C.length) (g : Nat → Prop)
    (side : ∀ a, g a → (q ≤ p ∧ K ≤ a) ∨ (p ≤ q ∧ a ≤ K)) :
    V.length ^ C.length * (((slices V j).filter fun S => decide (g (meets C S))).length *
      (p^K * q^M)) ≤ (j*p+(V.length-j)*q) ^ C.length * (slices V j).length := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (slice_moment nd nc sub hj p q)
  rw [← Half.const _ (p^K*q^M),filter_sum _ (fun S => g (meets C S))]
  apply mono
  intro S _
  by_cases t : g (meets C S)
  · rw [ite_eq_left t,sliceWeight]
    have b := meets_le C S
    rcases side _ t with ⟨le,k⟩|⟨le,k⟩
    · rw [show M = C.length-K by omega]
      exact power_compare le k b
    · rw [Nat.mul_comm (p^K),Nat.mul_comm (p^meets C S)]
      have h := power_compare le (show M ≤ C.length - meets C S by omega)
        (show C.length - meets C S ≤ C.length by omega)
      rwa [Nat.sub_sub_self b,show C.length-M = K by omega] at h
  · simp [t]

/-- Union bound on the same slice. The chosen container may depend
on the entire sample and on the independent subset. -/
theorem slice_cover (nd : V.Nodup) (hj : j ≤ V.length) (Cs : List (List α))
    (p q K M : Nat) (g : Nat → Prop)
    (valid : ∀ C ∈ Cs, C.Nodup ∧ C ⊆ V ∧ K+M = C.length)
    (side : ∀ a, g a → (q ≤ p ∧ K ≤ a) ∨ (p ≤ q ∧ a ≤ K)) :
    V.length ^ (K+M) * (((slices V j).filter fun S =>
      decide (∃ C ∈ Cs, g (meets C S))).length * (p^K*q^M)) ≤
      Cs.length * ((j*p+(V.length-j)*q) ^ (K+M) * (slices V j).length) := by
  induction Cs with
  | nil =>
    have z (L : List (List α)) : L.filter (fun _ => false) = [] := by induction L <;> simp_all
    simp [z]
  | cons C Cs ih =>
    obtain ⟨nc,sub,size⟩ := valid C (.head _)
    have h := slice_tail nd nc sub hj p q K M size g side
    rw [← size] at h
    have r := ih fun D hd => valid D (.tail _ hd)
    have u (L : List (List α)) :
        (L.filter fun S => decide (∃ D ∈ C::Cs, g (meets D S))).length ≤
        (L.filter fun S => decide (g (meets C S))).length +
        (L.filter fun S => decide (∃ D ∈ Cs, g (meets D S))).length := by
      induction L with
      | nil => simp
      | cons S L ind =>
        by_cases a : g (meets C S) <;> by_cases b : ∃ D ∈ Cs, g (meets D S) <;>
          simp [a,b] at ind ⊢ <;> omega
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (u _))) ?_
    rw [Nat.add_mul,Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add r h

end
end Erdos1206.Concentration
