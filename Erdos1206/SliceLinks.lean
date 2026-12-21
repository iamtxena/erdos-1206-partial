import Erdos1206.NormLinks
import Erdos1206.SliceTail

/-!
Sampling disjoint rows without replacement, with some vertices already
required. After weighting the sample by any decreasing test of earlier
disjoint rows, the chance of containing the next row is at least its
ordinary falling-factorial probability. We use only exchange counts.
-/
namespace Erdos1206.SliceLinks
noncomputable section
open Classical Partition Swap Half
variable {α : Type} {V R E : List α} {j : Nat}

/-- Descending factorial, with zero factors allowed. -/
def fall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => n * fall (n-1) k

def W (V : List α) (j : Nat) (R : List α) (f : List α → Nat) :=
  sum (slice V j R []) f

theorem W_test (V : List α) (j : Nat) (E R : List α) (f : List α → Nat) :
    W V j (E ++ R) f = W V j R (fun S => if E ⊆ S then f S else 0) := by
  have eq : slice V j (E ++ R) [] = (slice V j R []).filter fun S => decide (E ⊆ S) := by
    unfold slice
    rw [List.filter_filter]
    congr 1; funext S; apply Bool.eq_iff_iff.mpr
    simp [Away]; grind
  unfold W
  rw [eq, filter_sum]

theorem point (nd : V.Nodup) (nr : R.Nodup) {y : α} (yv : y ∈ V) (yr : y ∉ R)
    (f : List α → Nat) (dec : ∀ w i o, Move y w i o → f o ≤ f i) :
    (j-R.length)*W V j R f ≤ (V.length-R.length)*W V j (y::R) f := by
  let I := slice V j (y::R) []
  let O := slice V j R [y]
  have di (i) (hi : i ∈ I) : (O.filter (exchange y i)).length = V.length-j :=
    out_degree nd (by simp) (by simp) yr hi
  have do' (o) (ho : o ∈ O) : (I.filter fun i => exchange y i o).length = j-R.length :=
    in_degree nd nr yv (by simp) ho
  have edge : (j-R.length)*sum O f ≤ (V.length-j)*sum I f := by
    have lhs : (j-R.length)*sum O f =
        sum O (fun o => sum I (fun i => if exchange y i o then f o else 0)) := by
      rw [← Half.mul]
      apply congr_sum
      intro o ho
      unfold sum
      rw [sum_ite,do' o ho]
    have rhs : (V.length-j)*sum I f =
        sum I (fun i => sum O (fun o => if exchange y i o then f i else 0)) := by
      rw [← Half.mul]
      apply congr_sum
      intro i hi
      unfold sum
      rw [sum_ite,di i hi]
    rw [lhs,rhs,transpose]
    apply mono
    intro i _
    apply mono
    intro o _
    split
    · rename_i h
      obtain ⟨w,m⟩ := of_decide_eq_true (p := ∃ w, Move y w i o) h
      exact dec w i o m
    · exact Nat.le_refl _
  have split : W V j R f = sum I f + sum O f := by
    have a : (slice V j R []).filter (fun S => decide (y ∈ S)) = I := by
      unfold I slice; rw [List.filter_filter]
      congr 1; funext S; apply Bool.eq_iff_iff.mpr; simp [Away]; grind
    have b : (slice V j R []).filter (fun S => !decide (y ∈ S)) = O := by
      unfold O slice; rw [List.filter_filter]
      congr 1; funext S; apply Bool.eq_iff_iff.mpr; simp [Away]; grind
    have h := List.filter_append_perm (fun S : List α => decide (y ∈ S)) (slice V j R [])
    rw [a,b] at h
    simpa only [W,sum,List.map_append,List.sum_append] using (h.map f).sum_nat.symm
  by_cases hj : j ≤ V.length
  · rw [split,Nat.mul_add]
    rcases Nat.le_total R.length j with h|h
    · exact Nat.le_trans (Nat.add_le_add_left edge _) (Nat.le_of_eq (by
        rw [← Nat.add_mul,show j-R.length+(V.length-j) = V.length-R.length by omega]; rfl))
    · simp [Nat.sub_eq_zero_of_le h]
  · have empty : slice V j R [] = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro S hs
      obtain ⟨m,l,_⟩ := mem_slice.mp hs
      exact hj (l ▸ (sublist_sets m).length_le)
    simp [W,empty,sum]

/-- Force every point of E. The tilt need only be monotone under moves
out of E, even if it is far from constant on the slice. -/
theorem force (nd : V.Nodup) (nr : R.Nodup) (ne : E.Nodup) (sub : E ⊆ V)
    (away : Away E R) (f : List α → Nat)
    (dec : ∀ y ∈ E, ∀ w i o, Move y w i o → f o ≤ f i) :
    fall (j-R.length) E.length * W V j R f ≤
      fall (V.length-R.length) E.length * W V j (E ++ R) f := by
  induction E generalizing R with
  | nil => simp [fall]
  | cons y E ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp ne
    obtain ⟨yv,sub⟩ := List.cons_subset.mp sub
    have yr := away y (.head _)
    have h := point (j := j) nd nr yv yr f (dec y (.head _))
    have step := ih (List.nodup_cons.mpr ⟨yr,nr⟩) n sub (fun x hx m =>
      (List.mem_cons.mp m).elim (fun e => out (e ▸ hx)) (away x (.tail _ hx)))
      (fun x hx => dec x (.tail _ hx))
    have e : W V j ((y::E) ++ R) f = W V j (E ++ y::R) f := by
      unfold W slice; congr 2; funext S; apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,List.append_subset,List.cons_subset]; grind
    simp only [List.length_cons,← Nat.sub_sub] at step
    rw [List.length_cons,fall,fall,e]
    rw [Nat.mul_right_comm, Nat.mul_assoc _ (fall _ E.length) (W _ _ _ _)]
    refine Nat.le_trans (Nat.mul_le_mul_right _ h) ?_
    rw [Nat.mul_right_comm, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ step

def score (p q : Nat) (G : List (List α)) (S : List α) :=
  ((G.map fun e => if e ⊆ S then q else p)).prod

theorem score_move {p q : Nat} (le : q ≤ p) {G : List (List α)}
    {y w : α} {i o : List α} (hy : y ∉ G.flatten) (m : Move y w i o) :
    score p q G o ≤ score p q G i := by
  induction G with
  | nil => exact Nat.le_refl _
  | cons e G ih =>
    rw [List.flatten_cons,List.mem_append,not_or] at hy
    simp only [score,List.map_cons,List.prod_cons]
    refine Nat.mul_le_mul ?_ (ih hy.2)
    by_cases h : e ⊆ i
    · have a : e ⊆ o := fun x hx => (m.2.2 x).mpr (.inr ⟨fun u => hy.1 (u ▸ hx),h hx⟩)
      simp [h,a]
    · simp [h]; split <;> omega

private theorem scale {d b f g h p q : Nat}
    (low : d * f ≤ b * g) (eq : h + (p-q)*g = p*f) :
    b*h ≤ (p*b-(p-q)*d)*f := by
  have aux := Nat.mul_le_mul_left (p-q) low
  have u : b*h + (p-q)*d*f ≤ p*b*f := by
    calc
      _ = b*h + (p-q)*(d*f) := by ac_rfl
      _ ≤ b*h + (p-q)*(b*g) := Nat.add_le_add_left aux _
      _ = b*(h+(p-q)*g) := by rw [Nat.mul_add]; ac_rfl
      _ = p*b*f := by rw [eq]; ac_rfl
  rw [Nat.sub_mul]; omega

/-- Product moment for the lower tail of the number of retained rows.
For q ≤ p, divide by p^|G| and the slice size to use q/p per hit. -/
theorem moment (nd : V.Nodup) (nr : R.Nodup) {p q : Nat} (le : q ≤ p)
    {G : List (List α)} {k : Nat} (disj : G.flatten.Nodup)
    (valid : ∀ e ∈ G, e ⊆ V ∧ Away e R ∧ e.length = k) :
    (fall (V.length-R.length) k)^G.length * W V j R (score p q G) ≤
    (p*fall (V.length-R.length) k-(p-q)*fall (j-R.length) k)^G.length *
      (slice V j R []).length := by
  induction G with
  | nil =>
    have e : score (α := α) p q [] = fun _ => 1 := rfl
    simp [W,e,Half.const]
  | cons e G ih =>
    rw [List.flatten_cons,List.nodup_append] at disj
    obtain ⟨ne,ng,d⟩ := disj
    obtain ⟨sub,away,len⟩ := valid e (.head _)
    have h := force (j := j) nd nr ne sub away (score p q G)
      (fun y hy _ _ _ m => score_move le (fun a => d y hy y a rfl) m)
    rw [len] at h
    have eq : W V j R (score p q (e::G)) + (p-q)*W V j (e++R) (score p q G)
        = p*W V j R (score p q G) := by
      rw [W_test]
      unfold W
      rw [← Half.mul,← Half.mul,← Half.add]
      apply congr_sum
      intro S _
      by_cases yes : e ⊆ S
      · simp only [score,List.map_cons,List.prod_cons,yes,↓reduceIte]
        rw [← Nat.add_mul,Nat.add_sub_of_le le]
      · simp [score,yes]
    have step := scale h eq
    have tail := ih ng (fun a ha => valid a (.tail _ ha))
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ step) ?_
    rw [Nat.mul_left_comm, Nat.mul_comm (_ ^ G.length) (_ - _), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ tail

theorem missed (nd : V.Nodup) (nr : R.Nodup)
    {G : List (List α)} {k : Nat} (disj : G.flatten.Nodup)
    (valid : ∀ e ∈ G, e ⊆ V ∧ Away e R ∧ e.length = k)
    (test : Event α) (avoid : ∀ S, test S → free G S) :
    (fall (V.length-R.length) k)^G.length *
      ((slice V j R []).filter fun S => decide (test S)).length ≤
    (fall (V.length-R.length) k-fall (j-R.length) k)^G.length *
      (slice V j R []).length := by
  have h := moment (j := j) nd nr (p := 1) (q := 0) (by decide) disj valid
  simp only [Nat.sub_zero,Nat.one_mul] at h
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) h
  rw [← Nat.mul_one ((List.filter _ _).length),← Half.const,filter_sum]
  apply mono
  intro S _
  split
  · rename_i pass
    have good := avoid S pass
    suffices score 1 0 G S = 1 by omega
    unfold score
    have eq : (G.map fun e => if e ⊆ S then 0 else 1) = G.map fun _ => 1 := by
      apply List.map_congr_left
      intro e he
      simp [good e he]
    rw [eq]; clear valid disj avoid good h; induction G <;> simp_all
  · exact Nat.zero_le _

end
end Erdos1206.SliceLinks

namespace Erdos1206.NormLinks
noncomputable section
open Classical Partition Swap SliceLinks

/-- Uniform j-sampling, conditional on keeping z. Each possible completion
has probability (j-1)₃/(|V|-1)₃. The complement probabilities multiply
as an upper bound without any conditioning penalty. -/
theorem isolate_slice {z : Nat} (pz : 0 < z) {L : List Point}
    (atZ : ∀ P ∈ L, P.row.b = z) (sort : L.Pairwise earlier)
    {V : List Nat} (nd : V.Nodup) (sub : ∀ x, 0 < x → x ≤ z → x ∈ V)
    (j : Nat) :
    (fall (V.length-1) 3)^L.length *
      ((slice V j [z] []).filter fun S => decide (isolated z S)).length ≤
    (fall (V.length-1) 3-fall (j-1) 3)^L.length * (slice V j [z] []).length := by
  obtain ⟨flat,good⟩ := matching pz atZ sort
  let G := L.map Point.tail
  have n : G.flatten.Nodup := by simpa [G,List.flatMap_def] using flat
  have h : ∀ e ∈ G, e ⊆ V ∧ Away e [z] ∧ e.length = 3 := by
    intro e he
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp he
    obtain ⟨pa,ac,cd,db,_,_⟩ := good P hP
    have eq := atZ P hP
    refine ⟨?_,?_,rfl⟩
    · intro x hx
      simp only [Point.tail,List.mem_cons,List.not_mem_nil,or_false] at hx
      exact sub x (by omega) (by omega)
    · intro x hx
      simp only [Point.tail,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      omega
  have avoid : ∀ S, isolated z S → free G S := by
    intro S iso e he
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp he
    exact iso P.row (good P hP) (atZ P hP)
  simpa only [G,List.length_map,List.length_singleton] using
    (missed (j := j) nd (by simp) n h _ avoid)

end
end Erdos1206.NormLinks
