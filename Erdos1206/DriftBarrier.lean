import Erdos1206.Half

/-! Integrated drift inequalities for unit and double jumps. A finite
nonnegative combination rules out gamma >= 13/20 at beta <= 1 on this
grid. All comparisons are cleared of denominators. -/
namespace Erdos1206.PrefixTree.DriftBarrier
open Half

def back (w : Nat → Nat) (k i : Nat) := if k ≤ i then w (i-k) else 0

private theorem shift (w f : Nat → Nat) (k n : Nat) :
    sum (List.range (n+k)) (fun i => back w k i * f i) =
    sum (List.range n) (fun i => w i * f (i+k)) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,List.range_zero,sum,List.map_nil,List.sum_nil]
    have eq : (List.range k).map (fun i => back w k i * f i) =
        (List.range k).map (fun _ => 0) := by
      exact List.map_congr_left fun i h => by
        simp [back,Nat.not_le_of_lt (List.mem_range.mp h)]
    rw [eq]
    exact (Half.const (List.range k) 0).trans (Nat.mul_zero _)
  | succ n ih =>
    rw [Nat.succ_add,List.range_succ,List.range_succ]
    simp only [sum,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero] at ih ⊢
    rw [ih]
    simp [back]

private theorem longer (f : Nat → Nat) {m n : Nat} (le : m ≤ n) :
    sum (List.range m) f ≤ sum (List.range n) f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  simp [sum,List.range_add]

private theorem jump (w f : Nat → Nat) (k n b : Nat) (hk : 0 < k) :
    sum (List.range (n+1)) (fun i => b * back w k i * f i) ≤
    sum (List.range n) (fun i => b * w i * f (i+k)) := by
  simp only [Nat.mul_assoc b,Half.mul]
  apply Nat.mul_le_mul_left
  rw [← shift w f k n]
  exact longer _ (by omega)

/-- Positive slack in the last column of a dual certificate forces
the last value of the potential to vanish. -/
theorem dual {n m b g : Nat} (pm : 0 < m) (w f : Nat → Nat) (stop : w n = 0)
    (cert : ∀ i ∈ List.range (n+1),
      (if i = n then 1 else 0) + 2*b*(m+i)*back w 1 i ≤
      (2*b*(m+i)+2*g)*w i + b*back w m i + b*back w (2*m) i)
    (drift : ∀ i ∈ List.range n,
      (2*b*(m+i)+2*g)*f i + b*f (i+m) + b*f (i+2*m) ≤ 2*b*(m+(i+1))*f (i+1)) :
    f n = 0 := by
  have ha := Half.mono (L := List.range (n+1)) (fun i hi => Nat.mul_le_mul_right (f i) (cert i hi))
  simp only [Nat.add_mul,Half.add] at ha
  have hb := Half.mono (L := List.range n) (fun i hi => Nat.mul_le_mul_right (w i) (drift i hi))
  simp only [Nat.add_mul,Half.add] at hb
  have mark : sum (List.range (n+1)) (fun i => (if i = n then 1 else 0) * f i) = f n := by
    rw [List.range_succ]
    have eq : (List.range n).map (fun i => (if i = n then 1 else 0) * f i) =
        (List.range n).map (fun _ => 0) := List.map_congr_left fun i hi => by
          simp [Nat.ne_of_lt (List.mem_range.mp hi)]
    simp [sum,eq]
    exact (Half.const (List.range n) 0).trans (Nat.mul_zero _)
  rw [mark] at ha
  have back1 : sum (List.range (n+1)) (fun i => 2*b*(m+i)*back w 1 i * f i) =
      sum (List.range n) (fun i => 2*b*(m+(i+1))*f (i+1)*w i) := by
    refine Eq.trans ?_ ((shift w (fun i => 2*b*(m+i)*f i) 1 n).trans ?_)
    · exact congr_sum fun i _ => by ac_rfl
    · exact congr_sum fun i _ => by ac_rfl
  rw [back1] at ha
  have same (q : Nat → Nat) :
      sum (List.range (n+1)) (fun i => q i*w i*f i) =
      sum (List.range n) (fun i => q i*f i*w i) := by
    rw [List.range_succ]
    have h : sum (List.range n) (fun i => q i*w i*f i) =
        sum (List.range n) (fun i => q i*f i*w i) := congr_sum fun i _ => by ac_rfl
    simp [sum,stop] at h ⊢
    exact h
  rw [same (fun i => 2*b*(m+i)),same (fun _ => 2*g)] at ha
  have j (k : Nat) (pk : 0 < k) :
      sum (List.range (n+1)) (fun i => b*back w k i * f i) ≤
      sum (List.range n) (fun i => b*f (i+k)*w i) :=
    Nat.le_trans (jump w f k n b pk) (Nat.le_of_eq (congr_sum fun i _ => by ac_rfl))
  have := j m pm
  have := j (2*m) (by omega)
  omega

private def weights : Array Nat := #[
  1000000,963173,929604,898854,870561,844425,820193,797651,776618,756938,
  738477,721117,704757,689308,674690,660834,632365,605839,581060,557859,
  536089,515620,496338,478143,460945,444665,429231,414580,400653,387399,
  374770,362724,341102,320836,301806,283907,267044,251134,236102,221882,
  208414,195643,183520,172001,161045,150615,140677,131200,122353,114084,
  106349,99106,92319,85954,79980,74370,69098,64142,59480,55092,
  50961,47071,43406,39952,36757,33802,31067,28537,26196,24030,
  22026,20173,18460,16878,15417,14069,12827,11683,10631,9665,
  8777,7962,7214,6527,5897,5319,4789,4303,3858,3451,
  3079,2740,2431,2149,1893,1660,1449,1257,1083,926,
  784,655,539,434,340,255,179,111,50]

private def weight (i : Nat) := weights[i]?.getD 0

/-- Mesh 1/16, beta = 1, gamma = 13/20. The integrated necessary
conditions fail even without the monotonicity and initial constraints. -/
theorem barrier (f : Nat → Nat) (pos : 0 < f 109)
    (drift : ∀ i < 109,
      (40*(16+i)+26)*f i + 20*f (i+16) + 20*f (i+32) ≤ 40*(16+(i+1))*f (i+1)) :
    False := by
  apply Nat.ne_of_gt pos
  apply dual (m := 16) (g := 13) (b := 20) (by decide) weight f (by decide)
  · intro i hi
    have c : (List.range 110).all (fun i => decide
      ((if i = 109 then 1 else 0) + 40*(16+i)*back weight 1 i ≤
        (40*(16+i)+26)*weight i + 20*back weight 16 i + 20*back weight 32 i)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp c i hi)
  exact fun i hi => drift i (List.mem_range.mp hi)

end Erdos1206.PrefixTree.DriftBarrier
