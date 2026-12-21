import Erdos1206.DriftBarrier

/-! # A ceiling for the split jump set {1, 9/5}

R141 §3 proves the drift inequality (525) for jumps `1` and `9/5` at
`gamma = 13/20` (`FastDrift.scalar`), giving exponent `13/20` in (510),(511).
R141 §5 shows the *old* jumps `1,2` cannot reach `gamma = 123/200`.

Here is the analogous obstruction for the **new** jump set.  Integrating
`d/dv ((beta+v) phi(v)) >= gamma phi(v) + (1/2) sum_l phi(v+l)` over a mesh
cell `[i/m,(i+1)/m]` and bounding each integral below by its left endpoint
gives, for `beta <= 1`, `gamma = g/b`, nondecreasing `phi >= 0`,
`f i = phi (i/m)`:

  `(2b(m+i)+2g) f i + b f (i+k1) + b f (i+k2) <= 2b(m+i+1) f (i+1)`,

where `k1 = m` and `k2 = (9/5) m` are the two jumps on the mesh.
`dual_jumps` turns any nonnegative dual certificate for this family into
`f n = 0`.  `split_ceiling` exhibits such a certificate at mesh `1/20` and
`gamma = 69/100`, so **no** potential of this shape reaches `69/100`.
Together with `FastDrift.scalar` the scalar method for jumps `1,9/5`
lives in `[13/20, 69/100)`. -/
namespace Erdos1206.PrefixTree.SplitBarrier
open Half DriftBarrier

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

/-- Dual certificate for a mesh drift family with **arbitrary** jump offsets
`k1,k2`.  Positive slack in the last column forces the last value to vanish. -/
theorem dual_jumps {n m b g k1 k2 : Nat} (p1 : 0 < k1) (p2 : 0 < k2)
    (w f : Nat → Nat) (stop : w n = 0)
    (cert : ∀ i ∈ List.range (n+1),
      (if i = n then 1 else 0) + 2*b*(m+i)*back w 1 i ≤
      (2*b*(m+i)+2*g)*w i + b*back w k1 i + b*back w k2 i)
    (drift : ∀ i ∈ List.range n,
      (2*b*(m+i)+2*g)*f i + b*f (i+k1) + b*f (i+k2) ≤ 2*b*(m+(i+1))*f (i+1)) :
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
  have := j k1 p1
  have := j k2 p2
  omega

private def ws : Array Nat := #[
10000000,9681882,9387458,9114037,8859332,8621382,8398499,8189219,7992267,7806526,
  7631013,7464860,7307297,7157638,7015270,6879643,6750263,6626685,6508505,6395357,
  6164028,5945892,5739840,5544887,5360156,5184862,5018300,4859835,4708892,4564952,
  4427542,4296232,4170629,4050373,3935135,3824612,3630326,3445559,3269628,3101916,
  2942879,2791895,2648402,2511890,2381895,2257992,2139794,2026945,1919118,1816012,
  1717350,1622876,1532352,1445558,1362291,1282361,1206967,1135806,1068600,1005095,
  945050,888245,834476,783555,735308,689576,646210,605072,566033,528975,
  493787,460366,429090,399828,372457,346863,322929,300546,279614,260040,
  241738,224628,208637,193697,179743,166717,154563,143229,132667,122832,
  113683,105180,97277,89934,83111,76773,70886,65420,60347,55640,
  51275,47228,43479,40008,36797,33828,31085,28554,26219,24065,
  22079,20248,18560,17004,15571,14251,13036,11918,10889,9943,
  9074,8275,7542,6869,6251,5684,5164,4688,4251,3851,
  3485,3150,2843,2563,2307,2073,1859,1664,1486,1324,
  1176,1041,918,806,705,613,529,453,384,321,
  264,213,167,125,87,53,22
]

private def wt (i : Nat) := ws[i]?.getD 0

set_option maxRecDepth 8000 in

/-- Mesh 1/20, `beta = 1`, jumps `1` and `9/5` (offsets 20 and 36),
`gamma = 69/100`.  No nondecreasing nonnegative potential satisfies the
integrated drift conditions: the certificate `wt` kills `f 157`. -/
theorem split_ceiling (f : Nat → Nat) (pos : 0 < f 157)
    (drift : ∀ i < 157,
      (200*(20+i)+138)*f i + 100*f (i+20) + 100*f (i+36) ≤ 200*(20+(i+1))*f (i+1)) :
    False := by
  apply Nat.ne_of_gt pos
  apply dual_jumps (m := 20) (g := 69) (b := 100) (k1 := 20) (k2 := 36)
    (by decide) (by decide) wt f (by decide)
  · intro i hi
    have c : (List.range 158).all (fun i => decide
      ((if i = 157 then 1 else 0) + 200*(20+i)*back wt 1 i ≤
        (200*(20+i)+138)*wt i + 100*back wt 20 i + 100*back wt 36 i)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp c i hi)
  exact fun i hi => drift i (List.mem_range.mp hi)

end Erdos1206.PrefixTree.SplitBarrier
