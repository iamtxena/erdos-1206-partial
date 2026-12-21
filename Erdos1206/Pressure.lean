import Erdos1206.Occupancy

/-!
Two entropy bounds using only powers of natural numbers. The first is
the edge isoperimetric inequality for a downset in the Boolean cube.
The second controls the partition loss at a vertex in terms of its
occupation count and its excess over the sharp threshold 7/15.
-/
namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type}

private theorem mix_pow {a b : Nat} (le : b ≤ a) :
    2^(2*b) * (a^a * b^b) ≤ (a+b)^(a+b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have sq : 2^2 * ((b+d)*b) ≤ (b+d+b)^2 := by grind
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left sq b)
    (Nat.pow_le_pow_left (show b+d ≤ b+d+b by omega) d)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at h
  rw [show 2*b+d = b+d+b by omega] at h
  rw [Nat.pow_add (b+d) b d]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h

private def weight (V : List α) (g : Event α) :=
  total V fun A => if g A then A.length else 0

private theorem iso (V : List α) (g : Event α) (down : Down g) :
    2^(2*weight V g) ≤ (mass 1 1 V g)^(mass 1 1 V g) := by
  induction V generalizing g with
  | nil => by_cases h : g [] <;> simp [weight,total,mass,h]
  | cons x V ih =>
    let f : Event α := fun A => g (x::A)
    have d : Down f := fun _ _ sub => down (List.cons_subset_cons _ sub)
    have le : mass 1 1 V f ≤ mass 1 1 V g :=
      mass_mono 1 1 V (fun A => down (List.subset_cons_of_subset _ (List.Subset.refl _)))
    have eq : weight (x::V) g = weight V g + (weight V f + mass 1 1 V f) := by
      rw [weight,total,weight,weight,← total_event,Nat.add_right_inj,← total_add]
      congr 1
      funext A
      by_cases h : f A <;> simp [show g (x::A) = f A from rfl,h]
    have h := Nat.mul_le_mul_left (2^(2*mass 1 1 V f)) (Nat.mul_le_mul (ih g down) (ih f d))
    rw [eq,mass,Nat.one_mul,Nat.one_mul]
    rw [← Nat.pow_add,← Nat.pow_add] at h
    exact Nat.le_trans (Nat.le_of_eq (congrArg (fun n => 2^n) (by omega)))
      (Nat.le_trans h (mix_pow le))

/-- The expected size under the uniform law is at most half the
base-two logarithm of the number of admissible states. -/
theorem used_isoperimetric (V : List α) (F : List (List α)) :
    2^(2*used V F) ≤ (Z 1 1 V F)^(Z 1 1 V F) :=
  iso V (free F) (free_down F)

private theorem pair_balance {x y c : Nat} (l : x ≤ c) (h : c ≤ y) :
    x*y ≤ c*(x+y-c) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show x+(c+d)-c = x+d by omega,Nat.mul_add,Nat.mul_add,Nat.mul_comm x c]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right d l) _

/-- Two-point arithmetic/geometric mean. Balance the extra factor r
against a factor on the opposite side of the mean and remove one c. -/
private theorem mix_aux (a b c : Nat) (l : a ≤ c) (h : c ≤ b)
    (i j r : Nat) (eq : i*a+j*b+r = (i+j+1)*c) :
    a^i*b^j*r ≤ c^(i+j+1) := by
  by_cases lo : r < c
  · cases j with
    | zero =>
      have := Nat.mul_le_mul_left i l
      simp only [Nat.zero_mul,Nat.add_zero,Nat.succ_mul] at eq
      omega
    | succ j =>
      have p := pair_balance (Nat.le_of_lt lo) h
      rw [Nat.succ_mul,Nat.add_succ i j,Nat.succ_mul] at eq
      have q := mix_aux a b c l h i j (r+b-c) (by omega)
      rw [Nat.pow_succ b,Nat.add_succ i j,Nat.pow_succ c (i+j+1)]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
        (Nat.le_trans (Nat.mul_le_mul_left (a^i*b^j) p)
          (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right c q)))
  · cases i with
    | zero =>
      have := Nat.mul_le_mul_left j h
      simp only [Nat.zero_mul,Nat.zero_add,Nat.succ_mul] at eq
      have e : r = c := by omega
      by_cases z : j = 0
      · simp [e,z]
      have bc : b = c := by
        have := Nat.le_of_mul_le_mul_left (show j*b ≤ j*c by omega) (by omega : 0 < j)
        omega
      simp [bc,e,Nat.pow_succ]
    | succ i =>
      have p := pair_balance l (Nat.le_of_not_gt lo)
      rw [Nat.succ_mul,Nat.succ_add,Nat.succ_mul] at eq
      have q := mix_aux a b c l h i j (a+r-c) (by omega)
      rw [Nat.pow_succ a,Nat.succ_add,Nat.pow_succ c (i+j+1)]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
        (Nat.le_trans (Nat.mul_le_mul_left (a^i*b^j) p)
          (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right c q)))
termination_by i+j

private theorem interpolate {a b d p q i j z t : Nat}
    (pd : 0 < d) (pt : 0 < t)
    (lo : a*z ≤ d*t) (hi : d*t ≤ b*z) (eq : i*(a*z)+j*(b*z) = (i+j)*(d*t))
    (left : d^100 ≤ 2^p*a^100) (right : d^100 ≤ 2^q*b^100) :
    z^(100*(i+j)) ≤ 2^(p*i+q*j)*t^(100*(i+j)) := by
  have am := mix_aux _ _ _ lo hi i j (d*t) (by rw [eq,Nat.succ_mul])
  rw [Nat.pow_succ _ (i+j)] at am
  have gm := Nat.le_of_mul_le_mul_right am (Nat.mul_pos pd pt)
  have f (x y : Nat) (hx : d^100 ≤ 2^y*x^100) (n : Nat) :
      (d*z)^(100*n) ≤ 2^(y*n)*(x*z)^(100*n) := by
    have u := Nat.pow_le_pow_left (Nat.mul_le_mul_right (z^100) hx) n
    rw [← Nat.mul_pow,Nat.mul_assoc,← Nat.mul_pow,Nat.mul_pow _ _ n,
      ← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at u
    exact u
  have prod := Nat.mul_le_mul (f a p left i) (f b q right j)
  rw [← Nat.pow_add,← Nat.mul_add,Nat.mul_mul_mul_comm,← Nat.pow_add,
    Nat.mul_comm 100 i,Nat.mul_comm 100 j,Nat.pow_mul _ i,Nat.pow_mul _ j,← Nat.mul_pow] at prod
  have e := Nat.le_trans prod (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gm 100))
  rw [← Nat.pow_mul,Nat.mul_comm (i+j),Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm (2^_)] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.pow_pos pd)

end
end Erdos1206.Partition

namespace Erdos1206.Partition
noncomputable section
open Classical

/-- Sharp at h = 0 and h = z/2. This is the convex chord bound with
break point 7/15 in multiplicative form. -/
theorem loss_power {z h t : Nat} (pz : 0 < z) (half : 2*h ≤ z) (split : t+h = z) :
    z^(40*z) ≤ 2^(78*h + 2*(15*h-7*z)) * t^(40*z) := by
  by_cases low : 15*h ≤ 7*z
  · have u := interpolate (a := 8) (b := 15) (d := 15) (p := 91) (q := 0)
      (i := 15*h) (j := 7*z-15*h) (z := z) (t := t) (by decide)
      (by omega) (by omega) (by omega) (by
        rw [Nat.add_sub_of_le low]
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le low
        rw [hk,Nat.add_sub_cancel_left]
        grind) (by decide) (by decide)
    rw [Nat.add_sub_of_le low] at u
    apply (Nat.pow_le_pow_iff_left (by decide : 35 ≠ 0)).mp
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
    rw [show 40*z*35 = 100*(7*z)*2 by omega,
        show (78*h + 2*(15*h-7*z))*35 = (91*(15*h)+0*(7*z-15*h))*2 by omega]
    simpa only [Nat.mul_pow,← Nat.pow_mul] using Nat.pow_le_pow_left u 2
  · have u := interpolate (a := 15) (b := 16) (d := 30) (p := 100) (q := 91)
      (i := 30*h-14*z) (j := 15*z-30*h) (z := z) (t := t) (by decide)
      (by omega) (by omega) (by omega) (by
        have i : (30*h-14*z)+14*z = 30*h := by omega
        have j : (15*z-30*h)+30*h = 15*z := by omega
        rw [show (30*h-14*z)+(15*z-30*h) = z by omega]
        grind) (by decide) (by decide)
    rw [show (30*h-14*z)+(15*z-30*h) = z by omega] at u
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
    rw [show 40*z*5 = 100*z*2 by omega,
        show (78*h + 2*(15*h-7*z))*5 = (100*(30*h-14*z)+91*(15*z-30*h))*2 by omega]
    simpa only [Nat.mul_pow,← Nat.pow_mul] using Nat.pow_le_pow_left u 2

def bits (D z : Nat) := (z^D).log2

private theorem read_power {z t i j k : Nat} (pz : 0 < z)
    (bound : z^i ≤ 2^k*t^j) (D : Nat) :
    i * bits D z ≤ k*D + j*(bits D t+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have l := Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (n := D) pz))) i
  have r := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := t^D))) j
  have h := Nat.pow_le_pow_left bound D
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm i D,
    Nat.mul_comm j D,Nat.pow_mul _ D,Nat.pow_mul _ D] at h
  rw [Nat.pow_add,Nat.mul_comm i,Nat.mul_comm j,Nat.pow_mul,Nat.pow_mul 2 (bits D t+1) j]
  exact Nat.le_trans l (Nat.le_trans h (Nat.mul_le_mul_left _ r))

variable {α : Type} {V : List α} {F : List (List α)}

theorem used_bits (D : Nat) (V : List α) (F : List (List α)) :
    2*used V F * D ≤ Z 1 1 V F * (bits D (Z 1 1 V F)+1) := by
  have h := Nat.pow_le_pow_left (used_isoperimetric V F) D
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm _ D,Nat.mul_comm (Z _ _ _ _) D,
    Nat.pow_mul _ D (Z _ _ _ _)] at h
  rw [Nat.mul_comm _ D,Nat.mul_comm (Z _ _ _ _)]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul 2 _ (Z _ _ _ _)]
  exact Nat.le_trans h (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)

theorem erase_count [DecidableEq α] {x : α} (nd : V.Nodup) (hx : x ∈ V) (F : List (List α)) :
    Z 1 1 (V.erase x) F + hit 1 1 V F [x] = Z 1 1 V F := by
  have aux (W : List α) (g : Event α) (n : W.Nodup) (m : x ∈ W) :
      mass 1 1 W (fun A => x ∉ A ∧ g A) = mass 1 1 (W.erase x) g := by
    induction W generalizing g with
    | nil => simp at m
    | cons y W ih =>
      obtain ⟨out,n⟩ := List.nodup_cons.mp n
      by_cases eq : y = x
      · subst y
        have a (g : Event α) (U : List α) (o : x ∉ U) :
            mass 1 1 U (fun A => x ∉ A ∧ g A) = mass 1 1 U g := by
          induction U generalizing g with
          | nil => simp [mass]
          | cons z U step =>
            simp only [List.mem_cons,not_or] at o
            simp only [mass,List.mem_cons,o.1,false_or,step _ o.2]
        have zero (U : List α) : mass 1 1 U (fun _ => False) = 0 := by
          induction U <;> simp_all [mass]
        simp [mass,a _ W out,zero]
      · have ne := Ne.symm eq
        have t := (List.mem_cons.mp m).resolve_left ne
        rw [List.erase_cons_tail (by simpa using eq)]
        simp only [mass,List.mem_cons,ne,false_or,ih _ n t]
  have sp := split 1 1 V (free F) (x ∈ ·)
  rw [aux _ _ nd hx] at sp
  simpa only [Z,hit,List.cons_subset,List.nil_subset,and_true] using sp

theorem used_hits [DecidableEq α] (nd : V.Nodup) (F : List (List α)) :
    (V.map (fun x => hit 1 1 V F [x])).sum = used V F := by
  have eq := total_hits V F (V.map fun x => [x])
  rw [List.map_map] at eq
  refine Eq.trans eq.symm ?_
  unfold used
  have len (A : List α) (sub : A.Sublist V) :
      ((V.map fun x => [x]).filter fun e => decide (e ⊆ A)).length = A.length := by
    let B := V.filter fun x => decide (x ∈ A)
    have mem (x) : x ∈ B ↔ x ∈ A := by
      exact ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
         fun h => List.mem_filter.mpr ⟨sub.subset h,decide_eq_true h⟩⟩
    have e : B.length = A.length := Nat.le_antisymm
      ((show B.Nodup from nd.filter _).length_le_of_subset (fun x h => (mem x).mp h))
      ((sub.nodup nd).length_le_of_subset (fun x h => (mem x).mpr h))
    rw [List.filter_map,List.length_map,← e]
    unfold B
    congr 2
    funext x
    simp
  exact Nat.le_antisymm (total_le V fun A s => by rw [len A s]; exact Nat.le_refl _)
    (total_le V fun A s => by rw [len A s]; exact Nat.le_refl _)

end
end Erdos1206.Partition

namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type}

def excess (V : List α) (F : List (List α)) (x : α) :=
  2 * (15*hit 1 1 V F [x] - 7*Z 1 1 V F)

/-- A finite precision version of j times pressure, before division. -/
def info (D : Nat) (F : List (List α)) (V : List α) := bits D (Z 1 1 V F)

/-- The offset absorbs the rounding losses in one step. D is free. -/
def rate (D : Nat) (F : List (List α)) (V : List α) :=
  info D F V / V.length - 80*V.length

variable {V : List α} {F : List (List α)}

theorem rate_le (D : Nat) (F : List (List α)) (V : List α) : rate D F V ≤ D := by
  by_cases emp : V.length = 0
  · simp [rate,emp]
  have z : Z 1 1 V F ≤ 2^V.length := Nat.le_trans
    (mass_mono 1 1 V (g := free F) (h := fun _ => True) (fun _ _ => trivial))
    (Nat.le_of_eq (full 1 1 V))
  have b : info D F V ≤ D*V.length := by
    by_cases zero : (Z 1 1 V F)^D = 0
    · simp [info,bits,zero]
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.le_trans (Nat.log2_self_le zero) (Nat.pow_le_pow_left z D)
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.div_mul_le_self _ _) b) (Nat.pos_of_ne_zero emp))

theorem rate_lower {B : List α} (nd : B.Nodup) (sub : B ⊆ V) (ok : free F B)
    (D : Nat) (n : 0 < V.length) :
    B.length * D ≤ V.length * (rate D F V + 80*V.length + 1) := by
  have p := subsets_lower nd sub ok
  have b : B.length * D ≤ info D F V :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) p)))).mpr
      (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left p D)
  exact Nat.le_trans b (Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ _ n))
    (Nat.mul_le_mul_left _ (by unfold rate; omega)))

private theorem rate_upper (D : Nat) (F : List (List α)) (V : List α) :
    info D F V + 1 ≤ V.length * (rate D F V + 80*(V.length+1)) + 1 := by
  cases V with
  | nil =>
    simp only [info,bits,Z,mass,List.length_nil,Nat.zero_mul]
    split <;> cases D <;> simp
  | cons x V =>
    have h := Nat.lt_mul_div_succ (info D F (x::V)) (by simp : 0 < (x::V).length)
    exact Nat.le_trans h (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (by unfold rate; omega)))

variable [DecidableEq α]

private theorem raw_step (nd : V.Nodup) (pz : 0 < Z 1 1 V F) (D : Nat) (L : List α)
    (sub : L ⊆ V) :
    L.length * (40*Z 1 1 V F * info D F V) ≤
      D * (78*(L.map fun x => hit 1 1 V F [x]).sum + (L.map (excess V F)).sum) +
      40*Z 1 1 V F * (L.map fun x => info D F (V.erase x)+1).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,sub⟩ := List.cons_subset.mp sub
    have half : 2*hit 1 1 V F [x] ≤ Z 1 1 V F := by
      simpa using upper 1 1 nd (e := [x]) (by simp) (by simp [hx]) F
    have h := read_power pz (loss_power pz half (erase_count nd hx F)) D
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    specialize ih sub
    unfold excess info at *
    grind

private theorem next_rates (V L : List α) (D : Nat) (F : List (List α)) (sub : L ⊆ V) :
    (L.map fun x => info D F (V.erase x)+1).sum ≤
      (V.length-1) * ((L.map fun x => rate D F (V.erase x)).sum + L.length*(80*V.length))
      + L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,sub⟩ := List.cons_subset.mp sub
    have h := rate_upper D F (V.erase x)
    rw [List.length_erase_of_mem hx, Nat.sub_add_cancel (List.length_pos_of_mem hx)] at h
    specialize ih sub
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons]
    grind

/-- Finite form of the pressure recurrence with a common score
denominator W. The score can be the count of high vertices, or the
doubled mean number of isolated vertices on the restriction. -/
theorem rate_step {W s : Nat} (nd : V.Nodup) (pz : 0 < Z 1 1 V F)
    (pay : W*(V.map (excess V F)).sum ≤ Z 1 1 V F * s) (D : Nat) :
    W*V.length*(1+40*(V.length-1))*rate D F V ≤
      40*W*(V.length-1)*(V.map fun x => rate D F (V.erase x)).sum + D*s := by
  by_cases zero : rate D F V = 0
  · simp [zero]
  have n : 1 ≤ V.length := by
    cases V with
    | nil => simp [rate] at zero
    | cons => simp
  have pos : 0 < V.length := n
  have l : V.length*(rate D F V + 80*V.length) ≤ info D F V := by
    have eq : rate D F V + 80*V.length = info D F V / V.length := by unfold rate at *; omega
    rw [eq]
    exact Nat.mul_div_le _ _
  have h := raw_step nd pz D V (List.Subset.refl _)
  rw [used_hits nd F] at h
  have u := Nat.mul_le_mul_left 39 (used_bits D V F)
  have a : V.length * (40*Z 1 1 V F * info D F V) ≤
      39 * (Z 1 1 V F * (info D F V + 1)) + D*(V.map (excess V F)).sum +
      40*Z 1 1 V F * (V.map fun x => info D F (V.erase x)+1).sum := by
    unfold info at *
    grind
  have q := Nat.mul_le_mul_left W a
  have b := Nat.mul_le_mul_left D pay
  have r := Nat.mul_le_mul_left (40*W*Z 1 1 V F) (next_rates V V D F (List.Subset.refl _))
  have t := Nat.mul_le_mul_left (W*Z 1 1 V F*(1+40*(V.length-1))) l
  have small : 39 + 40*V.length ≤ 80*V.length*V.length := by
    have := Nat.le_mul_of_pos_right (80*V.length) pos
    omega
  have m := Nat.mul_le_mul_left (W*Z 1 1 V F) small
  have eq : V.length - 1 + 1 = V.length := Nat.sub_add_cancel n
  apply Nat.le_of_mul_le_mul_left _ pz
  clear nd pz pay zero n pos l h u a small
  generalize V.length - 1 = j at *
  rw [← eq] at q t m ⊢
  rw [← eq] at r
  grind

end
end Erdos1206.Partition
