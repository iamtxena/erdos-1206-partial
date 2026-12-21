import Erdos1206.RoughFrequency

/-!
Square summability at dyadic endpoints from a weighted first moment.
All constants are explicit. Using arbitrary integer denominators Q gives
the usual rational partial-sum bounds by taking a common multiple.
-/

namespace Erdos1206.DeficitSeries
open RoughFrequency

def den (x : Nat) := (x.log2+1)*(x*(x+1))

def Linear (G : Nat → Nat) (C : Nat) :=
  ∀ K Q (w : Nat → Nat), (∀ x, 0 < x → x ≤ K → den x*w x ≤ Q*G x) →
    mass w (List.range' 1 K) ≤ C*Q

def Squares (G : Nat → Nat) (C : Nat) :=
  ∀ J Q (w : Nat → Nat), (∀ j, 0 < j → j ≤ J →
    j*(2^j*2^j)*w j ≤ Q*(G (2^j)*G (2^j))) →
    mass w (List.range' 1 J) ≤ C*Q

variable {G : Nat → Nat} {C x n K j : Nat}

theorem log_mono (hx : 0 < x) (h : x ≤ n) : x.log2 ≤ n.log2 :=
  (Nat.le_log2 (by omega : n ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) h)

theorem den_pos (hx : 0 < x) : 0 < den x :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hx (Nat.succ_pos _))

theorem denominator (K : Nat) : ∃ D, 0 < D ∧ ∀ x, 0 < x → x ≤ K → den x ∣ D := by
  obtain ⟨D,pd,h⟩ := common (den K)
  exact ⟨D,pd,fun x px hx => h _ (den_pos px)
    (Nat.mul_le_mul (Nat.succ_le_succ (log_mono px hx)) (Nat.mul_le_mul hx (Nat.succ_le_succ hx)))⟩

private theorem top (hj : 0 < j) (hn : n = 2^j) (hx : 0 < x) (le : x ≤ n) :
    den x ≤ 4*(j*(n*n)) := by
  have lg : x.log2 ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  refine Nat.le_trans (Nat.mul_le_mul (show x.log2+1 ≤ 2*j by omega)
    (Nat.mul_le_mul le (show x+1 ≤ 2*n by omega))) (Nat.le_of_eq ?_)
  grind

/-- On the last ceil(G(2a)/2) entries of (a,2a] half the endpoint
value persists. Only the one-sided estimate is required. -/
theorem area {a : Nat} (h : G (a+a) ≤ a+a)
    (drop : ∀ i, a < i → i ≤ a+a → G (a+a) ≤ G i + (a+a-i)) :
    G (a+a)*G (a+a) ≤ 4*mass G (List.range' (1+a) a) := by
  let g := G (a+a)
  let r := (g+1)/2
  have le : r ≤ a := by unfold r g; omega
  have lo : g ≤ 2*r := by unfold r; omega
  have u := mass_mono (f := fun _ => g) (g := fun i => 2*G i)
    (L := List.range' (1+a+1*(a-r)) r) (by
      intro i hi
      have := List.mem_range'_1.mp hi
      have hh : g ≤ G i + (a+a-i) := drop i (by omega) (by omega)
      unfold r at *
      omega)
  rw [mass_const,List.length_range',mass_mul] at u
  have e : List.range' (1+a) a =
      List.range' (1+a) (a-r) ++ List.range' (1+a+1*(a-r)) r := by
    rw [List.range'_append,Nat.sub_add_cancel le]
  change g*g ≤ _
  rw [e,mass,List.map_append,List.sum_append]
  unfold mass at u
  have w := Nat.mul_le_mul_right g lo
  rw [Nat.mul_assoc] at w
  omega

private theorem block {a Q D : Nat} (w v : Nat → Nat) (hj : 0 < j) (he : a+a = 2^j)
    (h : G (a+a)*G (a+a) ≤ 4*mass G (List.range' (1+a) a))
    (hw : j*(2^j*2^j)*w j ≤ Q*(G (2^j)*G (2^j)))
    (hv : ∀ x, 0 < x → x ≤ 2^j → den x*v x = D*Q*G x) :
    D*w j ≤ 16*mass v (List.range' (1+a) a) := by
  let t := j*(2^j*2^j)
  let L := List.range' (1+a) a
  have step : D*Q*mass G L ≤ 4*t*mass v L := by
    rw [← mass_mul,← mass_mul]
    apply mass_mono
    intro x hx
    have := List.mem_range'_1.mp hx
    rw [← hv x (by omega) (by omega)]
    exact Nat.mul_le_mul_right _ (top hj rfl (by omega) (by omega))
  rw [he] at h
  have b : t*w j ≤ Q*(4*mass G L) := Nat.le_trans hw (Nat.mul_le_mul_left _ h)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t from
    Nat.mul_pos hj (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
  refine Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans (Nat.mul_le_mul_left D b) ?_)
  change D*(Q*(4*mass G L)) ≤ t*(16*mass v L)
  have := Nat.mul_le_mul_left 4 step
  grind

theorem dyadic (lin : Linear G C) (size : ∀ n, G n ≤ n)
    (drop : ∀ a i, a < i → i ≤ a+a → G (a+a) ≤ G i + (a+a-i)) :
    Squares G (16*C) := by
  intro J Q w hw
  obtain ⟨D,pd,dv⟩ := denominator (2^J)
  let v (x : Nat) := D/den x * Q * G x
  have eq (x) (hx : 0 < x) (hu : x ≤ 2^J) : den x * v x = D*Q*G x := by
    unfold v
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_div_cancel' (dv x hx hu)]
  have sum (j) (hj : j ≤ J) :
      D*mass w (List.range' 1 j) ≤ 16*mass v (List.range' 1 (2^j)) := by
    induction j with
    | zero => simp [mass]
    | succ j ih =>
      have step := block (D := D) w v (Nat.succ_pos j)
        (show 2^j+2^j = 2^(j+1) by rw [Nat.pow_succ,Nat.mul_two])
        (area (size _) (drop _)) (hw _ (Nat.succ_pos j) hj)
        (fun x hx hu => eq _ hx (Nat.le_trans hu (Nat.pow_le_pow_right (by decide) hj)))
      have prev := ih (by omega)
      unfold mass at *
      rw [List.range'_1_concat,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton,Nat.add_comm 1 j,Nat.mul_add,Nat.pow_succ,Nat.mul_two,
        ← List.range'_append,Nat.one_mul,List.map_append,List.sum_append,Nat.mul_add]
      exact Nat.add_le_add prev step
  have endbd := lin _ (D*Q) v (fun x hx hu => Nat.le_of_eq (eq x hx hu))
  apply Nat.le_of_mul_le_mul_left _ pd
  exact Nat.le_trans (sum J (Nat.le_refl _)) (Nat.le_trans
    (Nat.mul_le_mul_left 16 endbd) (Nat.le_of_eq (by grind)))

end Erdos1206.DeficitSeries
