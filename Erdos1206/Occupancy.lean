import Erdos1206.Partition

/-! Uniform independent sets at activity one. `used / Z` is the mean
size. All comparisons are by integer counts with the denominator cleared. -/
namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type}

def total : List α → (List α → Nat) → Nat
  | [], f => f []
  | x :: V, f => total V f + total V (fun A => f (x::A))

def used (V : List α) (F : List (List α)) :=
  total V fun A => if free F A then A.length else 0

variable {V B : List α} {F : List (List α)}

theorem total_le {f g : List α → Nat} (V : List α)
    (h : ∀ A : List α, A.Sublist V → f A ≤ g A) : total V f ≤ total V g := by
  induction V generalizing f g with
  | nil => exact h [] (.refl _)
  | cons x V ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun A s => h A (s.cons x)))
      (ih (f := fun A => f (x::A)) (g := fun A => g (x::A))
        (fun A s => h (x::A) (s.cons_cons x)))

theorem total_add (V : List α) (f g : List α → Nat) :
    total V (fun A => f A + g A) = total V f + total V g := by
  induction V generalizing f g with
  | nil => rfl
  | cons x V ih =>
    rw [total,ih,ih (fun A => f (x::A)) (fun A => g (x::A)),total,total]
    omega

theorem total_mul (V : List α) (m : Nat) (f : List α → Nat) :
    total V (fun A => m * f A) = m * total V f := by
  induction V generalizing f with
  | nil => rfl
  | cons x V ih => rw [total,ih,ih (fun A => f (x::A)),total,Nat.mul_add]

theorem total_event (V : List α) (g : Event α) :
    total V (fun A => if g A then 1 else 0) = mass 1 1 V g := by
  induction V generalizing g with
  | nil => rfl
  | cons x V ih => rw [total,ih,ih (fun A => g (x::A)),mass,Nat.one_mul,Nat.one_mul]

theorem total_hits [DecidableEq α] (V : List α) (F E : List (List α)) :
    total V (fun A => if free F A then (E.filter fun e => decide (e ⊆ A)).length else 0) =
      (E.map (hit 1 1 V F)).sum := by
  induction E with
  | nil =>
    have zero := total_event V (fun _ => False)
    have h : mass 1 1 V (fun _ => False) = 0 := by
      clear zero
      induction V <;> simp_all [mass]
    simpa [h] using zero
  | cons e E ih =>
    rw [List.map_cons,List.sum_cons,← ih,hit,← total_event,← total_add]
    congr 1
    funext A
    by_cases h : free F A <;> by_cases he : e ⊆ A <;> simp [h,he,Nat.add_comm]

/-- Average any pointwise deletion or thinning inequality. -/
theorem average [DecidableEq α] (V : List α) (F E : List (List α)) (a b : Nat)
    (bound : ∀ A : List α, A.Sublist V → free F A →
      a*A.length ≤ b + (E.filter fun e => decide (e ⊆ A)).length) :
    a * used V F ≤ b * Z 1 1 V F + (E.map (hit 1 1 V F)).sum := by
  rw [used,Z,← total_event,← total_hits,← total_mul,← total_mul,← total_add]
  apply total_le
  intro A s
  by_cases h : free F A
  · simpa [h] using bound A s h
  · simp [h]

private theorem subcount (V B : List α) (nd : B.Nodup) (sub : B ⊆ V) :
    2^B.length ≤ mass 1 1 V (fun A => A ⊆ B) := by
  induction V generalizing B with
  | nil => simp_all [mass]
  | cons x V ih =>
    rw [mass,Nat.one_mul,Nat.one_mul]
    by_cases hx : x ∈ B
    · have h : B.erase x ⊆ V := fun y hy =>
        (List.mem_cons.mp (sub (List.mem_of_mem_erase hy))).resolve_left
          (fun eq => nd.not_mem_erase (eq ▸ hy))
      have le := Nat.le_trans (ih _ (nd.erase x) h)
        (mass_mono 1 1 V (h := fun A => A ⊆ B) fun _ ha =>
          List.Subset.trans ha List.erase_subset)
      have len : B.length = (B.erase x).length + 1 := by
        rw [List.length_erase_of_mem hx]
        have := List.length_pos_of_mem hx
        omega
      simp only [List.cons_subset,hx,true_and,len,Nat.pow_succ]
      omega
    · exact Nat.le_add_right_of_le (ih _ nd (fun y hy =>
        (List.mem_cons.mp (sub hy)).resolve_left (fun eq => hx (eq ▸ hy))))

theorem subsets_lower (nd : B.Nodup) (sub : B ⊆ V) (ok : free F B) :
    2^B.length ≤ Z 1 1 V F :=
  Nat.le_trans (subcount V B nd sub) (mass_mono 1 1 V fun _ h => free_down F h ok)

private theorem all_weight (a : Nat) (V : List α) (m : Nat) :
    total V (fun A => a^(V.length + m - A.length)) = a^m * (a+1)^V.length := by
  induction V generalizing m with
  | nil => simp [total]
  | cons x V ih =>
    rw [total]
    simp only [List.length_cons, Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    simp only [show (V.length+m).succ = V.length + (m+1) by omega]
    rw [ih (m+1),ih m,Nat.pow_succ,Nat.pow_succ (a+1)]
    grind

/-- Count small subsets by the binomial polynomial at 1/a. -/
theorem split_size (V : List α) (F : List (List α)) (a l : Nat) (pa : 0 < a) :
    (l+1)*a^V.length * Z 1 1 V F ≤
      (l+1)*a^l * (a+1)^V.length + a^V.length * used V F := by
  have eq := all_weight a V 0
  simp only [Nat.add_zero,Nat.pow_zero,Nat.one_mul] at eq
  rw [Z,used,← total_event,← eq,← total_mul,← total_mul,← total_mul,← total_add]
  apply total_le
  intro A sub
  by_cases h : free F A
  · simp only [h,↓reduceIte,Nat.mul_one]
    by_cases le : l+1 ≤ A.length
    · rw [Nat.mul_comm]
      exact Nat.le_add_left_of_le (Nat.mul_le_mul_left _ le)
    have len := sub.length_le
    rw [Nat.mul_assoc (l+1) (a^l),← Nat.pow_add a l]
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pa (by omega)))
  · simp [h]

private theorem ratio (a n : Nat) : (a-n)*(a+1)^n ≤ a*a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc a]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right a ih)
    rw [Nat.mul_comm ((a+1)^n),← Nat.mul_assoc,Nat.mul_right_comm (a-n)]
    apply Nat.mul_le_mul_right
    by_cases h : n < a
    · have : a-n = a-(n+1)+1 := by omega
      rw [this,Nat.add_mul,Nat.mul_add]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : a ≤ n+1)]
      simp

private theorem scale {a n k : Nat} (pa : 0 < a) (lo : 2*k ≤ a) (upper : n ≤ k) :
    (a+1)^n ≤ 2*a^n := by
  have le := Nat.mul_le_mul_right ((a+1)^n) (show a ≤ 2*(a-n) by omega)
  apply Nat.le_of_mul_le_mul_left _ pa
  have r := ratio a n
  grind

private theorem many_steps {a n k j : Nat} (pa : 0 < a) (lo : 2*k ≤ a) (upper : n ≤ k*j) :
    (a+1)^n ≤ 2^j*a^n := by
  induction j generalizing n with
  | zero => simp_all
  | succ j ih =>
    rw [Nat.mul_succ] at upper
    by_cases h : k ≤ n
    · have l := scale pa lo (Nat.le_refl k)
      have r := ih (n := n-k) (by omega)
      have e := Nat.mul_le_mul l r
      rw [← Nat.pow_add, Nat.mul_mul_mul_comm,← Nat.pow_add, Nat.add_sub_of_le h,
        ← Nat.pow_succ'] at e
      exact e
    · exact Nat.le_trans (scale pa lo (by omega)) (Nat.mul_le_mul_right _
        (Nat.le_self_pow (by omega : j+1 ≠ 0) _))

private theorem empty_total (V : List α) : total V (fun A => if A = [] then 1 else 0) = 1 := by
  have zero (W : List α) : total W (fun _ => 0) = 0 := by
    induction W <;> simp_all [total]
  induction V <;> simp_all [total]

/-- If an independent B has density 1/k or larger, the mean size is at
least |V|/(8kd) for every d with 2^d ≥ 8k. This is valid at finite N. -/
theorem occupancy_lower {k d : Nat} (pk : 0 < k) (pd : 0 < d) (big : 8*k ≤ 2^d)
    (nd : B.Nodup) (sub : B ⊆ V) (ok : free F B) (den : V.length ≤ k*B.length) :
    V.length * Z 1 1 V F ≤ 8*k*d * used V F := by
  let j := V.length/(4*k)
  let l := j/d
  let a := 2^d
  let n := V.length
  have pa : 0 < a := Nat.two_pow_pos _
  have pj : n < 4*k*(j+1) := Nat.lt_mul_div_succ _ (by omega)
  have pl : j < d*(l+1) := Nat.lt_mul_div_succ _ pd
  have ub : n ≤ 4*k*d*(l+1) := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_of_lt pj) (Nat.mul_le_mul_left _ pl)
  have z := subsets_lower nd sub ok
  by_cases small : j = 0
  · by_cases emp : V.length = 0
    · simp [emp]
    have hb : 1 ≤ B.length := by
      by_cases no : B.length = 0
      · rw [no,Nat.mul_zero] at den; omega
      · omega
    have z2 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb) z
    have one := empty_total V
    have sum : Z 1 1 V F ≤ 1 + used V F := by
      rw [Z,← total_event,← one,used,← total_add]
      apply total_le
      intro A _
      cases A <;> simp <;> split <;> omega
    rw [small,Nat.zero_add,Nat.mul_one] at pj
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt pj) (by omega : Z 1 1 V F ≤ 2*used V F))
      (by rw [← Nat.mul_assoc,show 4*k*2 = 8*k by omega]
          exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pd))
  have split : 2*(a^l * (a+1)^n) ≤ a^n * Z 1 1 V F := by
    have hj : 4*j ≤ B.length := by
      apply Nat.le_of_mul_le_mul_left _ pk
      rw [← Nat.mul_assoc,Nat.mul_comm k 4]
      exact Nat.le_trans (Nat.mul_div_le _ _) den
    have h1 := many_steps (k := 4*k) pa (by unfold a; omega) (Nat.le_of_lt pj)
    have h2 : a^l ≤ 2^j := by
      unfold a
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
    have h3 : 2*(2^j * 2^(j+1)) ≤ Z 1 1 V F := by
      rw [← Nat.pow_add,← Nat.pow_succ']
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : j+(j+1)+1 ≤ B.length)) z
    have h4 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    exact Nat.le_trans h4 (by rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm _ (a^n)]
                              rw [Nat.mul_assoc 2]
                              exact Nat.mul_le_mul_left _ h3)
  have h := split_size V F a l pa
  have h1 := Nat.mul_le_mul_left (l+1) split
  have h2 : (l+1)*Z 1 1 V F ≤ 2 * used V F := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n) pa)
    unfold n at *
    grind
  have := Nat.mul_le_mul_right (Z 1 1 V F) ub
  have := Nat.mul_le_mul_left (4*k*d) h2
  unfold n at *
  grind

end
end Erdos1206.Partition
