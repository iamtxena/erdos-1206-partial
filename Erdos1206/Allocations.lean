import Erdos1206.Finite

/-!
For x = m Q, fix the vector E of prime exponents of x in one
prime class. The vector M of exponents of m costs one unit of u
per copy in m and one of v per DISTINCT prime in Q. Even with
repeated factors and upper bounds on both costs there are at most
(u+v choose u) allocations. The Pascal recursion reads a single copy
of m or skips the rest of the current prime in Q.
-/
namespace Erdos1206.NormLinks.Allocation

def fits : List Nat → Nat → Nat → List Nat → Prop
  | [], _, _, [] => True
  | e::E, u, v, m::M => m ≤ e ∧ m ≤ u ∧ (m < e → 0 < v) ∧
      fits E (u-m) (if m < e then v-1 else v) M
  | _, _, _, _ => False

def ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | u+1, v+1 => ways u (v+1) + ways (u+1) v

theorem one_le (u v : Nat) : 1 ≤ ways u v := by
  induction u generalizing v with
  | zero => simp [ways]
  | succ u ih =>
    cases v with
    | zero => simp [ways]
    | succ v => rw [ways]; exact Nat.le_trans (ih _) (Nat.le_add_right _ _)

theorem extreme (E : List Nat) (u v : Nat) (h : u = 0 ∨ v = 0) :
    Count (fits E u v) 1 := by
  apply Count.single
  induction E generalizing u v with
  | nil => intro X hx Y hy; cases X <;> cases Y <;> simp_all [fits]
  | cons e E ih =>
    rintro (_|⟨x,X⟩) hx (_|⟨y,Y⟩) hy <;> simp only [fits] at hx hy
    all_goals try contradiction
    have eq : x = y := by omega
    subst y
    have z : u-x = 0 ∨ (if x < e then v-1 else v) = 0 := by split <;> omega
    exact congrArg (List.cons x) (ih _ _ z X hx.2.2.2 Y hy.2.2.2)

/-- The Pascal bound uses two budgets, with no constraint on the
size of the other prime powers in Q. -/
theorem count (E : List Nat) (u v : Nat) : Count (fits E u v) (ways u v) := by
  induction E generalizing u v with
  | nil =>
    apply Count.le _ (one_le u v)
    apply Count.single
    intro X hx Y hy; cases X <;> cases Y <;> simp_all [fits]
  | cons e E tail =>
    induction e generalizing u v with
    | zero =>
      apply Count.pull (tail u v) List.tail
      · intro X h; cases X with
        | nil => exact False.elim h
        | cons m M =>
          simp only [fits] at h
          have hm : m = 0 := by omega
          simpa [hm] using h.2.2.2
      · intro X h Y g eq; cases X <;> cases Y <;> simp_all [fits]
    | succ e ih =>
      cases u with
      | zero => exact Count.le (extreme _ _ _ (Or.inl rfl)) (one_le _ _)
      | succ u =>
        cases v with
        | zero => exact Count.le (extreme _ _ _ (Or.inr rfl)) (one_le _ _)
        | succ v =>
          let P (X : List Nat) := fits ((e+1)::E) (u+1) (v+1) X
          have pos : Count (fun X => P X ∧ 0 < X.headD 0) (ways u (v+1)) := by
            apply Count.pull (ih u (v+1)) (fun X => (X.headD 0 - 1)::X.tail)
            · rintro (_|⟨_|m,M⟩) h <;> simp_all [P,fits]
            · rintro (_|⟨_|m,M⟩) h (_|⟨_|n,N⟩) g eq <;> simp_all [P,fits]
          have zero : Count (fun X => P X ∧ X.headD 0 = 0) (ways (u+1) v) := by
            apply Count.pull (tail (u+1) v) List.tail
            · rintro (_|⟨_|m,M⟩) h <;> simp_all [P,fits]
            · rintro (_|⟨_|m,M⟩) h (_|⟨_|n,N⟩) g eq <;> simp_all [P,fits]
          rw [ways]
          apply (pos.union zero).mono
          intro X h
          rcases Nat.eq_zero_or_pos (X.headD 0) with z|p
          · exact Or.inr ⟨h,z⟩
          · exact Or.inl ⟨h,p⟩

/-- Upper bounds on the sum of exponents of m and on the number of
nonzero exponents in Q suffice, without summing over the costs. -/
theorem budgets (E : List Nat) (u v : Nat) :
    Count (fun M : List Nat => E.length = M.length ∧
      (∀ w ∈ E.zip M, w.2 ≤ w.1) ∧ M.sum ≤ u ∧
      (E.zip M).countP (fun w => decide (w.2 < w.1)) ≤ v) (ways u v) := by
  apply (count E u v).mono
  induction E generalizing u v with
  | nil => intro M; cases M <;> simp [fits]
  | cons e E ih =>
    intro M
    cases M with
    | nil => simp
    | cons m M =>
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
        List.forall_mem_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq, fits]
      rintro ⟨len,⟨he,h⟩,s,p⟩
      refine ⟨he,by omega,?_,ih _ _ M ⟨len,h,by omega,?_⟩⟩
      · intro lt; simp [lt] at p; omega
      · split <;> split at p <;> omega

theorem weight (u v a b : Nat) : ways u v * a^u * b^v ≤ (a+b)^(u+v) := by
  induction u generalizing v with
  | zero =>
    simpa [ways] using Nat.pow_le_pow_left (Nat.le_add_left b a) v
  | succ u ih =>
    induction v with
    | zero => simpa [ways] using Nat.pow_le_pow_left (Nat.le_add_right a b) (u+1)
    | succ v iv =>
      have l := Nat.mul_le_mul_right a (ih (v+1))
      have r := Nat.mul_le_mul_right b iv
      rw [show u+1+v = u+(v+1) by omega] at r
      apply Nat.le_trans _ (Nat.le_of_eq (Nat.pow_succ (a+b) (u+1+(v+1)-1)).symm)
      rw [Nat.mul_add,show u+1+(v+1)-1 = u+(v+1) by omega]
      apply Nat.le_trans _ (Nat.add_le_add l r)
      rw [ways,Nat.pow_succ a,Nat.pow_succ b]
      exact Nat.le_of_eq (by grind)

end Erdos1206.NormLinks.Allocation
