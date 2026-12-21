import Std

/-! Exact feasibility of the finite integrated drift inequalities.
The two jump offsets are k+1 and l+1. A solution of the equalities
with constant terminal tail dominates all feasible profiles in ratio
order. Checking its signs therefore suffices, even without concavity. -/

namespace Erdos1206.PrefixTree.MeshProfile

variable {A B f g : Nat → Rat} {k l n : Nat}

/-- The diagonal coefficient and the forward coefficient are A and B.
For mesh 1/m at beta = 1 they are 2(m+i+gamma) and 2(m+i+1). -/
def Row (A B : Nat → Rat) (k l : Nat) (f : Nat → Rat) (i : Nat) :=
  A i * f i + f (i+k+1) + f (i+l+1) ≤ B i * f (i+1)

def Signs (f : Nat → Rat) := 0 ≤ f 0 ∧ ∀ i, 0 < i → 0 < f i

def Feasible (A B : Nat → Rat) (k l n : Nat) :=
  ∃ f, Signs f ∧ (∀ i j, i ≤ j → f i ≤ f j) ∧ ∀ i < n, Row A B k l f i

def profile (A B : Nat → Rat) (k l n i : Nat) : Rat :=
  if i < n then
    (B i * profile A B k l n (i+1) - profile A B k l n (i+k+1)
      - profile A B k l n (i+l+1)) / A i
  else 1
termination_by n-i
decreasing_by all_goals omega

structure Flat (A B : Nat → Rat) (k l n : Nat) (g : Nat → Rat) : Prop where
  tail : ∀ i, n ≤ i → g i = 1
  eq : ∀ i < n, A i * g i + g (i+k+1) + g (i+l+1) = B i * g (i+1)

theorem flat (ha : ∀ i < n, 0 < A i) (B : Nat → Rat) (k l : Nat) :
    Flat A B k l n (profile A B k l n) := by
  constructor
  · intro i hi
    rw [profile,ite_eq_right (by omega)]
  · intro i hi
    have e := Rat.ne_of_gt (ha i hi)
    rw [profile,ite_eq_left hi,Rat.mul_comm (A i),Rat.div_mul_cancel e]
    grind

private theorem step {a b x y u v s t p q : Rat} (ha : 0 < a) (hv : 0 < v)
    (r : a*x+s+t ≤ b*u) (e : a*y+p+q = b*v)
    (j : u*p ≤ v*s) (h : u*q ≤ v*t) : x*v ≤ y*u := by
  apply Rat.le_of_mul_le_mul_left _ ha
  have := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt hv)
  have := congrArg (· * u) e
  grind

private theorem chain {x y u v r s : Rat} (hv : 0 < v)
    (hs : 0 < s) (hy : 0 ≤ y) (h : x*v ≤ y*u) (j : u*s ≤ v*r) : x*s ≤ y*r := by
  apply Rat.le_of_mul_le_mul_right _ hv
  have b := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hs)
  have c := Rat.mul_le_mul_of_nonneg_left j hy
  grind

/-- Ratio comparison is proved together with positivity of the
backward solution. No sign assumption on the unknown profile g. -/
theorem compare (ha : ∀ i < n, 0 < A i) (flatG : Flat A B k l n g)
    (sf : Signs f) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (rows : ∀ i < n, Row A B k l f i) :
    Signs g ∧ ∀ i j, i ≤ j → f i * g j ≤ g i * f j := by
  have aux (t i : Nat) (hi : n ≤ i+t) :
      0 ≤ g i ∧ (0 < i → 0 < g i) ∧ ∀ j, i ≤ j → f i * g j ≤ g i * f j := by
    induction t generalizing i with
    | zero =>
      rw [flatG.tail i (by omega)]
      refine ⟨by decide, fun _ => by decide, fun j ij => ?_⟩
      rw [flatG.tail j (by omega)]
      have := mono i j ij
      grind
    | succ t ih =>
      by_cases last : n ≤ i
      · rw [flatG.tail i last]
        refine ⟨by decide, fun _ => by decide, fun j ij => ?_⟩
        rw [flatG.tail j (by omega)]
        have := mono i j ij
        grind
      have small : i < n := by omega
      obtain ⟨_,pos,cmp⟩ := ih (i+1) (by omega)
      have gv := pos (by omega)
      have fu := sf.2 (i+1) (by omega)
      have h := step (ha i small) gv (rows i small) (flatG.eq i small)
        (cmp (i+k+1) (by omega)) (cmp (i+l+1) (by omega))
      have gy : 0 ≤ g i := by
        apply Rat.le_of_mul_le_mul_right _ fu
        have := Rat.mul_nonneg (Rat.le_trans sf.1 (mono 0 i (by omega))) (Rat.le_of_lt gv)
        grind
      refine ⟨gy,?_,?_⟩
      · intro pi
        have := Rat.mul_pos (sf.2 i pi) gv
        have nz : g i ≠ 0 := by
          intro z
          rw [z,Rat.zero_mul] at h
          exact (Rat.not_le.mpr this) h
        grind
      intro j ij
      rcases Nat.eq_or_lt_of_le ij with rfl|lt
      · rw [Rat.mul_comm]
        exact Rat.le_refl
      have gj := (ih j (by omega)).2.1 (by omega)
      exact chain gv gj gy h (cmp j lt)
  exact ⟨⟨(aux n 0 (by omega)).1,fun i => (aux n i (by omega)).2.1⟩,
    fun i => (aux n i (by omega)).2.2⟩

theorem Flat.mono (fl : Flat A B k l n g) (ha : ∀ i < n, 0 < A i)
    (hb : ∀ i < n, B i ≤ A i + 2) (sg : Signs g) :
    ∀ i j, i ≤ j → g i ≤ g j := by
  have aux (t i : Nat) (hi : n ≤ i+t) : ∀ j, i ≤ j → g i ≤ g j := by
    induction t generalizing i with
    | zero =>
      intro j ij
      rw [fl.tail i (by omega),fl.tail j (by omega)]
      exact Rat.le_refl
    | succ t ih =>
      intro j ij
      by_cases last : n ≤ i
      · rw [fl.tail i last,fl.tail j (by omega)]
        exact Rat.le_refl
      rcases Nat.eq_or_lt_of_le ij with rfl|lt
      · exact Rat.le_refl
      have h := ih (i+1) (by omega)
      have si : i < n := by omega
      apply Rat.le_trans _ (h j lt)
      apply Rat.le_of_mul_le_mul_left _ (ha i si)
      have := Rat.mul_le_mul_of_nonneg_right (hb i si) (Rat.le_of_lt (sg.2 (i+1) (by omega)))
      have := fl.eq i si
      have := h (i+k+1) (by omega)
      have := h (i+l+1) (by omega)
      grind
  exact fun i => aux n i (by omega)

theorem feasible_iff (ha : ∀ i < n, 0 < A i) (hb : ∀ i < n, B i ≤ A i + 2) :
    Feasible A B k l n ↔ Signs (profile A B k l n) := by
  have fl := flat ha B k l
  constructor
  · rintro ⟨_,s,m,r⟩
    exact (compare ha fl s m r).1
  · intro s
    exact ⟨_,s,fl.mono ha hb s,fun i hi => by unfold Row; rw [fl.eq i hi]; exact Rat.le_refl⟩

end Erdos1206.PrefixTree.MeshProfile
