/-!
Weighted subset counts for sequentially forbidding rows. The absent
and present weights a,b allow rational fugacity b/a without division.
With a=1 the partition sum is the independence polynomial at b.
-/
namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type} (a b : Nat)
abbrev Event (α : Type) := List α → Prop

def mass : List α → Event α → Nat
  | [], g => if g [] then 1 else 0
  | x :: V, g => a * mass V g + b * mass V (fun A => g (x :: A))

def Down (g : Event α) : Prop := ∀ ⦃A B⦄, A ⊆ B → g B → g A

def free (F : List (List α)) (A : List α) : Prop := ∀ f ∈ F, ¬ f ⊆ A

def Z (V : List α) (F : List (List α)) := mass a b V (free F)
def hit (V : List α) (F : List (List α)) (e : List α) :=
  mass a b V fun A => e ⊆ A ∧ free F A

variable {V e : List α} {F : List (List α)} {g h : Event α}

theorem free_down (F : List (List α)) : Down (free F) :=
  fun _ _ sub ok f hf contained => ok f hf (List.Subset.trans contained sub)

theorem mass_mono (V : List α) (le : ∀ A, g A → h A) :
    mass a b V g ≤ mass a b V h := by
  induction V generalizing g h with
  | nil => simp only [mass]; split <;> split <;> grind
  | cons x V ih =>
    rw [mass, mass]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih le))
      (Nat.mul_le_mul_left _ (ih fun A => le (x :: A)))

theorem full (V : List α) : mass a b V (fun _ => True) = (a+b)^V.length := by
  induction V with
  | nil => simp [mass]
  | cons x V ih => simp only [mass, ih, List.length_cons, Nat.pow_succ]; grind

theorem empty (V : List α) : Z a b V [] = (a+b)^V.length := by
  have eq : free ([] : List (List α)) = (fun _ => True) := by funext A; simp [free]
  unfold Z; rw [eq, full]

theorem split (V : List α) (g h : Event α) :
    mass a b V (fun A => ¬ h A ∧ g A) + mass a b V (fun A => h A ∧ g A)
      = mass a b V g := by
  induction V generalizing g h with
  | nil => by_cases hg : g [] <;> by_cases hh : h [] <;> simp [mass,hg,hh]
  | cons x V ih =>
    rw [mass, mass, mass]
    have l := ih g h
    have r := ih (fun A => g (x::A)) (fun A => h (x::A))
    rw [← l, ← r]
    grind

theorem free_cons (f : List α) (F : List (List α)) (A : List α) :
    free (f::F) A ↔ ¬ f ⊆ A ∧ free F A := by simp [free]

/-- Exact loss upon adding e, including the case when it is already forbidden. -/
theorem update (V : List α) (F : List (List α)) (e : List α) :
    Z a b V (e::F) + hit a b V F e = Z a b V F := by
  have eq : free (e::F) = fun A => ¬ e ⊆ A ∧ free F A := by
    funext A; exact propext (free_cons e F A)
  unfold Z hit; rw [eq]; exact split a b V (free F) (e ⊆ ·)

theorem update_sub (V : List α) (F : List (List α)) (e : List α) :
    Z a b V (e::F) = Z a b V F - hit a b V F e := by
  have := update a b V F e; omega

private theorem mix {s f₀ f₁ g₀ g₁ h₀ h₁ : Nat}
    (hf : f₁ ≤ f₀) (hg : g₁ ≤ g₀) (l : f₀*g₀ ≤ s*h₀) (r : f₁*g₁ ≤ s*h₁) :
    (a*f₀+b*f₁)*(a*g₀+b*g₁) ≤ (s*(a+b))*(a*h₀+b*h₁) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hg
  calc
    _ ≤ (a*f₀+b*f₁)*(a*g₀+b*g₁)+a*b*u*v := Nat.le_add_right _ _
    _ = (a+b)*(a*(f₀*g₀)+b*(f₁*g₁)) := by rw [hu,hv]; grind
    _ ≤ (a+b)*(a*(s*h₀)+b*(s*h₁)) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ l) (Nat.mul_le_mul_left _ r))
    _ = _ := by grind

/-- Positive correlation of two decreasing events under independent bits. -/
theorem harris (V : List α) (hg : Down g) (hh : Down h) :
    mass a b V g * mass a b V h ≤
      (a+b)^V.length * mass a b V (fun A => g A ∧ h A) := by
  induction V generalizing g h with
  | nil => by_cases p : g [] <;> by_cases q : h [] <;> simp [mass,p,q]
  | cons x V ih =>
    rw [mass, mass, mass, List.length_cons, Nat.pow_succ]
    exact mix a b
      (mass_mono a b V (fun A => hg (List.subset_cons_of_subset x (List.Subset.refl A))))
      (mass_mono a b V (fun A => hh (List.subset_cons_of_subset x (List.Subset.refl A))))
      (ih hg hh)
      (ih (g:=fun A => g (x::A)) (h:=fun A => h (x::A))
        (fun _ _ sub => hg (List.cons_subset_cons x sub))
        (fun _ _ sub => hh (List.cons_subset_cons x sub)))

private theorem absent {x : α} (hx : x ∉ V) (g : Event α) :
    mass a b V (fun A => x ∈ A ∧ g A) = 0 := by
  induction V generalizing g with
  | nil => simp [mass]
  | cons y V ih =>
    simp only [List.mem_cons,not_or] at hx
    simp only [mass,List.mem_cons,hx.1,false_or,ih hx.2,Nat.mul_zero,Nat.add_zero]

def Respects (g : Event α) : Prop := ∀ ⦃A B⦄, A ⊆ B → B ⊆ A → g B → g A

theorem pin_one {x : α} (nd : V.Nodup) (hx : x ∈ V)
    (hg : Respects g) :
    (a+b) * mass a b V (fun A => x ∈ A ∧ g A) =
      b * mass a b V (fun A => g (x::A)) := by
  induction V generalizing g with
  | nil => simp at hx
  | cons y V ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl|hx
    · have eq : (fun A => g (x::x::A)) = (fun A => g (x::A)) := by
        funext A; apply propext
        exact ⟨hg (by simp) (by simp), hg (by simp) (by simp)⟩
      simp only [mass,absent a b out,List.mem_cons_self,true_and,eq]
      grind
    · have ne : x ≠ y := by rintro rfl; contradiction
      have eq : (fun A => g (y::x::A)) = (fun A => g (x::y::A)) := by
        funext A; apply propext
        exact ⟨hg (by simp) (by simp), hg (by simp) (by simp)⟩
      have l := ih nd hx hg
      have r := ih nd hx (g:=fun A => g (y::A))
        (fun _ _ s t => hg (List.cons_subset_cons y s) (List.cons_subset_cons y t))
      simp only [mass,List.mem_cons,ne,false_or]
      rw [eq] at r
      grind

/-- Conditioning on all bits of e, in integer form. -/
theorem pin (nd : V.Nodup) (ne : e.Nodup) (sub : e ⊆ V) (hg : Down g) :
    (a+b)^e.length * mass a b V (fun A => e ⊆ A ∧ g A) =
      b^e.length * mass a b V (fun A => g (e ++ A)) := by
  induction e generalizing g with
  | nil => simp
  | cons x e ih =>
    obtain ⟨out,ne⟩ := List.nodup_cons.mp ne
    obtain ⟨hx,sub⟩ := List.cons_subset.mp sub
    have eq : (fun A => (x::e) ⊆ A ∧ g A) =
        (fun A => x ∈ A ∧ (e ⊆ A ∧ g A)) := by
      funext A; simp only [List.cons_subset, and_assoc]
    have eq' : (fun A => e ⊆ x::A ∧ g (x::A)) =
        (fun A => e ⊆ A ∧ g (x::A)) := by
      funext A; apply propext
      exact ⟨fun h => ⟨fun y hy => (List.mem_cons.mp (h.1 hy)).resolve_left
        (fun eq => out (eq ▸ hy)), h.2⟩,
        fun h => ⟨List.subset_cons_of_subset _ h.1,h.2⟩⟩
    have p := pin_one a b nd hx (g:=fun A => e ⊆ A ∧ g A)
      (fun _ _ s t h => ⟨List.Subset.trans h.1 t,hg s h.2⟩)
    rw [eq'] at p
    have q := ih ne sub (g:=fun A => g (x::A)) (fun _ _ s => hg (List.cons_subset_cons x s))
    rw [eq,List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,p,
      Nat.mul_left_comm, q]
    simp only [List.cons_append]; grind

theorem upper (nd : V.Nodup) (ne : e.Nodup) (sub : e ⊆ V) (F : List (List α)) :
    (a+b)^e.length * hit a b V F e ≤ b^e.length * Z a b V F := by
  unfold hit Z
  rw [pin a b nd ne sub (free_down F)]
  exact Nat.mul_le_mul_left _ (mass_mono a b V fun A =>
    free_down F (List.subset_append_right e A))

/-- The extra cost of avoiding one row in the presence of a decreasing event. -/
theorem avoid (pos : 0 < a+b) (nd : V.Nodup) (ne : e.Nodup)
    (sub : e ⊆ V) (hg : Down g) :
    ((a+b)^e.length - b^e.length) * mass a b V g ≤
      (a+b)^e.length * mass a b V (fun A => ¬ e ⊆ A ∧ g A) := by
  have p := pin a b nd ne sub (g:=fun _ => True) (fun _ _ _ _ => trivial)
  have s := split a b V (fun _ => True) (e ⊆ ·)
  simp only [and_true, full] at p s
  have eq : ((a+b)^e.length - b^e.length) * (a+b)^V.length =
      (a+b)^e.length * mass a b V (fun A => ¬ e ⊆ A) := by
    have t := congrArg ((a+b)^e.length * ·) s
    rw [Nat.mul_add,p] at t
    rw [Nat.sub_mul]; omega
  have corr := harris a b V (g:=fun A => ¬ e ⊆ A)
    (fun _ _ st no yes => no (List.Subset.trans yes st)) hg
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=V.length) pos)
  rw [← Nat.mul_assoc,Nat.mul_comm _ (_ - _),eq,Nat.mul_assoc,
    Nat.mul_left_comm ((a+b)^V.length)]
  exact Nat.mul_le_mul_left _ corr

def outside (e f : List α) := f.filter (fun x => decide (x ∉ e))

theorem outside_iff (e f A : List α) : f ⊆ e ++ A ↔ outside e f ⊆ A := by
  constructor
  · intro sub x hx
    obtain ⟨h,ne⟩ := List.mem_filter.mp hx
    exact (List.mem_append.mp (sub h)).resolve_left (by simpa using ne)
  · intro sub x hx
    by_cases h : x ∈ e
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (sub (List.mem_filter.mpr ⟨hx,by simpa using h⟩))

def Touch (e f : List α) : Prop := ∃ x ∈ f, x ∈ e

/-- Multiply only over rows intersecting e. A forbidden subrow of e
makes the numerator zero, as required for already selected candidates. -/
def factor (w : Nat → Nat) (e : List α) : List (List α) → Nat
  | [] => 1
  | f :: R => (if Touch e f then w (outside e f).length else 1) * factor w e R

def num := @factor α (fun d => (a+b)^d - b^d)
def den := @factor α (fun d => (a+b)^d)

theorem compare (pos : 0 < a+b) (nd : V.Nodup) (e : List α)
    (rows : ∀ f ∈ F, f.Nodup ∧ f ⊆ V) (hg : Down g) :
    num a b e F * mass a b V (fun A => g A ∧ free F A) ≤
    den a b e F * mass a b V (fun A => g A ∧ free F (e ++ A)) := by
  induction F generalizing g with
  | nil => simp [num,den,factor,free]
  | cons f F ih =>
    obtain ⟨nf,sf⟩ := rows f (.head _)
    have rest := fun t ht => rows t (List.mem_cons_of_mem f ht)
    by_cases meet : Touch e f
    · let r := outside e f
      have nr : r.Nodup := nf.filter _
      have sr : r ⊆ V := fun _ h => sf (List.mem_filter.mp h).1
      have gd : Down (fun A => g A ∧ free F (e ++ A)) := by
        intro A B st h
        exact ⟨hg st h.1,free_down F (List.append_subset.mpr
          ⟨List.subset_append_left e B, List.Subset.trans st (List.subset_append_right e B)⟩) h.2⟩
      have corr := avoid a b pos nd nr sr gd
      have le := mass_mono a b V (g:=fun A => g A ∧ free (f::F) A)
        (h:=fun A => g A ∧ free F A) (fun A h => ⟨h.1,((free_cons f F A).mp h.2).2⟩)
      have eq : (fun A => g A ∧ free (f::F) (e ++ A)) =
          (fun A => ¬ r ⊆ A ∧ (g A ∧ free F (e ++ A))) := by
        funext A; simp only [free_cons,outside_iff,r]; grind
      simp only [num,den,factor,meet,↓reduceIte,eq,Nat.mul_assoc]
      have h := Nat.le_trans (Nat.mul_le_mul_left (num a b e F) le) (ih rest hg)
      refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
      unfold den
      rw [Nat.mul_left_comm,Nat.mul_left_comm ((a+b)^r.length)]
      exact Nat.mul_le_mul_left _ corr
    · have eq : ∀ A : List α, f ⊆ e ++ A ↔ f ⊆ A := by
        intro A
        exact ⟨fun h x hx => (List.mem_append.mp (h hx)).resolve_left
          (fun m => meet ⟨x,hx,m⟩), fun h => List.Subset.trans h (List.subset_append_right e A)⟩
      have d : Down (fun A => g A ∧ ¬ f ⊆ A) :=
        fun _ _ st h => ⟨hg st h.1,fun t => h.2 (List.Subset.trans t st)⟩
      simpa only [num,den,factor,meet,↓reduceIte,Nat.one_mul,free_cons,eq,and_assoc] using
        ih rest d

/-- R81 (309). Divide by the positive factors to obtain the probability
bound p^|e| times the product of 1-p^|f∖e| over intersecting rows f. -/
theorem lower (pos : 0 < a+b) (nd : V.Nodup) (ne : e.Nodup) (sub : e ⊆ V)
    (rows : ∀ f ∈ F, f.Nodup ∧ f ⊆ V) :
    b^e.length * (num a b e F * Z a b V F) ≤
    den a b e F * ((a+b)^e.length * hit a b V F e) := by
  have h := compare a b pos nd e rows (g:=fun _ => True) (fun _ _ _ _ => trivial)
  simp only [true_and] at h
  unfold Z hit
  rw [pin a b nd ne sub (free_down F),Nat.mul_left_comm (den a b e F)]
  exact Nat.mul_le_mul_left _ h

end
end Erdos1206.Partition
