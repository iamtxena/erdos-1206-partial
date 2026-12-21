import Erdos1206.Partition

/-! A Bernoulli test for covering all independent sets. The probability
of independence lies between powers of (1-p^r), with exponents the
number of rows and the minimum number of vertices meeting all rows.
All fractions are cleared. -/
namespace Erdos1206.Partition
noncomputable section
open Classical
variable {α : Type} {V e : List α} {F Cs : List (List α)} {r t : Nat}
  (a b : Nat)

theorem row_lower (pos : 0 < a+b) (nd : V.Nodup)
    (rows : ∀ f ∈ F, f.Nodup ∧ f ⊆ V ∧ f.length = r) :
    ((a+b)^r-b^r)^F.length * (a+b)^V.length ≤ ((a+b)^r)^F.length * Z a b V F := by
  induction F with
  | nil => simp [empty]
  | cons f F ih =>
    obtain ⟨nf,sub,len⟩ := rows f (.head _)
    have h := avoid a b pos nd nf sub (free_down F)
    rw [len] at h
    have d : ((a+b)^r-b^r) * Z a b V F ≤ (a+b)^r * Z a b V (f::F) := by
      have e : free (f::F) = fun A => ¬ f ⊆ A ∧ free F A := funext fun A => propext (free_cons f F A)
      rw [Z,Z,e]; exact h
    rw [List.length_cons,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (ih fun g hg => rows g (.tail _ hg))) ?_
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_left (((a+b)^r)^F.length) d) (Nat.le_of_eq (by ac_rfl)))

private theorem first_miss (nd : V.Nodup) (ne : e.Nodup) (sub : e ⊆ V)
    {X Y : Nat} (step : ∀ x ∈ V,
      (a+b)*X*mass a b V (fun A => x ∉ A ∧ free F A) ≤ a*Y) :
    (a+b)^e.length*X*Z a b V F + b^e.length*Y ≤
      (a+b)^e.length*Y + (a+b)^e.length*X*hit a b V F e := by
  induction e with
  | nil => simp [hit,Z,Nat.add_comm]
  | cons x e ih =>
    obtain ⟨xv,sub⟩ := List.cons_subset.mp sub
    have n := (List.nodup_cons.mp ne).2
    let g : Event α := fun A => x ∉ A ∧ free F A
    have down : Down g := fun _ _ s h => ⟨fun u => h.1 (s u),free_down F s h.2⟩
    have bound : (a+b)^e.length * mass a b V (fun A => e ⊆ A ∧ g A)
        ≤ b^e.length * mass a b V g := by
      rw [pin a b nd n sub down]
      exact Nat.mul_le_mul_left _ (mass_mono _ _ _ fun _ => down (List.subset_append_right _ _))
    have part : mass a b V (fun A => e ⊆ A ∧ g A) + hit a b V F (x::e) = hit a b V F e := by
      have u := split a b V (fun A => e ⊆ A ∧ free F A) (fun A => x ∈ A)
      simpa only [g,hit,List.cons_subset,and_assoc,and_comm,and_left_comm] using u
    have h := Nat.mul_le_mul_left (a+b) (ih n sub)
    rw [← part] at h
    have u := Nat.mul_le_mul_left ((a+b)*X) bound
    have v := Nat.mul_le_mul_left (b^e.length) (step x xv)
    change b^e.length*((a+b)*X*mass a b V g) ≤ _ at v
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ]
    grind

/-- t is any lower bound on the transversal number on V, allowing
repetitions in the list of rows. -/
theorem transversal_upper (nd : V.Nodup)
    (rows : ∀ f ∈ F, f.Nodup ∧ f ⊆ V ∧ f.length = r)
    (hard : ∀ D : List α, D.length < t → ∃ f ∈ F, ∀ x ∈ f, x ∉ D) :
    ((a+b)^r)^t * Z a b V F ≤ ((a+b)^r-b^r)^t * (a+b)^V.length := by
  induction t generalizing F with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    rw [← full a b V]
    exact mass_mono _ _ _ fun _ _ => trivial
  | succ t ih =>
    obtain ⟨e,he,_⟩ := hard [] (Nat.succ_pos t)
    obtain ⟨n,s,len⟩ := rows e he
    have step (x) (hx : x ∈ V) :
        (a+b)*((a+b)^r)^t * mass a b V (fun A => x ∉ A ∧ free F A) ≤
          a*(((a+b)^r-b^r)^t * (a+b)^V.length) := by
      let G := F.filter fun f => decide (x ∉ f)
      have narrow (f) (hg : f ∈ G) : f ∈ F ∧ x ∉ f := by simpa [G] using hg
      have work := ih (F := G) (fun f hg => rows f (narrow f hg).1) (by
        intro D hd
        obtain ⟨f,hf,out⟩ := hard (x::D) (by simp; omega)
        exact ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true fun u => out x u (.head _)⟩,
          fun y hy h => out y hy (.tail _ h)⟩)
      have eq : (fun A => free G (x::A)) = free G := by
        funext A; apply propext
        refine ⟨free_down G (List.subset_cons_of_subset _ (List.Subset.refl _)),?_⟩
        intro h f hf sub
        exact h f hf fun y hy => (List.mem_cons.mp (sub hy)).resolve_left
          fun e => (narrow _ hf).2 (e ▸ hy)
      have p := pin_one a b nd hx (g := free G) (fun _ _ l _ => free_down G l)
      rw [eq] at p
      have u := split a b V (free G) (fun A => x ∈ A)
      have goal : (a+b) * mass a b V (fun A => x ∉ A ∧ free G A) = a * Z a b V G := by
        have v := congrArg ((a+b)*·) u
        rw [Nat.mul_add,p,Nat.add_mul a b (mass a b V (free G))] at v
        unfold Z; omega
      have lo : mass a b V (fun A => x ∉ A ∧ free F A) ≤
          mass a b V (fun A => x ∉ A ∧ free G A) :=
        mass_mono _ _ _ fun _ h => ⟨h.1,fun f hf => h.2 f (narrow f hf).1⟩
      refine Nat.le_trans (Nat.mul_le_mul_left _ lo) ?_
      rw [Nat.mul_comm (a+b),Nat.mul_assoc,goal,Nat.mul_left_comm]
      exact Nat.mul_le_mul_left a work
    have z : hit a b V F e = 0 := by
      have eq : (fun A => e ⊆ A ∧ free F A) = fun _ => False := by
        funext A; exact propext ⟨fun h => h.2 _ he h.1,False.elim⟩
      unfold hit; rw [eq]
      clear step ih nd s rows
      induction V <;> simp_all [mass]
    have h := first_miss a b nd n s step
    rw [len,z,Nat.mul_zero,Nat.add_zero] at h
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc (_-_),Nat.sub_mul]
    omega

theorem supported_le (V : List α) {g h : Event α} (e : ∀ A : List α, A.Sublist V → g A → h A) :
    mass a b V g ≤ mass a b V h := by
  induction V generalizing g h with
  | nil => by_cases f : g [] <;> simp [mass,f]; simp [e _ (.refl _) f]
  | cons x V ih =>
    rw [mass,mass]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih fun A s => e A (s.cons x)))
      (Nat.mul_le_mul_left _ (ih (g := fun A => g (x::A)) (h := fun A => h (x::A))
        fun A s => e (x::A) (s.cons_cons x)))

private theorem contained (V D : List α) :
    (a+b)^(outside D V).length * mass a b V (fun A => A ⊆ D) =
      a^(outside D V).length * (a+b)^V.length := by
  induction V with
  | nil => simp [outside,mass]
  | cons x V ih =>
    by_cases h : x ∈ D
    · simp only [mass,List.cons_subset,h,true_and,List.length_cons,
        show outside D (x::V) = outside D V by simp [outside,h]]
      rw [← Nat.add_mul,Nat.pow_succ (a+b) V.length]
      exact Eq.trans (by ac_rfl) (Eq.trans (congrArg (· * (a+b)) ih) (by ac_rfl))
    · have z (L : List α) : mass a b L (fun _ => False) = 0 := by
        induction L <;> simp_all [mass]
      simp only [mass,List.cons_subset,h,false_and,z,Nat.mul_zero,Nat.add_zero,
        show outside D (x::V) = x::outside D V by simp [outside,h],List.length_cons,Nat.pow_succ]
      exact Eq.trans (by ac_rfl) (Eq.trans (congrArg (fun u => u*a*(a+b)) ih) (by ac_rfl))

theorem cover_bill (pos : 0 < a+b) (V : List α) {d : Nat}
    (small : ∀ D ∈ Cs, d ≤ (outside D V).length) :
    (a+b)^d * mass a b V (fun A => ∃ D ∈ Cs, A ⊆ D) ≤ Cs.length * (a^d*(a+b)^V.length) := by
  induction Cs with
  | nil =>
    have z (L : List α) : mass a b L (fun _ => False) = 0 := by
      induction L <;> simp_all [mass]
    simp [z]
  | cons D Cs ih =>
    have g : (a+b)^d * mass a b V (fun A => A ⊆ D) ≤ a^d*(a+b)^V.length := by
      let k := (outside D V).length - d
      have eq : d+k = (outside D V).length := Nat.add_sub_of_le (small _ (.head _))
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) pos)
      rw [← Nat.mul_assoc,Nat.mul_comm ((a+b)^k),← Nat.pow_add,eq,contained,
        ← eq,Nat.pow_add]
      have h := Nat.pow_le_pow_left (Nat.le_add_right a b) k
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) (Nat.le_of_eq (by ac_rfl))
    let P := fun A => ∃ E ∈ D::Cs, A ⊆ E
    have e := split a b V P (fun A => A ⊆ D)
    have one : mass a b V (fun A => ¬ A ⊆ D ∧ P A) ≤ mass a b V (fun A => ∃ E ∈ Cs, A ⊆ E) := by
      apply mass_mono
      rintro A ⟨no,E,hE,yes⟩
      exact ⟨E,(List.mem_cons.mp hE).resolve_left (by rintro rfl; contradiction),yes⟩
    have two : mass a b V (fun A => A ⊆ D ∧ P A) ≤ mass a b V (fun A => A ⊆ D) :=
      mass_mono _ _ _ fun _ h => h.1
    rw [← e,Nat.mul_add,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ one) (ih fun E h => small E (.tail _ h)))
      (Nat.le_trans (Nat.mul_le_mul_left _ two) g)

/-- Covering the independent sets on a sparse induced population V.
Each container misses at least d vertices of V. -/
theorem width_lower (pos : 0 < a+b) (nd : V.Nodup) {d : Nat}
    (rows : ∀ f ∈ F, f.Nodup ∧ f ⊆ V ∧ f.length = r)
    (cov : ∀ A : List α, A.Sublist V → free F A → ∃ D ∈ Cs, A ⊆ D)
    (small : ∀ D ∈ Cs, d ≤ (outside D V).length) :
    ((a+b)^r-b^r)^F.length * (a+b)^d ≤
      ((a+b)^r)^F.length * (Cs.length * a^d) := by
  have l := row_lower a b pos nd rows
  have mid : (a+b)^d * Z a b V F ≤ Cs.length * (a^d*(a+b)^V.length) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (supported_le a b V cov)) (cover_bill a b pos V small)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := V.length) pos)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_left ((a+b)^d) l) (Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_left (((a+b)^r)^F.length) mid) (Nat.le_of_eq (by ac_rfl)))))

end
end Erdos1206.Partition
