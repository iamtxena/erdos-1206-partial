import Erdos1206.RowSharp

/-!
For a forbidden four-set E, the exceptional term in the sharp marginal
inequality needs only partners f whose symmetric difference with E
is free. This works even if the family contains repetitions. The counts
in the proof are unweighted counts of subsets, including on the outside
coordinates O. A trigger means that every point of f outside E is present.
-/
namespace Erdos1206.PairCharge
open Partition RowSharp
noncomputable section
open Classical
variable {α : Type} {E V O A f : List α} {F : List (List α)}

theorem outside_not_mem {x : α} (hx : x ∈ Partition.outside f E) : x ∉ f :=
  of_decide_eq_true (List.mem_filter.mp hx).2

def two (E f : List α) := ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ x ∈ f ∧ y ∈ f
def fires (E f A : List α) := ¬ E ⊆ f ∧ outside E f ⊆ A
def active (E : List α) (F : List (List α)) (A : List α) :=
  ∃ f ∈ F, fires E f A

/-- On eligible outside assignments every triggered proper constraint
forbids a pair and allows the two complementary points together. -/
def eligible (E : List α) (F : List (List α)) (A : List α) :=
  ∀ f ∈ F, fires E f A → two E f ∧ free F (A ++ outside f E)

def W (E V : List α) (F : List (List α)) :=
  mass 1 1 V fun A => free F A ∧ eligible E F (outside E A) ∧ active E F (outside E A)

def exceptional (E O : List α) (F : List (List α)) :=
  mass 1 1 O fun A => active E F A ∧ eligible E F A

def ordinary (E O : List α) (F : List (List α)) :=
  mass 1 1 O fun A => ¬active E F A ∧ eligible E F A

theorem eligible_down (E : List α) (F : List (List α)) : Down (eligible E F) := by
  intro A B s h f hf fire
  obtain ⟨p,q⟩ := h f hf ⟨fire.1,List.Subset.trans fire.2 s⟩
  refine ⟨p, free_down F ?_ q⟩
  intro z hz
  exact List.mem_append.mpr ((List.mem_append.mp hz).imp (fun a => s a) id)

theorem half (nd : V.Nodup) {x : α} (hx : x ∈ V) :
    2*hit 1 1 V F [x] ≤ Z 1 1 V F := by
  simpa using upper 1 1 nd (e := [x]) (by simp) (by simpa using hx) F

theorem pair (nd : V.Nodup) {x y : α} (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (no : ¬free F [x,y]) :
    price V F x + price V F y ≤ 30*Z 1 1 V F := by
  obtain ⟨r,hr,s⟩ : ∃ r ∈ F, r ⊆ [x,y] := by
    exact Classical.byContradiction fun n => no fun r h t => n ⟨r,h,t⟩
  have p := hit_step nd hx F [y] (by simp [ne])
  have q := hit_step nd hy F [x] (by simp [Ne.symm ne])
  have rev : r ⊆ [y,x] := by intro z hz; have := s hz; simp at *; grind
  rw [hit_zero hr s] at p
  rw [hit_zero hr rev] at q
  have hx' := half (F := F) nd hx
  have hy' := half (F := F) nd hy
  unfold price cost
  omega

private theorem each (nd : V.Nodup) {x : α} (hx : x ∈ V) :
    price V F x ≤ 28*Z 1 1 V F := by
  have := half (F := F) nd hx
  unfold price cost
  omega

private theorem avoid_size (nd : E.Nodup) (len : E.length = 4) {r : List α}
    (nr : r.Nodup) (s : r ⊆ E) :
    2^r.length * Z 1 1 E [r] + 16 = 2^r.length * 16 := by
  have p := pin 1 1 nd nr s (g := fun _ => True) (fun _ _ _ _ => trivial)
  have q := update 1 1 E [] r
  have e : hit 1 1 E [] r = mass 1 1 E (fun A => r ⊆ A ∧ True) := by simp [hit,free]
  rw [empty,len,e] at q
  rw [full,len] at p
  have u := congrArg (fun t => 2^r.length*t) q
  simp only [Nat.one_pow,Nat.one_mul] at p
  simp only [Nat.mul_add] at u
  change 2^r.length * _ + 2^r.length * _ = 2^r.length * 16 at u
  rw [show 2^r.length * mass 1 1 E (fun A => r ⊆ A ∧ True) = 16 from p] at u
  exact u

theorem fired : fires E f [] ↔ ¬ E ⊆ f ∧ f ⊆ E := by
  unfold fires
  rw [← outside_iff, List.append_nil]

theorem bare (nd : E.Nodup) (len : E.length = 4)
    (h : RowExcess.clean E F) (none : ¬active E F []) :
    Z 1 1 E F = 15 ∧ (E.map (price E F)).sum ≤ 84*Z 1 1 E F := by
  have eq : Z 1 1 E F = Z 1 1 E [E] := by
    apply FreeBits.mass_local
    intro A s
    simp [free]
    exact ⟨fun g => g E h.1,fun no f hf t => no (List.Subset.trans
      (Classical.byContradiction fun n =>
        none ⟨f,hf,fired.mpr ⟨n,List.Subset.trans t s.subset⟩⟩) t)⟩
  have z := avoid_size nd len nd (List.Subset.refl E)
  rw [len] at z
  have val : Z 1 1 E F = 15 := by omega
  have b : (E.map (price E F)).sum ≤ E.length*315 := by
    have mono : ∀ L : List α, L ⊆ E → (L.map (price E F)).sum ≤ L.length*315 := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih =>
        intro s
        obtain ⟨hx,ss⟩ := List.cons_subset.mp s
        have r := ih ss
        have := half (F := F) nd hx
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        unfold price cost at *
        omega
    exact mono E (List.Subset.refl _)
  rw [len] at b
  exact ⟨val,by omega⟩

theorem four_points (len : E.length = 4)
    {x y : α} (hx : x ∈ E) (hy : y ∈ E) (ne : x ≠ y) :
    ∃ z w, E.Perm [x,y,z,w] := by
  have p := (List.perm_cons_erase hx).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hy)).cons x)
  have l := p.length_eq
  generalize (E.erase x).erase y = L at l p
  match L with
  | [z,w] => exact ⟨z,w,p⟩
  | [] | [_] | _::_::_::_ => simp [len] at l

/-- A triggered proper constraint leaves at most 12 of the 16 settings.
If it also forbids the complementary pair, the cost is at most 60 Z. -/
theorem local_active (nd : E.Nodup) (len : E.length = 4)
    (h : RowExcess.clean E F) (hf : f ∈ F) (a : fires E f []) :
    Z 1 1 E F ≤ 12 ∧ (E.map (price E F)).sum ≤ 86*Z 1 1 E F ∧
    (¬ (two E f ∧ free F ([] ++ outside f E)) →
      (E.map (price E F)).sum ≤ 84*Z 1 1 E F) := by
  obtain ⟨n,s⟩ := fired.mp a
  obtain ⟨x,hx,y,hy,ne,k⟩ := (h.2 f hf).resolve_left n
  have t : f ⊆ [x,y] := fun z hz => k z hz (s hz)
  have pn : [x,y].Nodup := by simp [ne]
  have sub : [x,y] ⊆ E := by simp [List.cons_subset,hx,hy]
  have small : Z 1 1 E F ≤ Z 1 1 E [[x,y]] := by
    apply mass_mono
    intro A fr
    exact fun g hg r => by
      have eq : g = [x,y] := by simpa using hg
      subst g
      exact fr f hf (List.Subset.trans t r)
  have size := avoid_size nd len pn sub
  simp only [List.length_cons,List.length_nil] at size
  have pair1 := pair nd hx hy ne (F := F) (fun b => b f hf t)
  obtain ⟨z,w,p⟩ := four_points len hx hy ne
  have hz : z ∈ E := p.symm.subset (by simp)
  have hw : w ∈ E := p.symm.subset (by simp)
  have nz := p.nodup nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nz
  have ez := each (F := F) nd hz
  have ew := each (F := F) nd hw
  rw [(p.map (price E F)).sum_nat]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  refine ⟨by omega,by omega,?_⟩
  intro bad
  by_cases u : x ∈ f
  · by_cases v : y ∈ f
    · have subzw : outside f E ⊆ [z,w] := by
        intro b hb
        obtain ⟨be,bf⟩ := List.mem_filter.mp hb
        have := p.subset be
        simp only [decide_eq_true_eq] at bf
        simp at this ⊢
        grind
      have no : ¬free F [z,w] := fun ok => bad
        ⟨⟨x,hx,y,hy,ne,u,v⟩,free_down F subzw ok⟩
      have q := pair nd hz hw nz.2.2.1 no
      omega
    · have subx : f ⊆ [x] := by intro b hb; have := t hb; simp at this ⊢; grind
      have zero : price E F x = 0 := by unfold price cost; rw [hit_zero hf subx]; simp
      have := each (F := F) nd hy
      omega
  · have suby : f ⊆ [y] := by intro b hb; have := t hb; simp at this ⊢; grind
    have zero : price E F y = 0 := by unfold price cost; rw [hit_zero hf suby]; simp
    have := each (F := F) nd hx
    omega

def cut (x : α) (f : List α) := f.filter fun z => decide (z ≠ x)

theorem cut_on {x : α} (out : x ∉ E) (f : List α) {z : α} (m : z ∈ E) :
    z ∈ cut x f ↔ z ∈ f := by
  have ne : z ≠ x := fun u => out (u ▸ m)
  simp [cut,ne]

theorem cut_fires {x : α} (out : x ∉ E) :
    fires E f (x::A) ↔ fires E (cut x f) A := by
  have s : E ⊆ cut x f ↔ E ⊆ f :=
    ⟨fun h z hz => (cut_on out f hz).mp (h hz),fun h z hz => (cut_on out f hz).mpr (h hz)⟩
  unfold fires
  rw [s,← outside_iff,← outside_iff]
  apply and_congr_right
  intro _
  constructor
  · intro sub z hz
    obtain ⟨m,n⟩ := List.mem_filter.mp hz
    have := sub m
    simp at this n ⊢
    grind
  · intro sub z hz
    by_cases ne : z = x
    · simp [ne]
    · have := sub (List.mem_filter.mpr ⟨hz,decide_eq_true ne⟩)
      simp at this ⊢
      grind

theorem active_pin {x : α} (out : x ∉ E) (F : List (List α)) (A : List α) :
    active E F (x::A) ↔ active E (RowExcess.pin x F) A := by
  constructor
  · rintro ⟨f,hf,a⟩
    exact ⟨cut x f,List.mem_map_of_mem (f := cut x) hf,(cut_fires out).mp a⟩
  · rintro ⟨g,hg,a⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact ⟨f,hf,(cut_fires out).mpr a⟩

theorem eligible_pin {x : α} (out : x ∉ E) (F : List (List α)) (A : List α) :
    eligible E F (x::A) ↔ eligible E (RowExcess.pin x F) A := by
  have ok (f : List α) :
      (two E f ∧ free F ((x::A) ++ outside f E)) ↔
      (two E (cut x f) ∧ free (RowExcess.pin x F) (A ++ outside (cut x f) E)) := by
    have t : two E f ↔ two E (cut x f) := by
      unfold two
      constructor <;> rintro ⟨y,hy,z,hz,n,b,c⟩
      · exact ⟨y,hy,z,hz,n,(cut_on out f hy).mpr b,(cut_on out f hz).mpr c⟩
      · exact ⟨y,hy,z,hz,n,(cut_on out f hy).mp b,(cut_on out f hz).mp c⟩
    have u : outside (cut x f) E = outside f E := by
      apply List.filter_congr
      intro z hz
      simp only [cut_on out f hz]
    rw [t,u,List.cons_append,RowExcess.pin_free]
  constructor
  · intro h g hg a
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact (ok f).mp (h f hf ((cut_fires out).mpr a))
  · intro h f hf a
    exact (ok f).mpr (h (cut x f) (List.mem_map_of_mem (f := cut x) hf) ((cut_fires out).mp a))

theorem W_cons {x : α} (out : x ∉ E) (V : List α) (F : List (List α)) :
    W E (x::V) F = W E V F + W E V (RowExcess.pin x F) := by
  have u (A : List α) : outside E (x::A) = x::outside E A := by simp [Partition.outside,out]
  simp only [W,mass,Nat.one_mul,u,RowExcess.pin_free,eligible_pin out,active_pin out]

private theorem W_local (E : List α) (F : List (List α)) :
    W E E F = if eligible E F [] ∧ active E F [] then Z 1 1 E F else 0 := by
  have eq : W E E F =
      mass 1 1 E (fun A => free F A ∧ eligible E F [] ∧ active E F []) := by
    apply FreeBits.mass_local
    intro A s
    have u : outside E A = [] := List.filter_eq_nil_iff.mpr fun z hz => by simp [s.subset hz]
    rw [u]
  rw [eq]
  split
  · rename_i h
    simp [h,Z]
  · rename_i h
    simp only [h,and_false,Concentration.mass_false]

/-- Joint fibre counts. Ordinary outside states have 15 completions.
The exceptional ones have at most 12 and pay an extra 2 per completion. -/
theorem collect (nd : E.Nodup) (len : E.length = 4) (h : RowExcess.clean E F)
    (O : List α) (dis : ∀ x ∈ O, x ∉ E) :
    (E.map (price (O++E) F)).sum ≤ 84*Z 1 1 (O++E) F + 2*W E (O++E) F ∧
    W E (O++E) F ≤ 12*exceptional E O F ∧
    W E (O++E) F + 15*ordinary E O F ≤ Z 1 1 (O++E) F := by
  induction O generalizing F with
  | nil =>
    simp only [List.nil_append,W_local,exceptional,ordinary,mass]
    by_cases yes : active E F []
    · obtain ⟨f,hf,a⟩ := yes
      have ⟨size,b,_⟩ := local_active nd len h hf a
      by_cases good : eligible E F []
      · simp only [show active E F [] from ⟨f,hf,a⟩,good,not_true_eq_false,true_and,
          false_and,↓reduceIte]
        omega
      · obtain ⟨g,hg,t,bad⟩ : ∃ g ∈ F, fires E g [] ∧ ¬(two E g ∧ free F ([] ++ outside g E)) :=
          Classical.byContradiction fun no => good fun g hg t =>
            Classical.byContradiction fun b => no ⟨g,hg,t,b⟩
        have u := (local_active nd len h hg t).2.2 bad
        simp only [show active E F [] from ⟨f,hf,a⟩,good,and_false,false_and,↓reduceIte]
        omega
    · have ⟨s,b⟩ := bare nd len h yes
      simp only [yes,and_false,false_and,↓reduceIte]
      split <;> omega
  | cons x O ih =>
    have out := dis x (.head _)
    have d : ∀ y ∈ O, y ∉ E := fun y hy => dis y (.tail _ hy)
    obtain ⟨a,b,c⟩ := ih h d
    obtain ⟨p,q,r⟩ := ih (RowExcess.pin_clean out h) d
    have m := RowSharp.mix out (O++E) F
    have z : Z 1 1 (x::(O++E)) F = Z 1 1 (O++E) F + Z 1 1 (O++E) (RowExcess.pin x F) := by
      simp only [Z,mass,Nat.one_mul,RowExcess.pin_free]
    simp only [List.cons_append,W_cons out,z,exceptional,ordinary,mass,Nat.one_mul,
      active_pin out,eligible_pin out] at *
    omega

/-- The list P can be any list of outside pairs witnessing the
unprotected partners. It need not include paired symmetric differences. -/
def Covers (E V : List α) (F P : List (List α)) :=
  ∀ f ∈ F, f ⊆ V → ¬ E ⊆ f → two E f → free F (outside E f ++ outside f E) →
    ∃ r ∈ P, r ⊆ outside E f

def risk (V : List α) (F P : List (List α)) :=
  mass 1 1 V fun A => ¬free P A ∧ free F A

variable {P : List (List α)}

theorem trigger (s : E ⊆ V) (cov : Covers E V F P) (sub : A ⊆ V)
    (a : active E F A) (b : eligible E F A) : ¬free P A := by
  obtain ⟨f,hf,z⟩ := a
  obtain ⟨t,u⟩ := b f hf z
  have sv : f ⊆ V := by
    intro x hx
    by_cases h : x ∈ E
    · exact s h
    · exact sub (z.2 (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
  have ok : free F (outside E f ++ outside f E) := by
    refine free_down F ?_ u
    intro x hx
    exact List.mem_append.mpr ((List.mem_append.mp hx).imp (fun m => z.2 m) id)
  obtain ⟨r,hr,w⟩ := cov f hf sv z.1 t ok
  exact fun g => g r hr (List.Subset.trans w z.2)

theorem W_risk (s : E ⊆ V) (cov : Covers E V F P) : W E V F ≤ risk V F P := by
  apply FreeBits.mass_sublist (.refl V)
  rintro A h ⟨fr,b,a⟩
  have sub : outside E A ⊆ A := List.filter_sublist.subset
  exact ⟨fun no => trigger s cov (List.Subset.trans sub h.subset) a b (free_down P sub no),fr⟩

theorem risk_bound (nv : V.Nodup) (F : List (List α))
    (pairs : ∀ r ∈ P, r.Nodup ∧ r ⊆ V ∧ r.length = 2) :
    risk V F P ≤ Z 1 1 V F ∧ 4*risk V F P ≤ P.length*Z 1 1 V F := by
  refine ⟨mass_mono _ _ V fun _ h => h.2,?_⟩
  have u := Concentration.any_le V P (fun r A => r ⊆ A ∧ free F A)
  have w : risk V F P ≤ mass 1 1 V (fun A => ∃ r ∈ P, r ⊆ A ∧ free F A) := by
    apply mass_mono
    rintro A ⟨a,b⟩
    exact Classical.byContradiction fun n => a fun r hr t => n ⟨r,hr,t,b⟩
  refine Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_trans w u)) ?_
  clear w u
  induction P with
  | nil => simp
  | cons r P ih =>
    obtain ⟨n,s,l⟩ := pairs r (.head _)
    have one : 4*hit 1 1 V F r ≤ Z 1 1 V F := by simpa [l] using upper 1 1 nv n s F
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul P.length,
      Nat.add_comm (P.length * _)]
    apply Nat.add_le_add one
    exact ih (fun g hg => pairs g (.tail _ hg))

/-- The outside assignments eligible for a charge form a down-set.
Harris is used on the product law of those outside bits. -/
theorem exterior (no : O.Nodup) (s : E ⊆ V) (ov : O ⊆ V)
    (cov : Covers E V F P)
    (pairs : ∀ r ∈ P, r.Nodup ∧ r ⊆ O ∧ r.length = 2) :
    3^P.length * (ordinary E O F + exceptional E O F) ≤
      4^P.length * ordinary E O F := by
  have total : ordinary E O F + exceptional E O F = mass 1 1 O (eligible E F) :=
    Partition.split _ _ _ _ _
  rw [total]
  have low : 3^P.length * 2^O.length ≤ 4^P.length * Z 1 1 O P :=
    row_lower 1 1 (by decide) no pairs
  have corr := harris 1 1 O (free_down P) (eligible_down E F)
  have small : mass 1 1 O (fun A => free P A ∧ eligible E F A) ≤ ordinary E O F := by
    apply FreeBits.mass_sublist (.refl O)
    rintro A a ⟨g,h⟩
    exact ⟨fun b => trigger s cov (List.Subset.trans a.subset ov) b h g,h⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := O.length) (by decide : 0 < 2))
  calc
    _ = (3^P.length * 2^O.length) * mass 1 1 O (eligible E F) := by ac_rfl
    _ ≤ (4^P.length * Z 1 1 O P) * mass 1 1 O (eligible E F) := Nat.mul_le_mul_right _ low
    _ = 4^P.length * (Z 1 1 O P * mass 1 1 O (eligible E F)) := Nat.mul_assoc _ _ _
    _ ≤ 4^P.length * (2^O.length * ordinary E O F) :=
      Nat.mul_le_mul_left _ (Nat.le_trans corr (Nat.mul_le_mul_left _ small))
    _ = _ := by ac_rfl

theorem combine {u v z w q p : Nat} (h : w ≤ 12*v) (k : w+15*u ≤ z)
    (d : q*(u+v) ≤ p*u) (l : q ≤ p) : (4*p+q)*w ≤ 4*(p-q)*z := by
  have a : q*v ≤ (p-q)*u := by rw [Nat.sub_mul]; rw [Nat.mul_add] at d; omega
  have b : q*w ≤ 12*((p-q)*u) := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ a
  have c := Nat.mul_le_mul_left (p-q) k
  rw [Nat.mul_add,Nat.mul_left_comm (p-q) 15] at c
  rw [show 4*p+q = 4*(p-q)+5*q by omega,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_assoc 4 _ z]
  omega

theorem to_front (nv : V.Nodup) (nd : E.Nodup) (s : E ⊆ V) :
    V.Perm (outside E V ++ E) := by
  have dis (x : α) (hx : x ∈ outside E V) : x ∉ E :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have no : (outside E V ++ E).Nodup := List.nodup_append.mpr
    ⟨nv.filter _, nd,fun x hx y hy e => dis x hx (e.symm ▸ hy)⟩
  apply (List.perm_ext_iff_of_nodup nv no).mpr
  intro x
  by_cases hx : x ∈ E
  · simp [hx,s hx]
  · simp [Partition.outside,hx]

theorem counts (nv : V.Nodup) (nd : E.Nodup) (len : E.length = 4) (s : E ⊆ V)
    (h : RowExcess.clean E F) :
    (E.map (price V F)).sum ≤ 84*Z 1 1 V F + 2*W E V F ∧
    W E V F ≤ 12*exceptional E (outside E V) F ∧
    W E V F + 15*ordinary E (outside E V) F ≤ Z 1 1 V F := by
  let O := outside E V
  have p := to_front nv nd s
  have z := Swap.Z_perm p F
  have eq : price V F = price (O++E) F := by
    funext x
    have w : hit 1 1 V F [x] = hit 1 1 (O++E) F [x] := by
      apply Swap.mass_perm 1 1 p
      intro A B e
      simp only [List.cons_subset,List.nil_subset,and_true]
      exact and_congr (e x) (Swap.free_sym F A B e)
    unfold price; rw [w,z]
  have we : W E V F = W E (O++E) F := by
    apply Swap.mass_perm 1 1 p
    intro A B e
    have m (x : α) : x ∈ outside E A ↔ x ∈ outside E B := by simp [Partition.outside,e x]
    have a : outside E A ⊆ outside E B := fun x => (m x).mp
    have b : outside E B ⊆ outside E A := fun x => (m x).mpr
    have mono {R T : List α} (t : R ⊆ T) : active E F R → active E F T :=
      fun ⟨f,hf,n,u⟩ => ⟨f,hf,n,List.Subset.trans u t⟩
    exact and_congr (Swap.free_sym F A B e)
      (and_congr ⟨eligible_down E F b,eligible_down E F a⟩ ⟨mono a,mono b⟩)
  rw [eq,z,we]
  exact collect nd len h O fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2

/-- (357), with any covering list of outside pairs. -/
theorem corrected (nv : V.Nodup) (nd : E.Nodup) (len : E.length = 4) (s : E ⊆ V)
    (h : RowExcess.clean E F) (cov : Covers E V F P) :
    (E.map (price V F)).sum ≤ 84*Z 1 1 V F + 2*risk V F P :=
  Nat.le_trans (counts nv nd len s h).1 (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (W_risk s cov)) _)

/-- Write d for the length of P and q=(3/4)^d. The true exceptional
probability is bounded by 4(1-q)/(4+q), sharp for a common pair. -/
theorem geometric (nv : V.Nodup) (nd : E.Nodup) (len : E.length = 4) (s : E ⊆ V)
    (h : RowExcess.clean E F) (cov : Covers E V F P)
    (pairs : ∀ r ∈ P, r.Nodup ∧ r ⊆ outside E V ∧ r.length = 2) :
    (4*4^P.length + 3^P.length)*W E V F ≤ 4*(4^P.length - 3^P.length)*Z 1 1 V F :=
  combine (counts nv nd len s h).2.1 (counts nv nd len s h).2.2
    (exterior (nv.filter _) s List.filter_sublist.subset cov pairs)
    (Nat.pow_le_pow_left (by decide) _)

/-- Use keep = True for all two-point partners, or filter further by
testing whether the symmetric difference contains a forbidden set. -/
def partners (E V : List α) (F : List (List α)) (keep : List α → Prop) :=
  (F.filter fun f => decide (f ⊆ V ∧ ¬ E ⊆ f ∧ two E f ∧ keep f)).map (outside E)

theorem covered (keep : List α → Prop)
    (test : ∀ f ∈ F, free F (outside E f ++ outside f E) → keep f) :
    Covers E V F (partners E V F keep) := by
  intro f hf s n t h
  exact ⟨outside E f,List.mem_map.mpr
    ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true ⟨s,n,t,test f hf h⟩⟩,rfl⟩,List.Subset.refl _⟩

theorem sizes (V : List α) (h : RowExcess.clean E F)
    (four : ∀ f ∈ F, f.Nodup ∧ f.length = 4) (keep : List α → Prop) :
    ∀ r ∈ partners E V F keep, r.Nodup ∧ r ⊆ outside E V ∧ r.length = 2 := by
  intro r hr
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
  obtain ⟨m,hh⟩ := List.mem_filter.mp hf
  obtain ⟨s,n,⟨x,hx,y,hy,ne,xf,yf⟩,_⟩ := of_decide_eq_true hh
  obtain ⟨nd,len⟩ := four f m
  refine ⟨nd.filter _,fun z hz => ?_,?_⟩
  · obtain ⟨a,b⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨s a,b⟩
  · obtain ⟨u,_,v,_,_,b⟩ := (h.2 f m).resolve_left n
    let sel := fun z => decide (z ∉ E)
    let L := f.filter fun z => !sel z
    have low : [x,y] ⊆ L := by simp [L,sel,List.cons_subset,hx,hy,xf,yf]
    have up : L ⊆ [u,v] := by
      intro z hz
      have ⟨a,c⟩ : z ∈ f ∧ z ∈ E := by simpa [L,sel] using hz
      exact b z a c
    have l := (show [x,y].Nodup by simp [ne]).length_le_of_subset low
    have t := (show L.Nodup from nd.filter _).length_le_of_subset up
    have eq : (outside E f ++ L).length = f.length := (List.filter_append_perm sel f).length_eq
    rw [List.length_append] at eq
    simp only [List.length_cons,List.length_nil] at l t
    omega

open Collisions

theorem cube_clean {N : Nat} {q : Quad} {F : List (List Nat)}
    (valid : ∀ f ∈ F, ∃ r, Good N r ∧ f = RowExcess.support r)
    (g : Good N q) (mem : RowExcess.support q ∈ F) :
    RowExcess.clean (RowExcess.support q) F := by
  refine ⟨mem,?_⟩
  intro f hf
  obtain ⟨r,h,rfl⟩ := valid f hf
  exact RowExcess.intersection g h

/-- All of (357) for an induced sample, even in a subpool.
List lengths count occurrences. One can give each support just once. -/
theorem cubes {N : Nat} {q : Quad} {V : List Nat} {F : List (List Nat)}
    (nv : V.Nodup) (valid : ∀ f ∈ F, ∃ r, Good N r ∧ f = RowExcess.support r)
    (g : Good N q) (mem : RowExcess.support q ∈ F) (s : RowExcess.support q ⊆ V)
    (keep : List Nat → Prop)
    (test : ∀ f ∈ F, free F (outside (RowExcess.support q) f ++ outside f (RowExcess.support q))
      → keep f) :
    let E := RowExcess.support q
    let P := partners E V F keep
    let z := Z 1 1 V F
    (E.map (price V F)).sum ≤ 84*z + 2*W E V F ∧ W E V F ≤ risk V F P ∧
    (risk V F P ≤ z ∧ 4*risk V F P ≤ P.length*z) ∧
    (4*4^P.length+3^P.length)*W E V F ≤ 4*(4^P.length-3^P.length)*z := by
  have h := cube_clean valid g mem
  have four : ∀ f ∈ F, f.Nodup ∧ f.length = 4 := by
    intro f hf
    obtain ⟨r,v,rfl⟩ := valid f hf
    exact ⟨v.nodup,rfl⟩
  have hp := sizes V h four keep
  have c := covered (V := V) keep test
  exact ⟨(counts nv g.nodup rfl s h).1,W_risk s c,risk_bound nv F (fun r hr =>
    ⟨(hp r hr).1,List.Subset.trans (hp r hr).2.1 List.filter_sublist.subset,(hp r hr).2.2⟩),
    geometric nv g.nodup rfl s h c hp⟩

end
end Erdos1206.PairCharge
