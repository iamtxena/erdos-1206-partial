import Erdos1206.PairCharge

/-!
Only the pair of low marginals can incur a positive correction.
The high set is chosen once, before conditioning. Shifting the affine
score by 77 per vertex keeps all arithmetic in Nat.
-/
namespace Erdos1206.PairCharge
open Partition RowSharp
noncomputable section
open Classical
variable {α : Type} {E V O A f : List α} {F P : List (List α)}
variable (H : α → Prop)

def high (V : List α) (F : List (List α)) (x : α) := 7*Z 1 1 V F < 15*hit 1 1 V F [x]

def focus (E f : List α) := ∀ x ∈ E, H x ↔ x ∉ f

def critical (E : List α) (F : List (List α)) (A : List α) :=
  active E F A ∧ eligible E F A ∧ ∀ f ∈ F, fires E f A → focus H E f

def score (V : List α) (F : List (List α)) (x : α) :=
  if H x then 210*hit 1 1 V F [x] else 45*hit 1 1 V F [x] + 77*Z 1 1 V F

theorem affine (E V : List α) (F : List (List α)) :
    (E.map (score H V F)).sum ≤ (E.map (price V F)).sum + E.length*(77*Z 1 1 V F) ∧
    (E.map (score (high V F) V F)).sum =
      (E.map (price V F)).sum + E.length*(77*Z 1 1 V F) := by
  induction E with
  | nil => simp
  | cons x E ih =>
    have a : score H V F x ≤ price V F x + 77*Z 1 1 V F := by
      unfold score price cost
      split <;> omega
    have b : score (high V F) V F x = price V F x + 77*Z 1 1 V F := by
      unfold score high price cost
      split <;> omega
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul E.length]
    omega

/-- Linearize at the unconditional marginals. If a pair is forbidden,
only labelling both its endpoints low and both others high can cost extra. -/
theorem wrong_pair (nd : E.Nodup) (len : E.length = 4) (h : RowExcess.clean E F)
    (hf : f ∈ F) (a : fires E f []) (t : two E f) (bad : ¬focus H E f) :
    (E.map (score H E F)).sum ≤ 392*Z 1 1 E F := by
  obtain ⟨x,hx,y,hy,ne,xf,yf⟩ := t
  obtain ⟨n,s⟩ := fired.mp a
  obtain ⟨u,_,v,_,_,k⟩ := (h.2 f hf).resolve_left n
  have sub : f ⊆ [x,y] := by
    intro w hw
    have := k x xf hx
    have := k y yf hy
    have := k w hw (s hw)
    simp at *
    grind
  have rev : f ⊆ [y,x] := by intro w hw; have := sub hw; simp at *; grind
  have p := hit_step nd hx F [y] (by simp [ne])
  have q := hit_step nd hy F [x] (by simp [Ne.symm ne])
  rw [hit_zero hf sub] at p
  rw [hit_zero hf rev] at q
  obtain ⟨z,w,r⟩ := four_points len hx hy ne
  have hz : z ∈ E := r.symm.subset (by simp)
  have hw : w ∈ E := r.symm.subset (by simp)
  have nz := r.nodup nd
  simp at nz
  have mismatch : ¬(¬ H x ∧ ¬ H y ∧ H z ∧ H w) := by
    intro pat
    apply bad
    intro b hb
    have := r.subset hb
    have bk : b ∈ f → b ∈ [x,y] := fun m => sub m
    simp at this bk
    grind
  have := half (F := F) nd hx
  have := half (F := F) nd hy
  have := half (F := F) nd hz
  have := half (F := F) nd hw
  rw [(r.map (score H E F)).sum_nat]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,score]
  split <;> split <;> split <;> split <;> first | omega | grind

theorem critical_pin {x : α} (out : x ∉ E) (F : List (List α)) (A : List α) :
    critical H E F (x::A) ↔ critical H E (RowExcess.pin x F) A := by
  unfold critical
  rw [active_pin out,eligible_pin out]
  have ok (r) : focus H E (cut x r) ↔ focus H E r := by
    exact forall_congr' fun z => forall_congr' fun hz =>
      iff_congr Iff.rfl (not_congr (cut_on out r hz))
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h g hg a
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact (ok f).mpr (h f hf ((cut_fires out).mpr a))
  · intro h f hf a
    exact (ok f).mp (h (cut x f) (List.mem_map_of_mem (f := cut x) hf) ((cut_fires out).mp a))

private theorem add_score {x : α} (out : x ∉ E) (V : List α) (F : List (List α)) :
    (E.map (score H (x::V) F)).sum = (E.map (score H V F)).sum +
      (E.map (score H V (RowExcess.pin x F))).sum := by
  induction E with
  | nil => simp
  | cons y E ih =>
    obtain ⟨n,o⟩ : x ≠ y ∧ x ∉ E := by simpa using out
    have old := ih o
    have z : Z 1 1 (x::V) F = Z 1 1 V F + Z 1 1 V (RowExcess.pin x F) := by
      simp only [Z,mass,Nat.one_mul,RowExcess.pin_free]
    have w : hit 1 1 (x::V) F [y] = hit 1 1 V F [y]
        + hit 1 1 V (RowExcess.pin x F) [y] := by
      simp [hit,mass,RowExcess.pin_free,Ne.symm n]
    have now : score H (x::V) F y = score H V F y + score H V (RowExcess.pin x F) y := by
      unfold score
      rw [z,w]
      split <;> omega
    simp only [List.map_cons,List.sum_cons,old,now]
    omega

theorem focus_counts (nd : E.Nodup) (len : E.length = 4) (h : RowExcess.clean E F)
    (O : List α) (dis : ∀ x ∈ O, x ∉ E) :
    let b := (E.map (score H (O++E) F)).sum - 392*Z 1 1 (O++E) F
    b ≤ 24*mass 1 1 O (fun A => critical H E F A) ∧
    b+30*ordinary E O F ≤ 2*Z 1 1 (O++E) F := by
  induction O generalizing F with
  | nil =>
    simp only [List.nil_append,ordinary,mass]
    have t := (affine H E E F).1
    rw [len] at t
    by_cases active' : active E F []
    · obtain ⟨f,hf,a⟩ := active'
      have ⟨size,b,_⟩ := local_active nd len h hf a
      have m : active E F [] := ⟨f,hf,a⟩
      simp only [m,not_true_eq_false,false_and,↓reduceIte]
      split
      · omega
      · rename_i no
        have le : (E.map (score H E F)).sum ≤ 392*Z 1 1 E F := by
          apply Nat.le_of_not_gt
          intro gt
          have ok (r) (hr : r ∈ F) (fire : fires E r []) :
              two E r ∧ free F ([] ++ outside r E) :=
            Classical.byContradiction fun n => by
              have := (local_active nd len h hr fire).2.2 n
              omega
          apply no
          exact ⟨m,ok,fun r hr fire => Classical.byContradiction fun n =>
            Nat.not_le_of_lt gt (wrong_pair H nd len h hr fire (ok r hr fire).1 n)⟩
        omega
    · obtain ⟨eq,b⟩ := bare nd len h active'
      split <;> split <;> omega
  | cons x O ih =>
    have out := dis x (.head _)
    have d : ∀ y ∈ O, y ∉ E := fun y hy => dis y (.tail _ hy)
    obtain ⟨a,b⟩ := ih h d
    obtain ⟨p,q⟩ := ih (RowExcess.pin_clean out h) d
    have z : Z 1 1 (x::(O++E)) F = Z 1 1 (O++E) F + Z 1 1 (O++E) (RowExcess.pin x F) := by
      simp only [Z,mass,Nat.one_mul,RowExcess.pin_free]
    simp only [List.cons_append,add_score H out,z,ordinary,mass,Nat.one_mul,
      active_pin out,eligible_pin out,critical_pin H out] at *
    omega

/-- On every critical exterior state some listed pair is needed for
every trigger. This condition permits repetitions of a support. -/
def sole (E : List α) (F : List (List α)) (r A : List α) :=
  ∀ f ∈ F, fires E f A → r ⊆ outside E f

def SoleCover (E O : List α) (F P : List (List α)) :=
  ∀ A, A ⊆ O → critical H E F A → ∃ r ∈ P, r ⊆ A ∧ sole E F r A

theorem sole_count (no : O.Nodup) (cov : SoleCover H E O F P)
    (pairs : ∀ r ∈ P, r.Nodup ∧ r ⊆ O ∧ r.length = 2) :
    3*mass 1 1 O (fun A => critical H E F A) ≤ P.length*ordinary E O F := by
  let g := fun r A => r ⊆ A ∧ sole E F r A
  have one (r) (hr : r ∈ P) : 3*mass 1 1 O (g r) ≤ ordinary E O F := by
    obtain ⟨n,s,l⟩ := pairs r hr
    have d : Down (sole E F r) := fun _ _ sub h f hf a =>
      h f hf ⟨a.1,List.Subset.trans a.2 sub⟩
    have b := Partition.avoid 1 1 (by decide) no n s d
    have t := Partition.split 1 1 O (sole E F r) (r ⊆ ·)
    have m : mass 1 1 O (fun A => ¬r ⊆ A ∧ sole E F r A) ≤ ordinary E O F := by
      apply mass_mono
      intro A a
      have off : ¬ active E F A := fun ⟨f,hf,x⟩ => a.1 (List.Subset.trans (a.2 f hf x) x.2)
      exact ⟨off,fun f hf x => False.elim (off ⟨f,hf,x⟩)⟩
    rw [l,← t] at b
    unfold g
    omega
  have v : mass 1 1 O (fun A => critical H E F A) ≤
      (P.map fun r => mass 1 1 O (g r)).sum :=
    Nat.le_trans (FreeBits.mass_sublist (.refl O) _ _ fun A h => cov A h.subset)
      (Concentration.any_le O P g)
  refine Nat.le_trans (Nat.mul_le_mul_left 3 v) ?_
  clear v cov pairs
  induction P with
  | nil => simp
  | cons r P ih =>
    rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul P.length,Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => one y (.tail r hy)) (one r (.head _))

/-- The extra charge in (357) is at most (2/45) · 4d/(15+4d)
for a list of d mutually exclusive partners on the low pair. -/
theorem focused (nv : V.Nodup) (nd : E.Nodup) (len : E.length = 4) (s : E ⊆ V)
    (h : RowExcess.clean E F) (cov : SoleCover (high V F) E (outside E V) F P)
    (pairs : ∀ r ∈ P, r.Nodup ∧ r ⊆ outside E V ∧ r.length = 2) :
    (15+4*P.length)*((E.map (price V F)).sum-84*Z 1 1 V F) ≤
      8*P.length*Z 1 1 V F := by
  let O := outside E V
  have p := to_front nv nd s
  have z := Swap.Z_perm p F
  have eq : score (high V F) V F = score (high V F) (O++E) F := by
    funext x
    have w : hit 1 1 V F [x] = hit 1 1 (O++E) F [x] := by
      apply Swap.mass_perm 1 1 p
      intro A B e
      simp only [List.cons_subset,List.nil_subset,and_true]
      exact and_congr (e x) (Swap.free_sym F A B e)
    unfold score; rw [w,z]
  obtain ⟨a,b⟩ := focus_counts (high V F) nd len h O fun _ hx => outside_not_mem hx
  rw [← eq,← z] at a b
  have m := (affine (high V F) E V F).2
  rw [len] at m
  have c := sole_count (O := O) _ (nv.filter _) cov pairs
  let t := (E.map (price V F)).sum-84*Z 1 1 V F
  have l : t ≤ 8*(P.length*ordinary E O F) := by unfold t; omega
  have u : t+30*ordinary E O F ≤ 2*Z 1 1 V F := by unfold t; omega
  have d := Nat.mul_le_mul_left P.length u
  rw [Nat.mul_add,Nat.mul_left_comm P.length 30,Nat.mul_left_comm P.length 2] at d
  change (15+4*P.length)*t ≤ _
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  omega

end
end Erdos1206.PairCharge
