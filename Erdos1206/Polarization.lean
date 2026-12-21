import Erdos1206.Residual

/-! Degree-zero residual vertices and the power estimate for averaging
over restriction sizes. The entropy inequality giving the recurrence
in the application is separate. -/
namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type} {V : List α} {v : α}

def sets : List α → List (List α)
  | [] => [[]]
  | x :: V => sets V ++ (sets V).map (x :: ·)

theorem sets_valid (nd : V.Nodup) {S : List α} (hs : S ∈ sets V) :
    S.Nodup ∧ S ⊆ V := by
  induction V generalizing S with
  | nil => simp [sets] at hs; simp [hs]
  | cons x V ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp hs with h|h
    · obtain ⟨n,s⟩ := ih nd h
      exact ⟨n,List.subset_cons_of_subset _ s⟩
    obtain ⟨T,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨n,s⟩ := ih nd ht
    exact ⟨List.nodup_cons.mpr ⟨fun h => out (s h),n⟩,List.cons_subset_cons _ s⟩

theorem sets_diff (nd : V.Nodup) :
    (sets V).Pairwise (fun S T => ¬(S ⊆ T ∧ T ⊆ S)) := by
  induction V with
  | nil => simp [sets]
  | cons x V ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have strip {S T} (hs : S ∈ sets V) (sub : x::S ⊆ x::T) : S ⊆ T :=
      fun y hy => (List.mem_cons.mp (sub (.tail _ hy))).resolve_left
        (fun eq => out ((sets_valid nd hs).2 (eq ▸ hy)))
    refine List.pairwise_append.mpr ⟨ih nd,List.pairwise_map.mpr ?_,?_⟩
    · apply (ih nd).imp_of_mem
      intro S T hs ht ne both
      exact ne ⟨strip hs both.1,strip ht both.2⟩
    · intro S hs T ht both
      obtain ⟨W,_,rfl⟩ := List.mem_map.mp ht
      exact out ((sets_valid nd hs).2 (both.2 (.head _)))

theorem sets_cover (V T : List α) (s : T ⊆ V) :
    ∃ R ∈ sets V, R ⊆ T ∧ T ⊆ R := by
  induction V generalizing T with
  | nil => simp_all [sets]
  | cons x V ih =>
    let W := T.filter fun y => decide (y ≠ x)
    have sub : W ⊆ V := by
      intro y hy
      obtain ⟨h,n⟩ := List.mem_filter.mp hy
      exact (List.mem_cons.mp (s h)).resolve_left (of_decide_eq_true n)
    obtain ⟨R,hr,rw',wr⟩ := ih W sub
    have rt : R ⊆ T := fun _ h => (List.mem_filter.mp (rw' h)).1
    have tr (y) (hy : y ∈ T) (ne : y ≠ x) := wr (List.mem_filter.mpr ⟨hy,decide_eq_true ne⟩)
    by_cases h : x ∈ T
    · refine ⟨x::R,List.mem_append_right _ (List.mem_map.mpr ⟨R,hr,rfl⟩),
        List.cons_subset.mpr ⟨h,rt⟩,fun y hy => ?_⟩
      by_cases ne : y = x
      · simp [ne]
      exact .tail _ (tr y hy ne)
    exact ⟨R,List.mem_append_left _ hr,rt,fun y hy => tr y hy (fun eq => h (eq ▸ hy))⟩

private theorem union_le {β : Type} (V : List α) (L : List β) (g : β → Event α) :
    mass 1 1 V (fun A => ∃ t ∈ L, g t A) ≤ (L.map fun t => mass 1 1 V (g t)).sum := by
  induction L with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_false,List.map_nil,List.sum_nil]
    induction V <;> simp_all [mass]
  | cons t L ih =>
    have eq := split 1 1 V (fun A => ∃ u ∈ t::L, g u A) (g t)
    have left := mass_mono 1 1 V (g := fun A => ¬g t A ∧ ∃ u ∈ t::L, g u A)
      (h := fun A => ∃ u ∈ L, g u A) (by
        rintro A ⟨no,u,hu,yes⟩
        exact ⟨u,(List.mem_cons.mp hu).resolve_left (fun e => no (e ▸ yes)),yes⟩)
    have right := mass_mono 1 1 V (g := fun A => g t A ∧ ∃ u ∈ t::L, g u A)
      (h := g t) (fun _ h => h.1)
    rw [List.map_cons,List.sum_cons]
    omega

/-- Absent and individually available, with no nonsingleton minimal
obstruction containing this vertex. -/
def Isolated (V : List α) (F : List (List α)) (v : α) (A : List α) :=
  v ∉ A ∧ free F (v::A) ∧ ∀ T : List α, T ⊆ V → v ∉ T → T ≠ [] → ¬Residual F (v::T) A

/-- At each vertex the number of degree-zero available states is at
least 15 times the occupancy count minus 7 times the partition function. -/
theorem isolated_bound (nd : V.Nodup) (hv : v ∈ V) (F : List (List α))
    (size : ∀ f ∈ F, f.length ≤ 4) :
    15*hit 1 1 V F [v] ≤ 7*Z 1 1 V F + mass 1 1 V (Isolated V F v) := by
  let L := (sets V).filter fun T => decide (v ∉ T ∧ T ≠ [])
  let bad : Event α := fun A => ∃ T ∈ L, Residual F (v::T) A
  have valid (T) (h : T ∈ L) : T.Nodup ∧ T ⊆ V ∧ v ∉ T ∧ T ≠ [] := by
    obtain ⟨mem,test⟩ := List.mem_filter.mp h
    obtain ⟨n,s⟩ := sets_valid nd mem
    exact ⟨n,s,of_decide_eq_true test⟩
  have b : mass 1 1 V bad ≤ 7 * mass 1 1 V (fun A => free F A ∧ ¬free F (v::A)) :=
    Nat.le_trans (union_le V L (fun T => Residual F (v::T))) (degree F nd size v L valid
      ((sets_diff nd).filter _))
  let live : Event α := fun A => v ∉ A ∧ free F (v::A)
  have miss := split 1 1 V live bad
  have good := mass_mono 1 1 V (g := fun A => ¬ bad A ∧ live A) (h := Isolated V F v) (by
    rintro A ⟨no,ha,ok⟩
    refine ⟨ha,ok,fun T st out ne h => ?_⟩
    obtain ⟨R,hr,rt,tr⟩ := sets_cover V T st
    have nr : R ≠ [] := by
      rintro rfl
      simp at tr
      contradiction
    have rl : R ∈ L := List.mem_filter.mpr ⟨hr,decide_eq_true ⟨fun m => out (rt m),nr⟩⟩
    have m := List.cons_subset_cons v rt
    have n := List.cons_subset_cons v tr
    have ext {U W : List α} (a : U ⊆ W) : U ++ A ⊆ W ++ A :=
      List.append_subset.mpr ⟨List.Subset.trans a (List.subset_append_left _ _),
        List.subset_append_right _ _⟩
    exact no ⟨R,rl,fun x hx => h.1 x (m hx),fun yes => h.2.1 (free_down F (ext n) yes),
      fun f hf sub => List.Subset.trans m (h.2.2 f hf (List.Subset.trans sub (ext m)))⟩)
  have other := mass_mono 1 1 V (g := fun A => bad A ∧ live A)
    (h := bad) (fun _ h => h.1)
  have ins := move 1 1 nd (T := [v]) (by simp) (by simp [hv])
    (g := free F) (fun _ _ s _ => free_down F s)
  have pin := pin_one 1 1 nd hv (g := free F) (fun _ _ s _ => free_down F s)
  have z := split 1 1 V (free F) (fun A => free F (v::A))
  have eq : (fun A => free F (v::A) ∧ free F A) = (fun A => free F (v::A)) := by
    funext A; exact propext ⟨And.left,fun h =>
      ⟨h,free_down F (List.subset_cons_of_subset _ (List.Subset.refl _)) h⟩⟩
  have flip : (fun A => ¬free F (v::A) ∧ free F A) = (fun A => free F A ∧ ¬free F (v::A)) :=
    funext fun _ => propext And.comm
  rw [eq,flip] at z
  simp [hit,Z,Away] at ins ⊢
  unfold live at good miss other
  omega

end
end Erdos1206.Partition

namespace Erdos1206.Polarization

theorem tangent (n a b : Nat) :
    (n+1)*b*a^n ≤ b^(n+1) + n*a^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right a ih
    have cross : b*a^(n+1) + a*b^(n+1) ≤ a*a^(n+1) + b*b^(n+1) := by
      have aux (u v X Y : Nat) (le : u ≤ v) (more : X ≤ Y) : v*X + u*Y ≤ u*X + v*Y := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
        have := Nat.mul_le_mul_left d more
        grind
      rcases Nat.le_total a b with le|le
      · exact aux a b _ _ le (Nat.pow_le_pow_left le (n+1))
      · rw [Nat.add_comm (b*_),Nat.add_comm (a*a^(n+1))]
        exact aux b a _ _ le (Nat.pow_le_pow_left le (n+1))
    rw [Nat.mul_assoc ((n+1)*b),← Nat.pow_succ] at h
    rw [Nat.pow_succ b (n+1),Nat.pow_succ a (n+1)]
    grind

/-- Telescoping step with common integer denominator D, for exponent n+1.
Here b is the new normalized pressure, a the previous one, u the new
normalized lower bound for the fraction of isolated vertices times two. -/
theorem step {n j D a b u : Nat} (small : b ≤ D)
    (recurrence : b + (n+1)*j*b ≤ u + (n+1)*j*a) :
    (j+1)*b^(n+1) ≤ j*a^(n+1) + u*D^n := by
  have q := Nat.mul_le_mul_right (b^n) recurrence
  have t := Nat.mul_le_mul_left j (tangent n b a)
  have d := Nat.mul_le_mul_left u (Nat.pow_le_pow_left small n)
  simp only [Nat.pow_succ] at t ⊢
  grind

theorem telescope (n D : Nat) (a u : Nat → Nat)
    (bound : ∀ j, a (j+1) ≤ D)
    (recur : ∀ j, a (j+1) + (n+1)*j*a (j+1) ≤ u (j+1) + (n+1)*j*a j)
    (N : Nat) : N*a N^(n+1) ≤ D^n * ((List.range' 1 N).map u).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    have := step (bound N) (recur N)
    rw [← List.range'_append, List.map_append,List.sum_append]
    simp [Nat.add_comm 1]
    grind

end Erdos1206.Polarization
