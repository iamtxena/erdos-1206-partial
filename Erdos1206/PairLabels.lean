import Erdos1206.UniformBits
import Erdos1206.Collisions

/-!
Select one binary label at each coordinate. A row is retained if its
prescribed labels all agree. For each target separately it suffices to
have many rows with pairwise disjoint coordinates. Different targets can
use the same coordinates and prescribe incompatible labels.
-/
namespace Erdos1206.PairLabels
noncomputable section
open Classical Partition
variable {α β γ : Type} {V E : List α} {x : α}

/-- S encodes the coordinates labelled true. -/
def matchesOn (p : α → Prop) (E S : List α) := ∀ y ∈ E, y ∈ S ↔ p y

private theorem fair (nd : V.Nodup) (hx : x ∈ V) (b : Prop)
    (g : Event α) (sym : Swap.Sym g) (skip : ∀ A, g (x::A) ↔ g A) :
    2 * mass 1 1 V (fun A => (x ∈ A ↔ b) ∧ g A) = mass 1 1 V g := by
  have t := pin_one 1 1 nd hx (g := g)
    (fun A B s u => (sym A B (fun _ => ⟨fun a => s a,fun a => u a⟩)).mpr)
  simp only [skip,Nat.one_mul] at t
  by_cases h : b
  · simpa only [h,iff_true] using t
  · simp only [h,iff_false]
    have w := Partition.split 1 1 V g (fun A => x ∈ A)
    change 2 * mass 1 1 V (fun A => x ∈ A ∧ g A) = mass 1 1 V g at t
    omega

theorem pattern (nd : V.Nodup) (ne : E.Nodup) (s : E ⊆ V) (p : α → Prop)
    (g : Event α) (sym : Swap.Sym g) (skip : ∀ y ∈ E, ∀ A, g (y::A) ↔ g A) :
    2^E.length * mass 1 1 V (fun A => matchesOn p E A ∧ g A) = mass 1 1 V g := by
  induction E with
  | nil => simp [matchesOn]
  | cons y E ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp ne
    obtain ⟨yv,sub⟩ := List.cons_subset.mp s
    let h := fun A => matchesOn p E A ∧ g A
    have sym' : Swap.Sym h := by
      intro A B e
      simp only [h,matchesOn,e,sym A B e]
    have skip' (A) : h (y::A) ↔ h A := by
      have m (z) (hz : z ∈ E) : z ∈ y::A ↔ z ∈ A := by
        have no : z ≠ y := fun e => out (e ▸ hz)
        simp [no]
      unfold h
      rw [skip y (.head _)]
      apply and_congr_left
      intro _
      exact forall_congr' fun z => forall_congr' fun hz => iff_congr (m z hz) Iff.rfl
    have t := fair nd yv (p y) h sym' skip'
    have eq (A) : matchesOn p (y::E) A ∧ g A ↔ (y ∈ A ↔ p y) ∧ h A := by
      simp [matchesOn,h,and_assoc]
    simp only [eq,List.length_cons,Nat.pow_succ,Nat.mul_assoc,t]
    exact ih n sub (fun z hz => skip z (.tail _ hz))

variable (bits : β → List α) (want : β → α → Prop)

def misses (L : List β) (S : List α) := ∀ e ∈ L, ¬matchesOn (want e) (bits e) S

theorem disjoint_count (nd : V.Nodup) {L : List β} {k : Nat}
    (dis : (L.flatMap bits).Nodup) (valid : ∀ e ∈ L, bits e ⊆ V ∧ (bits e).length = k) :
    (2^k)^L.length * mass 1 1 V (misses bits want L) =
      (2^k-1)^L.length * 2^V.length := by
  induction L with
  | nil =>
    have eq : misses bits want [] = fun _ => True := by funext A; simp [misses]
    simp [eq,full]
  | cons e L ih =>
    rw [List.flatMap_cons,List.nodup_append] at dis
    obtain ⟨ne,n,d⟩ := dis
    obtain ⟨s,len⟩ := valid e (.head _)
    have g : Swap.Sym (misses bits want L) := by
      intro A B t
      simp only [misses,matchesOn,t]
    have m (x) (hx : x ∈ bits e) (A) : misses bits want L (x::A) ↔ misses bits want L A := by
      have eq (f) (hf : f ∈ L) : matchesOn (want f) (bits f) (x::A) ↔
          matchesOn (want f) (bits f) A := by
        have b (z) (hz : z ∈ bits f) : z ∈ x::A ↔ z ∈ A := by
          have ne : x ≠ z := d x hx z (List.mem_flatMap.mpr ⟨f,hf,hz⟩)
          simp [Ne.symm ne]
        exact forall_congr' fun z => forall_congr' fun hz => iff_congr (b z hz) Iff.rfl
      exact forall_congr' fun f => forall_congr' fun hf => not_congr (eq f hf)
    have u := pattern nd ne s (want e) _ g m
    rw [len] at u
    have w := Partition.split 1 1 V (misses bits want L) (matchesOn (want e) (bits e))
    have eq : misses bits want (e::L) = fun A =>
        ¬matchesOn (want e) (bits e) A ∧ misses bits want L A := by
      funext A; simp [misses]
    rw [← eq] at w
    have step : 2^k * mass 1 1 V (misses bits want (e::L)) =
        (2^k-1)*mass 1 1 V (misses bits want L) := by
      have a := congrArg (2^k * ·) w
      rw [Nat.mul_add,u] at a
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    have b := ih n (fun f hf => valid f (.tail _ hf))
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,step,
      Nat.mul_left_comm, b]
    ac_rfl

/-- All target sets can be hit by the same assignment. -/
theorem simultaneous (nd : V.Nodup) (T : List γ) (L : γ → List β) (k m : Nat)
    (dis : ∀ t ∈ T, ((L t).flatMap bits).Nodup)
    (valid : ∀ t ∈ T, ∀ e ∈ L t, bits e ⊆ V ∧ (bits e).length = k)
    (size : ∀ t ∈ T, (L t).length = m)
    (room : T.length*(2^k-1)^m < (2^k)^m) :
    ∃ S : List α, ∀ t ∈ T, ∃ e ∈ L t, matchesOn (want e) (bits e) S := by
  have total : (2^k)^m * (T.map (fun t => mass 1 1 V (misses bits want (L t)))).sum =
      T.length * ((2^k-1)^m * 2^V.length) := by
    clear room
    induction T with
    | nil => simp
    | cons t T ih =>
      have a := disjoint_count bits want nd (dis t (.head _)) (valid t (.head _))
      rw [size t (.head _)] at a
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,a,
        ih (fun x hx => dis x (.tail _ hx)) (fun x hx => valid x (.tail _ hx))
          (fun x hx => size x (.tail _ hx)),Nat.succ_mul T.length,Nat.add_comm]
  apply Classical.byContradiction
  intro no
  have bad (S : List α) (_ : True) : ∃ t ∈ T, misses bits want (L t) S := by
    apply Classical.byContradiction
    intro n
    apply no
    refine ⟨S,fun t ht => Classical.byContradiction fun h => ?_⟩
    exact n ⟨t,ht,fun e he a => h ⟨e,he,a⟩⟩
  have a := Nat.le_trans (mass_mono 1 1 V bad)
    (Concentration.any_le V T (fun t => misses bits want (L t)))
  rw [full] at a
  have r := Nat.mul_le_mul_left ((2^k)^m) a
  rw [total,← Nat.mul_assoc] at r
  exact Nat.not_lt_of_ge r (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos (by decide)))

open Collisions

def pairs (q : Quad) := [(q.a,q.b),(q.c,q.d),(q.a,q.c),(q.a,q.d),(q.c,q.b),(q.d,q.b)]
def same (q : Quad) (p : Nat × Nat) := p = (q.a,q.b) ∨ p = (q.c,q.d)

theorem agree {q r : Quad} {S : List (Nat × Nat)}
    (a : matchesOn (same q) (pairs q) S) (b : matchesOn (same r) (pairs r) S)
    {p : Nat × Nat} (u : p ∈ pairs q) (v : p ∈ pairs r) : same q p ↔ same r p :=
  (a p u).symm.trans (b p v)

/-- Binary choice of sum versus difference on each actual unordered
pair of endpoints. Each row prescribes two ones and four zeroes. -/
theorem cubes {U : List (Nat × Nat)} (nd : U.Nodup) (T : List γ)
    (L : γ → List Quad) (m : Nat) (dis : ∀ t ∈ T, ((L t).flatMap pairs).Nodup)
    (sub : ∀ t ∈ T, ∀ e ∈ L t, pairs e ⊆ U)
    (size : ∀ t ∈ T, (L t).length = m) (room : T.length * 63^m < 64^m) :
    ∃ S : List (Nat × Nat), ∀ t ∈ T, ∃ e ∈ L t, matchesOn (same e) (pairs e) S :=
  simultaneous pairs same nd T L 6 m dis (fun t ht e he => ⟨sub t ht e he,rfl⟩) size room

end
end Erdos1206.PairLabels
