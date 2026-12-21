import Erdos1206.Coupling

/-!
A bound uniform over all ledger tests, including their moduli and units.
After 2c genuine assignments add masks whose margins are twice the
required ones. If the combined multiplicities are even, use their half
to bound every price. The extra masks need not split into assignments.
-/
namespace Erdos1206.PrefixTree.FourColumns.Tracks.Assignment.Cap
open Half
noncomputable section

abbrev Masks := List (Nat × List Nat)

def votes (S J : List Nat) (ps : List (Nat → Nat)) : Masks :=
  ps.flatMap fun p => S.map fun t => (t, assigned J p t)

structure Layers (S J : List Nat) (H extra : Masks) (ps : List (Nat → Nat))
    (c : Nat) : Prop where
  nd : S.Nodup
  len : ps.length = 2*c
  valid : ∀ p ∈ ps, ∀ j ∈ J, p j ∈ S
  pair : Witness S J extra 2
  even : Double H (votes S J ps ++ extra)

variable {S J : List Nat} {H E : Masks} {ps : List (Nat → Nat)} {c : Nat}

theorem Layers.sum_eq (h : Layers S J H E ps c) (F : Nat → List Nat → Nat) :
    2 * sum H (fun z => F z.1 z.2) =
      sum ps (fun p => sum S (fun t => F t (assigned J p t))) +
      sum E (fun z => F z.1 z.2) := by
  rw [h.even.half F]
  have eq (L : List (Nat → Nat)) :
      sum (votes S J L) (fun z => F z.1 z.2) =
      sum L (fun p => sum S (fun t => F t (assigned J p t))) := by
    induction L with
    | nil => rfl
    | cons p L ih =>
      simp only [votes,sum,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,
        List.sum_append,List.map_cons,List.sum_cons] at *
      rw [ih]
  rw [show ∀ U V : Masks, sum (U ++ V) (fun z => F z.1 z.2) =
    sum U (fun z => F z.1 z.2) + sum V (fun z => F z.1 z.2) by simp [sum], eq]

theorem Layers.margins (h : Layers S J H E ps c) : Witness S J H (c+1) := by
  constructor
  · intro f
    have e := h.sum_eq (fun t _ => f t)
    rw [Half.const,h.len,h.pair.owners f,Nat.mul_assoc] at e
    change 2 * sum H (fun z => f z.1) = 2 * (c * sum S f) + 2 * sum S f at e
    rw [Nat.succ_mul]
    omega
  · intro f
    have e := h.sum_eq (fun _ L => sum L f)
    have eq : sum ps (fun p => sum S (fun t => sum (assigned J p t) f)) =
        sum ps (fun _ => sum J f) :=
      Half.congr_sum fun p hp => assigned_sum h.nd (h.valid p hp) f
    rw [eq,Half.const,h.len,h.pair.cols f,Nat.mul_assoc] at e
    rw [Nat.succ_mul]
    omega

theorem Layers.lower (h : Layers S J H E ps c) {F : Nat → List Nat → Nat} {b : Nat}
    (cover : ∀ p : Nat → Nat, (∀ j ∈ J, p j ∈ S) → b ≤ sum S (fun t => F t (assigned J p t))) :
    2*(c*b) + sum E (fun z => F z.1 z.2) ≤ 2*sum H (fun z => F z.1 z.2) := by
  rw [h.sum_eq F,← Nat.mul_assoc,← h.len,← Half.const]
  exact Nat.add_le_add_right (Half.mono fun p hp => cover p (h.valid p hp)) _

theorem Layers.quota (h : Layers S J H E ps c) (q : QuotaGroup) :
    (c+1) * q.due S J ≤ sum H (fun z => q.localDue z.1 z.2) := by
  by_cases pos : 0 < q.due S J
  · have b := h.lower (F := q.localDue) (fun _ hp => q.cover h.nd hp)
    -- The doubled net weight forces all but at most one unit of twice
    -- the demand. Evenness recovers that unit.
    have e : sum E (fun z => sum z.2 q.weight) ≤
        sum E (fun z => q.free z.1 + q.unit * q.localDue z.1 z.2) :=
      Half.mono fun _ _ => q.units_le.mp (Nat.le_refl _)
    rw [Half.add,Half.mul,h.pair.cols q.weight,h.pair.owners q.free] at e
    have near : 2*q.due S J ≤ sum E (fun z => q.localDue z.1 z.2) + 1 := by
      apply Nat.le_of_not_gt
      intro lt
      have u := Nat.mul_le_mul_left q.unit
        (show sum E (fun z => q.localDue z.1 z.2) ≤ 2*(q.due S J - 1) by omega)
      rw [Nat.mul_left_comm] at u
      have l : q.due S J ≤ q.due S J - 1 := q.units_le.mpr (by omega)
      omega
    rw [Nat.succ_mul]
    omega
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt pos),Nat.mul_zero]
  exact Nat.zero_le _

theorem Layers.residue (h : Layers S J H E ps c) (r : Residue) :
    (c+1) * r.demand S J ≤ sum H (fun z => r.charge z.1 z.2) := by
  rcases Nat.eq_zero_or_pos r.modulus with hz|pos
  · unfold Residue.demand Residue.charge
    simp only [hz,Nat.mod_zero]
    rw [Half.mul,Half.add,h.margins.owners r.shift,h.margins.cols r.weight,
      ← Nat.mul_add,Nat.mul_left_comm]
    exact Nat.le_refl _
  apply residue_cap r pos h.margins
  have b := h.lower (F := r.charge) (fun _ hp => r.cover h.nd hp)
  rw [Nat.add_sub_cancel]
  omega

/-- In particular, eight assignments and an even completion of total
cost 140 preclude a certificate of 15, with no hypothesis on tests. -/
theorem ten_cap (h : Layers S J H E ps 4) (l : Ledger) {k d : Nat}
    {a : Nat → Nat} {g : Nat → List Nat → Nat} (pk : 0 < k)
    (check : ∀ z ∈ H, l.charge z.1 z.2 ≤ a z.1 + sum z.2 l.allow + k * g z.1 z.2)
    (cost : sum (votes S J ps ++ E) (fun z => g z.1 z.2) = 140)
    (bound : sum S a + sum J l.allow + k * (d-1) < l.demand S J) :
    d ≤ 14 := by
  have e := h.even.half g
  rw [cost] at e
  exact blocks_cap l h.margins pk (fun r _ => h.residue r) (fun q _ => h.quota q)
    check (by omega) bound

end
end Erdos1206.PrefixTree.FourColumns.Tracks.Assignment.Cap
