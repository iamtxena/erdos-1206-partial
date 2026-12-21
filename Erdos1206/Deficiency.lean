import Erdos1206.Marginal

/-!
Round 92. Overage is paid for by deficient partners.

Fix a sample `V`, the uniform law on its `F`-free subsets, and write
`m_x = hit[x]/Z` for a marginal and `δ_x = 1/2 - m_x ≥ 0` for its
*deficiency* (`Partition.upper` is `m_x ≤ 1/2`). The R83 threshold
`θ = 7/15` separates the high points `D(S)`.

`row_order` is the deletion chain of `Marginal.hit_step` run along the
four points of one **forbidden** row, in integer form:

  `hit[a] + 2 hit[b] + 4 hit[c] + 8 hit[d] ≤ 7 Z`.

Averaging its four cyclic rotations gives `row_sum`,
`15 Σ_{x ∈ e} hit[x] ≤ 28 Z`, which is R85 (319) at `M(e) = 0`; the
`D(S)`-independence of (319) is the special case already formalised as
`Marginal.row_ceiling`. The new content is the quantitative form

  `30 hit[a] ≤ 11 Z + 15 (d_b + d_c + d_d)`,  `d_y = Z - 2 hit[y] ≥ 0`,

i.e. `m_a - 7/15 ≤ δ_b + δ_c + δ_d - 1/10`: a point of a forbidden row is
high **only** if its three partners have total deficiency more than `1/10`,
and then its overage is at most that excess. Since `Σ_{x ∈ S} δ_x`
is exactly `|S|/2 - E|A|`, summing this along any matching of the induced
hypergraph bounds the whole R83 overage `ℓ(7/15)` by three times the
global deficiency density plus the unmatched fraction.

Everything is exact integer arithmetic; no reals, no Mathlib.
-/
namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type} {V : List α} {F : List (List α)} {a b c d : α}

/-- A list containing a forbidden row is never hit. -/
theorem hit_zero {e f : List α} (hf : f ∈ F) (sub : f ⊆ e) :
    hit 1 1 V F e = 0 := by
  have z : mass 1 1 V (fun _ => False) = 0 := by
    induction V <;> simp_all [mass]
  refine Nat.le_antisymm (Nat.le_trans (mass_mono 1 1 V (h := fun _ => False)
    (g := fun A => e ⊆ A ∧ free F A) ?_) (Nat.le_of_eq z)) (Nat.zero_le _)
  exact fun A t => t.2 f hf (List.Subset.trans sub t.1)

/-- **The deletion chain along a forbidden row.** Conditioning successively
on `a`, `b`, `c`, `d` being present costs a factor two per step, and the
four of them together are impossible. -/
theorem row_order (nd : V.Nodup) (four : [a,b,c,d].Nodup) (sub : [a,b,c,d] ⊆ V)
    {f : List α} (hf : f ∈ F) (fsub : f ⊆ [a,b,c,d]) :
    hit 1 1 V F [a] + 2 * hit 1 1 V F [b] + 4 * hit 1 1 V F [c]
        + 8 * hit 1 1 V F [d] ≤ 7 * Z 1 1 V F := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, and_true, not_or] at four
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := four
  have had : ¬ a = d := had.1
  have hbd : ¬ b = d := hbd.1
  have hcd : ¬ c = d := hcd.1
  have hbV : b ∈ V := sub (by simp)
  have hcV : c ∈ V := sub (by simp)
  have hdV : d ∈ V := sub (by simp)
  have s₁ := hit_step nd hbV F [a] (by simpa using fun e => hab e.symm)
  have s₂ := hit_step nd hcV F [b,a] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun e => e.elim (fun h => hbc h.symm) (fun h => hac h.symm))
  have s₃ := hit_step nd hdV F [c,b,a] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun e => e.elim (fun h => hcd h.symm)
      (fun h => h.elim (fun h => hbd h.symm) (fun h => had h.symm)))
  have zero : hit 1 1 V F (d :: [c,b,a]) = 0 :=
    hit_zero hf (List.Subset.trans fsub (by intro x hx; simp at hx ⊢; grind))
  rw [zero] at s₃
  omega

/-- **R85 (319) at `M(e) = 0`, symmetric form.** Averaging the four cyclic
rotations of `row_order`. -/
theorem row_sum (nd : V.Nodup) (four : [a,b,c,d].Nodup) (sub : [a,b,c,d] ⊆ V)
    (mem : [a,b,c,d] ∈ F) :
    15 * (hit 1 1 V F [a] + hit 1 1 V F [b] + hit 1 1 V F [c] + hit 1 1 V F [d])
      ≤ 28 * Z 1 1 V F := by
  have nd' : ∀ x y z w : α, [x,y,z,w].Nodup → [y,z,w,x].Nodup := by
    intro x y z w h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or] at h ⊢
    grind
  have sub' : ∀ x y z w : α, [x,y,z,w] ⊆ V → [y,z,w,x] ⊆ V := by
    intro x y z w h t ht
    exact h (by simp at ht ⊢; grind)
  have rot : ∀ x y z w : α, [x,y,z,w] ⊆ [y,z,w,x] := by
    intro x y z w t ht; simp at ht ⊢; grind
  have r₁ := row_order nd four sub mem (List.Subset.refl _)
  have r₂ := row_order nd (nd' _ _ _ _ four) (sub' _ _ _ _ sub) mem (rot a b c d)
  have r₃ := row_order nd (nd' _ _ _ _ (nd' _ _ _ _ four))
    (sub' _ _ _ _ (sub' _ _ _ _ sub)) mem
    (List.Subset.trans (rot a b c d) (rot b c d a))
  have r₄ := row_order nd (nd' _ _ _ _ (nd' _ _ _ _ (nd' _ _ _ _ four)))
    (sub' _ _ _ _ (sub' _ _ _ _ (sub' _ _ _ _ sub))) mem
    (List.Subset.trans (List.Subset.trans (rot a b c d) (rot b c d a)) (rot c d a b))
  omega

/-- **Overage needs deficient partners.** With `d_y = Z - 2 hit[y] ≥ 0` the
deficiency of a partner, every point `a` of a forbidden row obeys
`30 hit[a] ≤ 11 Z + 15 (d_b + d_c + d_d)`. In particular `a` is high
(`15 hit[a] > 7 Z`, i.e. `m_a > 7/15`) only if
`d_b + d_c + d_d > Z/5`, that is `δ_b + δ_c + δ_d > 1/10`. -/
theorem overage_deficiency (nd : V.Nodup) (four : [a,b,c,d].Nodup)
    (sub : [a,b,c,d] ⊆ V) (mem : [a,b,c,d] ∈ F) :
    30 * hit 1 1 V F [a] ≤ 11 * Z 1 1 V F
      + 15 * ((Z 1 1 V F - 2 * hit 1 1 V F [b])
        + (Z 1 1 V F - 2 * hit 1 1 V F [c])
        + (Z 1 1 V F - 2 * hit 1 1 V F [d])) := by
  have half : ∀ x : α, x ∈ V → 2 * hit 1 1 V F [x] ≤ Z 1 1 V F := by
    intro x hx
    have := upper 1 1 nd (e := [x]) (by simp) (by simpa using hx) F
    simpa using this
  have hb := half b (sub (by simp))
  have hc := half c (sub (by simp))
  have hd := half d (sub (by simp))
  have s := row_sum nd four sub mem
  omega

/-- The contrapositive, in the form used for `ℓ(7/15)`: a high point of a
forbidden row forces its partners to carry total deficiency above `Z/5`. -/
theorem high_partners (nd : V.Nodup) (four : [a,b,c,d].Nodup)
    (sub : [a,b,c,d] ⊆ V) (mem : [a,b,c,d] ∈ F)
    (hi : 7 * Z 1 1 V F < 15 * hit 1 1 V F [a]) :
    Z 1 1 V F < 5 * ((Z 1 1 V F - 2 * hit 1 1 V F [b])
      + (Z 1 1 V F - 2 * hit 1 1 V F [c])
      + (Z 1 1 V F - 2 * hit 1 1 V F [d])) := by
  have h := overage_deficiency nd four sub mem
  omega

end
end Erdos1206.Partition
