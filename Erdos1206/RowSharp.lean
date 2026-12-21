import Erdos1206.RowExcess

/-!
# R93 (357) at `d₂(e) = 0`

`RowExcess.sharp` proves `3·Σ(mₓ-7/15)₊ ≤ 28/15 - Σmₓ` for a forbidden
four-set `E` all of whose companions meet it in at most two points.
Round 94 formalizes the refinement announced on paper in R93 §6: when every
other forbidden set meets `E` in at most **one** point, the coefficient 3
improves to `11/3`, i.e. with `g(m) = m + (11/3)(m-7/15)₊`,

  `Σ_{x ∈ E} g(mₓ) ≤ 28/15`.

Scaled by 45 and cleared of denominators this is `Σ cost ≤ 84·Z` with
`cost Z h = 45h + 11(15h - 7Z)₊`. The constant `11/3` is best possible:
on the prefix through 16, with the two rows `{1,9,10,12}` and `{2,9,15,16}`,
the first row has `d₂ = 0`, hits `53,49,53,53` out of `Z = 113`, and
`(11/3)Tₑ = Sₑ = 44/1695` exactly (verified in `scripts/r94_audit.py`).

Only the local (conditional) law changes: a companion inside `E` is now a
singleton, so one marginal vanishes and the other three are at most `1/2`,
giving `3·g(1/2) = 28/15` on the nose. All the conditioning machinery of
`RowExcess` (pinning an outside bit, positive-part subadditivity) is
rebuilt here for the new cost. No reals and no Mathlib.
-/
namespace Erdos1206.RowSharp
open Partition
noncomputable section
open Classical
variable {α : Type} {E V : List α} {F : List (List α)}

/-- Every forbidden set either contains `E` or meets it in at most one point. -/
def clean1 (E : List α) (F : List (List α)) :=
  E ∈ F ∧ ∀ f ∈ F, E ⊆ f ∨ ∃ x ∈ E, ∀ z ∈ f, z ∈ E → z = x

/-- `45·(m + (11/3)(m - 7/15)₊)` as an integer, with `m = h/Z`. -/
def cost (Z h : Nat) := 45*h + 11*(15*h-7*Z)

def price (V : List α) (F : List (List α)) (x : α) :=
  cost (Z 1 1 V F) (hit 1 1 V F [x])

private theorem half (nd : V.Nodup) {x : α} (hx : x ∈ V) :
    2*hit 1 1 V F [x] ≤ Z 1 1 V F := by
  simpa using upper 1 1 nd (e := [x]) (by simp) (by simpa using hx) F

/-- A point forbidden on its own has no mass at all. -/
private theorem single {x : α} {f : List α} (hf : f ∈ F) (s : f ⊆ [x]) :
    price V F x = 0 := by
  unfold price cost
  rw [hit_zero hf s]
  simp

/-- Each individual marginal costs at most `28/45`, i.e. `g(1/2) = 28/45`. -/
private theorem each (nd : V.Nodup) {x : α} (hx : x ∈ V) :
    price V F x ≤ 28*Z 1 1 V F := by
  have := half (F := F) nd hx
  unfold price cost
  omega

private theorem sum_bound {g : α → Nat} {b : Nat}
    (h : ∀ x ∈ E, g x ≤ b) : (E.map g).sum ≤ E.length*b := by
  induction E with
  | nil => simp
  | cons x E ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h _ (List.mem_cons_of_mem _ hy)) (h x (by simp))

private theorem all_pos (V : List α) {g : Event α} (h : g V) :
    0 < mass 1 1 V g := by
  induction V generalizing g with
  | nil => simp [mass,h]
  | cons x V ih =>
    have p := ih (g := fun A => g (x::A)) h
    rw [mass,Nat.one_mul,Nat.one_mul]
    omega

/-- Choose the unique common point, or any point of `E` if there is none. -/
private theorem one_point {f : List α} {y : α} (hy : y ∈ E)
    (h : ∀ x ∈ f, ∀ z ∈ f, x ∈ E → z ∈ E → x = z) :
    ∃ x ∈ E, ∀ z ∈ f, z ∈ E → z = x := by
  by_cases some : ∃ z ∈ f, z ∈ E
  · obtain ⟨z,hz,kz⟩ := some
    exact ⟨z,kz,fun w hw kw => h w hw z hz kw kz⟩
  · exact ⟨y,hy,fun z hz kz => False.elim (some ⟨z,hz,kz⟩)⟩

/-- The conditional (local) law on `E` itself. -/
theorem local_bound (nd : E.Nodup) (len : E.length = 4) (h : clean1 E F) :
    (E.map (price E F)).sum ≤ 84*Z 1 1 E F := by
  by_cases other : ∃ f ∈ F, f ⊆ E ∧ ¬ E ⊆ f
  · obtain ⟨f,hf,s,no⟩ := other
    obtain ⟨x,hx,cover⟩ := (h.2 f hf).resolve_left no
    have zero : price E F x = 0 := single hf (fun z hz => by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact cover z hz (s hz))
    have perm := List.perm_cons_erase hx
    have l : (E.erase x).length = 3 := by
      have := perm.length_eq
      simp only [List.length_cons] at this
      omega
    have b : ((E.erase x).map (price E F)).sum
        ≤ (E.erase x).length*(28*Z 1 1 E F) := by
      apply sum_bound
      exact fun z hz => each nd (List.erase_subset hz)
    rw [l] at b
    rw [(perm.map (price E F)).sum_nat]
    simp only [List.map_cons,List.sum_cons]
    omega
  · have eq : Z 1 1 E F = Z 1 1 E [E] := by
      apply FreeBits.mass_local
      intro A s
      simp [free]
      exact ⟨fun g => g E h.1,fun no f hf t => no (List.Subset.trans
        (Classical.byContradiction fun n => other ⟨f,hf,List.Subset.trans t s.subset,n⟩) t)⟩
    have pos : 0 < hit 1 1 E [] E := all_pos E (by simp [free])
    have top := upper 1 1 nd nd (List.Subset.refl E) []
    have upd := update 1 1 E [] E
    rw [empty,len] at upd
    rw [empty,len] at top
    have val : Z 1 1 E F = 15 := by omega
    have b : (E.map (price E F)).sum ≤ E.length*315 := by
      apply sum_bound
      intro x hx
      have := half (F := F) nd hx
      unfold price cost
      omega
    rw [len] at b
    omega

theorem pin_clean1 {x : α} (out : x ∉ E) (h : clean1 E F) :
    clean1 E (RowExcess.pin x F) := by
  have ne (z : α) (hz : z ∈ E) : z ≠ x := fun e => out (e ▸ hz)
  constructor
  · exact List.mem_map.mpr ⟨E,h.1,List.filter_eq_self.mpr fun z hz => decide_eq_true (ne z hz)⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    rcases h.2 f hf with s|⟨y,hy,t⟩
    · exact Or.inl fun z hz => List.mem_filter.mpr ⟨s hz,decide_eq_true (ne z hz)⟩
    · exact Or.inr ⟨y,hy,fun z hz => t z (List.mem_filter.mp hz).1⟩

/-- Positive-part subadditivity: splitting on one outside bit. -/
theorem mix {x : α} (out : x ∉ E) (V : List α) (F : List (List α)) :
    (E.map (price (x::V) F)).sum ≤ (E.map (price V F)).sum +
      (E.map (price V (RowExcess.pin x F))).sum := by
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
    have now : price (x::V) F y ≤ price V F y + price V (RowExcess.pin x F) y := by
      unfold price cost
      rw [z,w]
      omega
    simp only [List.map_cons,List.sum_cons]
    omega

theorem outside (nd : E.Nodup) (len : E.length = 4) (h : clean1 E F)
    (O : List α) (dis : ∀ x ∈ O, x ∉ E) :
    (E.map (price (O++E) F)).sum ≤ 84*Z 1 1 (O++E) F := by
  induction O generalizing F with
  | nil => exact local_bound nd len h
  | cons x O ih =>
    have out := dis x (by simp)
    have d : ∀ y ∈ O, y ∉ E := fun y hy => dis y (List.mem_cons_of_mem _ hy)
    refine Nat.le_trans (mix out (O++E) F) (Nat.le_trans
      (Nat.add_le_add (ih h d) (ih (pin_clean1 out h) d)) ?_)
    simp only [List.cons_append,Z,mass,Nat.one_mul,RowExcess.pin_free,Nat.mul_add]
    exact Nat.le_refl _

/-- **(357) at `d₂ = 0`.** `45` times the sum of the marginals plus `165`
times the sum of the positive parts `(m - 7/15)₊` is at most `84·Z`,
i.e. `Σ_{x∈E} (mₓ + (11/3)(mₓ-7/15)₊) ≤ 28/15`. -/
theorem sharp (nv : V.Nodup) (nd : E.Nodup) (len : E.length = 4)
    (s : E ⊆ V) (h : clean1 E F) : (E.map (price V F)).sum ≤ 84*Z 1 1 V F := by
  let O := V.filter (fun y => decide (y ∉ E))
  have dis (x : α) (hx : x ∈ O) : x ∉ E := of_decide_eq_true (List.mem_filter.mp hx).2
  have no : (O++E).Nodup := List.nodup_append.mpr
    ⟨nv.filter _, nd,fun x hx y hy e => dis x hx (e.symm ▸ hy)⟩
  have p : V.Perm (O++E) := by
    apply (List.perm_ext_iff_of_nodup nv no).mpr
    intro x
    by_cases hx : x ∈ E
    · simp [hx,s hx]
    · simp [O,hx]
  have z := Swap.Z_perm p F
  have eq : price V F = price (O++E) F := by
    funext x
    have w : hit 1 1 V F [x] = hit 1 1 (O++E) F [x] := by
      apply Swap.mass_perm 1 1 p
      intro A B e
      simp only [List.cons_subset,List.nil_subset,and_true]
      exact and_congr (e x) (Swap.free_sym F A B e)
    unfold price; rw [w,z]
  rw [eq,z]
  exact outside nd len h O dis

open Collisions RowExcess

/-- The thinness hypothesis `d₂(q) = 0` in the form `clean1` needs it. -/
theorem thin_clean {q : Quad} {F : List (List Nat)} (mem : support q ∈ F)
    (thin : ∀ f ∈ F, support q ⊆ f ∨
      ∀ x ∈ f, ∀ z ∈ f, x ∈ support q → z ∈ support q → x = z) :
    clean1 (support q) F :=
  ⟨mem, fun f hf => (thin f hf).imp id (one_point (y := q.a) (by simp [support]))⟩

/-- **The sharp row inequality for a cube row meeting every other
forbidden row in at most one point.** -/
theorem cubes {N : Nat} {q : Quad} {V : List Nat} {F : List (List Nat)}
    (nd : V.Nodup) (g : Good N q) (mem : support q ∈ F) (s : support q ⊆ V)
    (thin : ∀ f ∈ F, support q ⊆ f ∨
      ∀ x ∈ f, ∀ z ∈ f, x ∈ support q → z ∈ support q → x = z) :
    ((support q).map (price V F)).sum ≤ 84*Z 1 1 V F :=
  sharp nd g.nodup rfl s (thin_clean mem thin)

end
end Erdos1206.RowSharp
