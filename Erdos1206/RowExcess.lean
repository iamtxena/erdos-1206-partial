import Erdos1206.CubeProgression
import Erdos1206.Deficiency
import Erdos1206.UniformBits

/-!
Sharp marginal inequality on a forbidden four-set E when every
other constraint intersects E in at most two points. Conditioning
away one outside bit preserves the intersection hypothesis.
-/
namespace Erdos1206.RowExcess
open Partition
noncomputable section
open Classical
variable {α : Type} {E V : List α} {F : List (List α)}

def clean (E : List α) (F : List (List α)) :=
  E ∈ F ∧ ∀ f ∈ F, E ⊆ f ∨
    ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ ∀ z ∈ f, z ∈ E → z ∈ [x,y]

def cost (Z h : Nat) := 15*h + 3*(15*h-7*Z)

def price (V : List α) (F : List (List α)) (x : α) :=
  cost (Z 1 1 V F) (hit 1 1 V F [x])

private theorem half (nd : V.Nodup) {x : α} (hx : x ∈ V) :
    2*hit 1 1 V F [x] ≤ Z 1 1 V F := by
  simpa using upper 1 1 nd (e := [x]) (by simp) (by simpa using hx) F

theorem pair (nd : V.Nodup) {x y : α} (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    {f : List α} (hf : f ∈ F) (s : f ⊆ [x,y]) :
    price V F x + price V F y ≤ 10*Z 1 1 V F := by
  have p := hit_step nd hx F [y] (by simp [ne])
  have q := hit_step nd hy F [x] (by simp [Ne.symm ne])
  have rev : f ⊆ [y,x] := by intro z hz; have := s hz; simp at *; grind
  rw [hit_zero hf s] at p
  rw [hit_zero hf rev] at q
  have hx' := half (F := F) nd hx
  have hy' := half (F := F) nd hy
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

theorem local_bound (nd : E.Nodup) (len : E.length = 4) (h : clean E F) :
    (E.map (price E F)).sum ≤ 28*Z 1 1 E F := by
  by_cases other : ∃ f ∈ F, f ⊆ E ∧ ¬ E ⊆ f
  · obtain ⟨f,hf,s,no⟩ := other
    obtain ⟨x,hx,y,hy,ne,cover⟩ := (h.2 f hf).resolve_left no
    have p := pair nd hx hy ne hf (fun z hz => cover z hz (s hz))
    have perm := (List.perm_cons_erase hx).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hy)).cons x)
    let L := (E.erase x).erase y
    have l : L.length = 2 := by
      have := perm.length_eq
      simp only [List.length_cons] at this
      unfold L; omega
    have b : (L.map (price E F)).sum ≤ L.length*(9*Z 1 1 E F) := by
      apply sum_bound
      intro z hz
      have hz' : z ∈ E := List.erase_subset (List.erase_subset hz)
      have := half (F := F) nd hz'
      unfold price cost; omega
    rw [l] at b
    rw [(perm.map (price E F)).sum_nat]
    simp only [List.map_cons,List.sum_cons]
    unfold L at b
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
    have b : (E.map (price E F)).sum ≤ E.length*105 := by
      apply sum_bound
      intro x hx
      have := half (F := F) nd hx
      unfold price cost; omega
    rw [len] at b
    omega

def pin (x : α) (F : List (List α)) :=
  F.map (fun f => f.filter (fun y => decide (y ≠ x)))

theorem pin_free (x : α) (F : List (List α)) (A : List α) :
    free F (x::A) ↔ free (pin x F) A := by
  constructor
  · intro h g hg s
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    apply h f hf
    intro z hz
    by_cases e : z = x
    · simp [e]
    · exact List.mem_cons_of_mem _ (s (List.mem_filter.mpr ⟨hz,decide_eq_true e⟩))
  · intro h f hf s
    apply h _ (List.mem_map_of_mem (l := F)
      (f := fun g => g.filter (fun y => decide (y ≠ x))) hf)
    intro z hz
    obtain ⟨m,ne⟩ := List.mem_filter.mp hz
    exact (List.mem_cons.mp (s m)).resolve_left (of_decide_eq_true ne)

theorem pin_clean {x : α} (out : x ∉ E) (h : clean E F) : clean E (pin x F) := by
  have ne (z : α) (hz : z ∈ E) : z ≠ x := fun e => out (e ▸ hz)
  constructor
  · exact List.mem_map.mpr ⟨E,h.1,List.filter_eq_self.mpr fun z hz => decide_eq_true (ne z hz)⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    rcases h.2 f hf with s|⟨a,ha,b,hb,k,t⟩
    · exact Or.inl fun z hz => List.mem_filter.mpr ⟨s hz,decide_eq_true (ne z hz)⟩
    · exact Or.inr ⟨a,ha,b,hb,k,fun z hz => t z (List.mem_filter.mp hz).1⟩

theorem mix {x : α} (out : x ∉ E) (V : List α) (F : List (List α)) :
    (E.map (price (x::V) F)).sum ≤ (E.map (price V F)).sum +
      (E.map (price V (pin x F))).sum := by
  induction E with
  | nil => simp
  | cons y E ih =>
    obtain ⟨n,o⟩ : x ≠ y ∧ x ∉ E := by simpa using out
    have old := ih o
    have z : Z 1 1 (x::V) F = Z 1 1 V F + Z 1 1 V (pin x F) := by
      simp only [Z,mass,Nat.one_mul,pin_free]
    have w : hit 1 1 (x::V) F [y] = hit 1 1 V F [y] + hit 1 1 V (pin x F) [y] := by
      simp [hit,mass,pin_free,Ne.symm n]
    have now : price (x::V) F y ≤ price V F y + price V (pin x F) y := by
      unfold price cost
      rw [z,w]
      omega
    simp only [List.map_cons,List.sum_cons]
    omega

theorem outside (nd : E.Nodup) (len : E.length = 4) (h : clean E F)
    (O : List α) (dis : ∀ x ∈ O, x ∉ E) :
    (E.map (price (O++E) F)).sum ≤ 28*Z 1 1 (O++E) F := by
  induction O generalizing F with
  | nil => exact local_bound nd len h
  | cons x O ih =>
    have out := dis x (by simp)
    have d : ∀ y ∈ O, y ∉ E := fun y hy => dis y (List.mem_cons_of_mem _ hy)
    refine Nat.le_trans (mix out (O++E) F) (Nat.le_trans
      (Nat.add_le_add (ih h d) (ih (pin_clean out h) d)) ?_)
    simp only [List.cons_append,Z,mass,Nat.one_mul,pin_free,Nat.mul_add]
    exact Nat.le_refl _

/-- 15 times the sum of hits plus three times the sum of positive
parts (15 hits - 7 Z) is at most 28 Z. -/
theorem sharp (nv : V.Nodup) (nd : E.Nodup) (len : E.length = 4)
    (s : E ⊆ V) (h : clean E F) : (E.map (price V F)).sum ≤ 28*Z 1 1 V F := by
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

open Collisions

def completes (x y z u : Nat) :=
  u^3 + x^3 = y^3 + z^3 ∨ u^3 + y^3 = x^3 + z^3 ∨ u^3 + z^3 = x^3 + y^3

theorem unique {x y z u v : Nat} (h : completes x y z u) (k : completes x y z v) :
    u = v := by
  have double (a : Nat) (e : u^3 + v^3 = a^3 + a^3) : u = v := by
    have := CubeProgression.natural e
    omega
  have same (e : u^3 = v^3) : u = v := double u (by omega)
  rcases h with h|h|h <;> rcases k with k|k|k <;>
    first | exact same (by omega) | exact double x (by omega) |
      exact double y (by omega) | exact double z (by omega)

def support (q : Quad) := [q.a,q.b,q.c,q.d]

theorem completion {a b c d x y z : Nat} (e : a^3 + b^3 = c^3 + d^3)
    (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) (hz : z ∈ [a,b,c,d])
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ u ∈ [a,b,c,d], [a,b,c,d] ⊆ [x,y,z,u] ∧ completes x y z u := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy hz
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl|rfl <;> try contradiction
  all_goals
    first
    | exact ⟨a,by simp,by simp [List.cons_subset],by unfold completes; omega⟩
    | exact ⟨b,by simp,by simp [List.cons_subset],by unfold completes; omega⟩
    | exact ⟨c,by simp,by simp [List.cons_subset],by unfold completes; omega⟩
    | exact ⟨d,by simp,by simp [List.cons_subset],by unfold completes; omega⟩

theorem intersection {N : Nat} {q r : Quad} (g : Good N q) (h : Good N r) :
    support q ⊆ support r ∨ ∃ x ∈ support q, ∃ y ∈ support q,
      x ≠ y ∧ ∀ z ∈ support r, z ∈ support q → z ∈ [x,y] := by
  have ab : q.a ≠ q.b := by unfold Good at g; omega
  by_cases first : ∃ x ∈ support q, x ∈ support r
  · obtain ⟨x,hx,kx⟩ := first
    by_cases second : ∃ y ∈ support q, y ∈ support r ∧ x ≠ y
    · obtain ⟨y,hy,ky,xy⟩ := second
      by_cases sub : support q ⊆ support r
      · exact Or.inl sub
      refine Or.inr ⟨x,hx,y,hy,xy,?_⟩
      intro z kz hz
      by_cases xz : x = z
      · simp [xz]
      by_cases yz : y = z
      · simp [yz]
      obtain ⟨u,_,s,w⟩ := completion g.2.2.2.2.2 hx hy hz xy xz yz
      obtain ⟨v,hv,_,t⟩ := completion h.2.2.2.2.2 kx ky kz xy xz yz
      have uv := unique w t
      subst v
      exact False.elim (sub (List.Subset.trans s (by
        simp only [List.cons_subset,List.nil_subset]
        exact ⟨kx,ky,kz,hv,trivial⟩)))
    · obtain ⟨y,hy,xy⟩ : ∃ y ∈ support q, x ≠ y := by
        by_cases e : x = q.a
        · exact ⟨q.b,by simp [support],by rw [e]; exact ab⟩
        · exact ⟨q.a,by simp [support],e⟩
      refine Or.inr ⟨x,hx,y,hy,xy,?_⟩
      intro z kz hz
      have eq : x = z := Classical.byContradiction fun ne => second ⟨z,hz,kz,ne⟩
      simp [eq]
  · exact Or.inr ⟨q.a,by simp [support],q.b,by simp [support],ab,
      fun z kz hz => False.elim (first ⟨z,hz,kz⟩)⟩

/-- Sharp positive-part inequality for every induced cube row, even
when only some of the arithmetic collisions are forbidden. -/
theorem cubes {N : Nat} {q : Quad} {V : List Nat} {F : List (List Nat)}
    (nd : V.Nodup) (valid : ∀ f ∈ F, ∃ r, Good N r ∧ f = support r)
    (g : Good N q) (mem : support q ∈ F) (s : support q ⊆ V) :
    ((support q).map (price V F)).sum ≤ 28*Z 1 1 V F := by
  refine sharp nd g.nodup rfl s ⟨mem,?_⟩
  intro f hf
  obtain ⟨r,h,rfl⟩ := valid f hf
  exact intersection g h

end
end Erdos1206.RowExcess
