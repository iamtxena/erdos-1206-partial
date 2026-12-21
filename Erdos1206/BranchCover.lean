import Erdos1206.Mixture

/-!
Adaptive fractional packing after an arbitrary internal cover. A binary
tree queries individual deletions. Its leaves price single rows and
triples of rows without a common eligible point. They check two loads:
on future deletions, and on original points of mixed rows, respectively.
The missed mixed rows inherit the latter weights, even at excluded points.
-/
namespace Erdos1206.MinimalCover.Branch
open Mixture
abbrev Rows := List (List Nat)
abbrev Prices := List (List Nat × Nat)
abbrev Cuts := List (Rows × Nat)

def rhs (R : Rows) := if R.length = 1 then 1 else 2

def shape (F : List Nat) (R : Rows) : Bool :=
  match R with
  | [_] => true
  | [e,f,g] => decide (∀ v ∈ e, v ∈ f → v ∈ g → v ∈ F)
  | _ => false

/-- At a leaf, P is already paid, F is forbidden and E is still to be paid.
A missed row pays one unit instead of using a point of E. -/
theorem cut {R : Rows} {P F D E : List Nat}
    (sh : shape F R = true) (avoid : ∀ e ∈ R, ∀ x ∈ e, x ∉ P)
    (part : ∀ x, x ∈ D ↔ x ∈ P ∨ x ∈ E) (ex : ∀ x ∈ E, x ∉ F) :
    rhs R ≤ cnt E R.flatten + (missed R D).length := by
  have limits : rhs R ≤ 2 ∧ rhs R ≤ R.length := by
    unfold shape at sh
    split at sh <;> first | contradiction | (simp [rhs])
  have mem (e) (he : e ∈ R) (x) (hx : x ∈ e) (hd : x ∈ D) :
      x ∈ E.filter (fun v => decide (v ∈ R.flatten)) :=
    List.mem_filter.mpr ⟨((part x).mp hd).resolve_left (avoid e he x hx),
      decide_eq_true (List.mem_flatten.mpr ⟨e,he,hx⟩)⟩
  by_cases z : cnt E R.flatten = 0
  · have eq : missed R D = R := by
      apply List.filter_eq_self.mpr
      exact fun e he => decide_eq_true fun x hx hd =>
        Nat.ne_of_gt (List.length_pos_of_mem (mem e he x hx hd)) z
    rw [eq]
    omega
  by_cases m : (missed R D).length = 0
  · let G := fun e : List Nat => e.filter (fun x => decide (x ∉ F))
    have cover : Covers E (R.map G) := by
      intro f hf
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
      apply Classical.byContradiction
      intro no
      have k : e ∈ missed R D := by
        refine mem_missed.mpr ⟨he,fun x hx hd => ?_⟩
        have xe := (List.mem_filter.mp (mem e he x hx hd)).1
        exact no ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true (ex x xe)⟩,xe⟩
      exact Nat.ne_of_gt (List.length_pos_of_mem k) m
    unfold shape at sh
    split at sh
    · rw [show rhs [_] = 1 from rfl]; omega
    · next e f g =>
      have empty := of_decide_eq_true sh
      have h := triangle_bound (e := G e) (f := G f) (g := G g) (U := [e,f,g].flatten)
        (by simp) (by simp) (by simp) (by
          simp only [G,List.mem_filter,decide_eq_true_eq]
          exact fun x ⟨⟨he,no⟩,⟨hf,_⟩,hg,_⟩ => no (empty x he hf hg))
        (by simp [G]; grind) cover
      omega
    · contradiction
  · omega

def internalPrices (L : Cuts) : Prices := L.map fun u => (u.1.flatten,u.2)

def prices (L : Cuts) (p : List Nat → Bool) : Prices :=
  L.flatMap fun u => (u.1.filter p).map (fun e => (e,u.2))

def value (L : Cuts) := (L.map fun u => u.2 * rhs u.1).sum

theorem prices_sum (L : Cuts) (p : List Nat → Bool) :
    ((prices L p).map (·.2)).sum = (L.map fun u => u.2 * (u.1.filter p).length).sum := by
  have const (w : Nat) (R : Rows) : (R.map fun _ => w).sum = w * R.length := by
    induction R with
    | nil => simp
    | cons e R ih => simp [ih,Nat.mul_add,Nat.add_comm]
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [prices,List.flatMap_cons,List.map_append,List.sum_append]
    simp only [prices,List.map_map,Function.comp_def,const,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

theorem prices_load (L : Cuts) {p q : List Nat → Bool}
    (le : ∀ u ∈ L, ∀ e ∈ u.1, p e = true → q e = true) (v : Nat) :
    load (prices L p) v ≤ load (prices L q) v := by
  have step (R : Rows) (w : Nat) (h : ∀ e ∈ R, p e = true → q e = true) :
      load ((R.filter p).map fun e => (e,w)) v ≤ load ((R.filter q).map fun e => (e,w)) v := by
    induction R with
    | nil => exact Nat.le_refl _
    | cons e R ih =>
      have a := ih (fun f hf => h f (.tail _ hf))
      have b := h e (.head _)
      by_cases hp : p e = true
      · simp only [load,List.filter_cons,hp,b hp,ite_true,List.map_cons,List.sum_cons] at a ⊢
        exact Nat.add_le_add_left a _
      · by_cases hq : q e = true
        · simp only [load,List.filter_cons,hp,hq,ite_true,List.map_cons,List.sum_cons] at a ⊢
          exact Nat.le_trans a (Nat.le_add_left _ _)
        · simpa [hp,hq] using a
  induction L with
  | nil => exact Nat.le_refl _
  | cons u L ih =>
    have a := ih (fun f hf => le f (.tail _ hf))
    have b := step u.1 u.2 (le u (.head _))
    simp only [prices,load,List.flatMap_cons,List.map_append,List.sum_append] at a b ⊢
    exact Nat.add_le_add b a

def cap (L : Prices) (F : List Nat) (Q : Nat) :=
  decide (∀ u ∈ L, ∀ x ∈ u.1, x ∈ F ∨ load L x ≤ Q)

theorem load_le {L : Prices} {F : List Nat} {Q x : Nat} (h : cap L F Q = true)
    (hx : x ∉ F) : load L x ≤ Q := by
  by_cases m : ∃ u ∈ L, x ∈ u.1
  · obtain ⟨u,hu,ux⟩ := m
    exact (of_decide_eq_true h u hu x ux).resolve_left hx
  · have z : load L x = 0 := by
      clear h
      unfold load
      induction L with
      | nil => rfl
      | cons u L ih =>
        have a : x ∉ u.1 := fun k => m ⟨u,.head _,k⟩
        rw [List.map_cons,List.sum_cons,ite_eq_right a,Nat.zero_add]
        exact ih (fun ⟨t,ht,b⟩ => m ⟨t,.tail _ ht,b⟩)
    omega

inductive Tree where
  | leaf (Q : Nat) (L : Cuts)
  | query (x : Nat) (yes no : Tree)

def check (i t : List Nat → Bool) : Tree → List Nat → List Nat → Nat → Bool
  | .leaf Q L, P, F, k =>
    decide (∀ u ∈ L, shape F u.1 = true ∧
        ∀ e ∈ u.1, (i e || t e) = true ∧ ∀ x ∈ e, x ∉ P) &&
      cap (internalPrices L) F Q && cap (prices L (fun e => !(i e))) [] Q &&
      Nat.blt (Q*k) (value L + Q)
  | .query x l r, P, F, k =>
    check i t l (x::P) F (k-1) && check i t r P (x::F) k

/-- Every cover admits its own fractional packing on the missed rows. -/
def Wins (T : Rows) (D : List Nat) (k : Nat) :=
  ∃ (L : Prices) (Q : Nat), (∀ u ∈ L, u.1 ∈ missed T D) ∧ (∀ x, load L x ≤ Q) ∧
    Q*k < (L.map (·.2)).sum + Q

theorem sound {i t : List Nat → Bool} {I T : Rows}
    (hi : ∀ e, i e = true → e ∈ I) (ht : ∀ e, t e = true → e ∈ T)
    {D : List Nat} (cov : Covers D I) (tree : Tree) {P F E : List Nat} {k : Nat}
    (part : ∀ x, x ∈ D ↔ x ∈ P ∨ x ∈ E) (ex : ∀ x ∈ E, x ∉ F)
    (h : check i t tree P F k = true) : Wins T D (k-E.length) := by
  induction tree generalizing P F E k with
  | query x l r yl nr =>
    rw [check,Bool.and_eq_true] at h
    by_cases m : x ∈ E
    · have a := yl (E := E.erase x) (P := x::P) (F := F) (k := k-1) (by
        intro y
        rw [part,List.mem_cons]
        by_cases b : y = x
        · subst y; simp [m]
        · rw [List.mem_erase_of_ne b]; simp [b])
        (fun _ a => ex _ (List.mem_of_mem_erase a)) h.1
      rwa [List.length_erase_of_mem m,show k-1-(E.length-1) = k-E.length by
        have := List.length_pos_of_mem m; omega] at a
    · exact nr (F := x::F) part (fun y hy b => (List.mem_cons.mp b).elim
        (fun eq => m (eq ▸ hy)) (ex y hy)) h.2
  | leaf Q L =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨good,c⟩,w⟩,s⟩ := h
    have big : Q*k < value L + Q := Nat.le_of_ble_eq_true s
    let p := fun e : List Nat => decide (∀ x ∈ e, x ∉ D)
    have mix (u) (hu : u ∈ L) e (he : e ∈ u.1) (hp : p e = true) :
        (!i e) = true ∧ e ∈ missed T D := by
      have no : i e ≠ true := by
        intro a
        obtain ⟨x,hx,dx⟩ := cov e (hi e a)
        exact of_decide_eq_true hp x hx dx
      exact ⟨by simp [no],mem_missed.mpr
        ⟨ht e ((Bool.or_eq_true _ _).mp (((good u hu).2 e he).1) |>.resolve_left no),
          of_decide_eq_true hp⟩⟩
    refine ⟨prices L p,Q,?_,fun v => Nat.le_trans
      (prices_load L (fun u hu e he a => (mix u hu e he a).1) v) (load_le w (by simp)),?_⟩
    · intro a ha
      obtain ⟨u,hu,b⟩ := List.mem_flatMap.mp ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp b
      exact (mix u hu e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2).2
    · have le : value L ≤ wcnt (internalPrices L) E + ((prices L p).map (·.2)).sum := by
        rw [prices_sum]
        simp only [value,wcnt,internalPrices,List.map_map,Function.comp_def,← sum_add]
        apply sum_le_sum
        intro u hu
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (cut (good u hu).1 (fun e he => ((good u hu).2 e he).2) part ex)
      have bound : wcnt (internalPrices L) E ≤ Q*E.length := by
        rw [swap]
        clear le part
        induction E with
        | nil => simp
        | cons a E ih =>
          rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm _ Q]
          exact Nat.add_le_add (load_le c (ex a (.head _))) (ih (fun _ b => ex _ (.tail _ b)))
      rw [Nat.mul_sub]
      by_cases q : Q = 0
      · subst Q
        simp only [Nat.zero_mul] at big bound ⊢
        omega
      · omega

theorem certify {i t : List Nat → Bool} {I T : Rows} {tree : Tree} {k : Nat}
    (hi : ∀ e, i e = true → e ∈ I) (ht : ∀ e, t e = true → e ∈ T)
    (h : check i t tree [] [] k = true) {D : List Nat} (cov : Covers D I) :
    Wins T D (k-D.length) :=
  sound hi ht cov tree (E := D) (by simp) (by simp) h

end Erdos1206.MinimalCover.Branch
