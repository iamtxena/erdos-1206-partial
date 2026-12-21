import Erdos1206.BoundedDegree

/-!
Round 84 (Claude). The finite extraction step of R83 (315).

After intersecting the bounded-residual-degree sets of m samples one has
a duplicate-free list S of vertices, a list `bad` of rows (cube rows of
large height that extend every sample) to be destroyed by deleting one
vertex each, and a list `res` of small rows (residual obstructions of
sizes two to four, and rows of bounded height) of bounded degree on S.
`extract` deletes the first vertex of every bad row and then runs the
greedy selection of `BoundedDegree.rows`. The result T satisfies

  |S| ≤ (3L+1)|T| + |bad|,

contains no bad row and contains no small row having two distinct
vertices. `sidon` repackages this: every row of an arbitrary family E
lying in S that is bad or contains such a small row is not inside T.
`deg_flatten` adds degree bounds, giving the degree mL + D_K of (315).
Nothing here concerns cubes or probabilities.
-/
namespace Erdos1206.Extract
open MinimalCover.Mixture

variable {α : Type}

/-- Deleting a list H of vertices from a duplicate-free S loses at most |H|. -/
theorem delete_count [DecidableEq α] (S H : List α) (nd : S.Nodup) :
    S.length ≤ (S.filter fun x => !decide (x ∈ H)).length + H.length := by
  have split := filter_split' (fun x => decide (x ∈ H)) S
  have nd' : (S.filter fun x => decide (x ∈ H)).Nodup := nd.filter _
  have sub : (S.filter fun x => decide (x ∈ H)) ⊆ H := by
    intro y hy
    simpa using (List.mem_filter.mp hy).2
  have := nd'.length_le_of_subset sub
  omega

/-- Degree of a vertex in an appended row list. -/
theorem deg_append [BEq α] (R₁ R₂ : List (List α)) (x : α) :
    ((R₁ ++ R₂).filter fun r => r.contains x).length =
      (R₁.filter fun r => r.contains x).length +
        (R₂.filter fun r => r.contains x).length := by
  simp [List.filter_append]

/-- If each of m row lists has degree at most L at x, their union has
degree at most m·L at x. -/
theorem deg_flatten [BEq α] (x : α) (L : Nat) :
    ∀ Rs : List (List (List α)), (∀ R ∈ Rs, (R.filter fun r => r.contains x).length ≤ L) →
      (Rs.flatten.filter fun r => r.contains x).length ≤ Rs.length * L
  | [], _ => by simp
  | R :: Rs, h => by
    rw [List.flatten_cons,deg_append]
    have h1 := h R (List.mem_cons_self)
    have h2 := deg_flatten x L Rs fun R' hR' => h R' (List.mem_cons_of_mem _ hR')
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- R83 (315), finite part. -/
theorem extract [DecidableEq α] (bad res : List (List α)) (L : Nat)
    (size : ∀ r ∈ res, r.length ≤ 4) (S : List α) (nd : S.Nodup)
    (deg : ∀ x ∈ S, (res.filter fun r => r.contains x).length ≤ L)
    (nonempty : ∀ r ∈ bad, r ≠ []) :
    ∃ T : List α, T.Sublist S ∧ S.length ≤ (3*L+1) * T.length + bad.length ∧
      (∀ r ∈ bad, ¬ r ⊆ T) ∧
      (∀ r ∈ res, ∀ x ∈ r, ∀ y ∈ r, x ≠ y → ¬ r ⊆ T) := by
  let H := bad.filterMap List.head?
  let S' := S.filter fun x => !decide (x ∈ H)
  have sub' : S'.Sublist S := List.filter_sublist
  have nd' : S'.Nodup := nd.filter _
  have deg' : ∀ x ∈ S', (res.filter fun r => r.contains x).length ≤ L :=
    fun x hx => deg x (sub'.subset hx)
  obtain ⟨T,ts,len,once⟩ := BoundedDegree.rows res L size S' nd' deg'
  have hH : H.length ≤ bad.length := List.length_filterMap_le _ _
  have cnt : S.length ≤ S'.length + H.length := delete_count S H nd
  refine ⟨T,ts.trans sub',?_,?_,?_⟩
  · have : S'.length ≤ (3*L+1) * T.length := len
    omega
  · intro r hr rT
    match r, nonempty r hr, hr, rT with
    | a :: r', _, hr, rT =>
      have ha : a ∈ H := List.mem_filterMap.mpr ⟨a :: r',hr,rfl⟩
      have := (List.mem_filter.mp ((ts.subset) (rT (List.mem_cons_self)))).2
      simp [ha] at this
  · intro r hr x hx y hy ne rT
    exact ne (once r hr x (rT hx) y (rT hy) hx hy)

/-- Sidon form of `extract`: every row of E inside S that is bad, or that
contains a small row with two distinct vertices, is not inside T. -/
theorem sidon [DecidableEq α] (E bad res : List (List α)) (L : Nat)
    (size : ∀ r ∈ res, r.length ≤ 4) (S : List α) (nd : S.Nodup)
    (deg : ∀ x ∈ S, (res.filter fun r => r.contains x).length ≤ L)
    (nonempty : ∀ r ∈ bad, r ≠ [])
    (covered : ∀ e ∈ E, e ⊆ S → e ∈ bad ∨
      ∃ r ∈ res, r ⊆ e ∧ ∃ x ∈ r, ∃ y ∈ r, x ≠ y) :
    ∃ T : List α, T.Sublist S ∧ S.length ≤ (3*L+1) * T.length + bad.length ∧
      ∀ e ∈ E, ¬ e ⊆ T := by
  obtain ⟨T,ts,len,hb,hr⟩ := extract bad res L size S nd deg nonempty
  refine ⟨T,ts,len,fun e he eT => ?_⟩
  rcases covered e he (fun x hx => ts.subset (eT hx)) with h|⟨r,hr',re,x,hx,y,hy,ne⟩
  · exact hb e h eT
  · exact hr r hr' x hx y hy ne (fun z hz => eT (re hz))

/-- m samples: the residual lists of the samples plus the low rows. If
each sample list has degree ≤ L on S and the low rows have degree ≤ D,
the extraction keeps T with |S| ≤ (3(mL+D)+1)|T| + |bad|. -/
theorem samples [DecidableEq α] (E bad low : List (List α)) (Rs : List (List (List α)))
    (L D : Nat) (size : ∀ r ∈ Rs.flatten ++ low, r.length ≤ 4)
    (S : List α) (nd : S.Nodup)
    (degR : ∀ x ∈ S, ∀ R ∈ Rs, (R.filter fun r => r.contains x).length ≤ L)
    (degL : ∀ x ∈ S, (low.filter fun r => r.contains x).length ≤ D)
    (nonempty : ∀ r ∈ bad, r ≠ [])
    (covered : ∀ e ∈ E, e ⊆ S → e ∈ bad ∨
      ∃ r ∈ Rs.flatten ++ low, r ⊆ e ∧ ∃ x ∈ r, ∃ y ∈ r, x ≠ y) :
    ∃ T : List α, T.Sublist S ∧
      S.length ≤ (3*(Rs.length*L + D)+1) * T.length + bad.length ∧
      ∀ e ∈ E, ¬ e ⊆ T := by
  refine sidon E bad (Rs.flatten ++ low) (Rs.length*L + D) size S nd ?_ nonempty covered
  intro x hx
  rw [deg_append]
  have := deg_flatten x L Rs (degR x hx)
  have := degL x hx
  omega

end Erdos1206.Extract
