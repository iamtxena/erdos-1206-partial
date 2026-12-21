import Erdos1206.GlobalDensity

namespace Erdos1206
open Collisions

namespace PrefixTree
open GlobalDensity GlobalDensity.PrimeLayers
noncomputable section

/-- The actual cube-Sidon optimum on a complete prefix. -/
def best (N : Nat) := opt (List.range' 1 N)

private theorem block_bound {N d : Nat} (hd : 0 < d) :
    opt (block N d) ≤ best (N/d) := by
  let A := Classical.choose (cubeSidon_maximum (block N d))
  obtain ⟨nd,sub,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum (block N d))
  have rg : InRange N A := by
    refine ⟨nd,fun x hx => ?_⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (sub hx)
    have ⟨l,r⟩ := List.mem_range'_1.mp hu
    exact ⟨Nat.mul_pos hd l,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp (by omega)⟩
  obtain ⟨B,hb,hc,len,_⟩ := slice_with_map hd rg sid
  have all : DivisorSampling.multiples A d = A := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (sub hx)
    exact decide_eq_true (Nat.dvd_mul_right _ _)
  rw [all] at len
  change A.length ≤ _
  rw [← len]
  apply (Classical.choose_spec (cubeSidon_maximum (List.range' 1 (N/d)))).2.2.2 B hb.1 _ hc
  intro x hx
  have := hb.2 x hx
  exact List.mem_range'_1.mpr ⟨this.1,by omega⟩

/-- Restricting any optimizer to the disjoint child blocks. -/
theorem best_cap (N : Nat) (p : 0 < N) : 0 < best N ∧ best N ≤ separate best N := by
  let V := List.range' 1 N
  let U := (blocks N).flatten
  let R := V.filter (fun x => decide (x ∉ U))
  obtain ⟨nd,sub,len⟩ := union_spec N
  have r : R.Nodup := (show V.Nodup from List.nodup_range').sublist List.filter_sublist
  have a : (R ++ U).Nodup := by
    refine List.nodup_append.mpr ⟨r,nd,?_⟩
    rintro x hx _ hy rfl
    exact (of_decide_eq_true (List.mem_filter.mp hx).2) hy
  have b : R ++ U ⊆ V := List.append_subset.mpr ⟨List.filter_sublist.subset,sub⟩
  have c : V ⊆ R ++ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact List.mem_append.mpr (.inr h)
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
  have bound : opt R ≤ N - volume N := by
    have le : opt R ≤ R.length := by
      obtain ⟨hn,hs,_⟩ := Classical.choose_spec (cubeSidon_maximum R)
      exact hn.length_le_of_subset hs
    have z := a.length_le_of_subset b
    change U.length = volume N at len
    rw [List.length_append,len] at z
    simp only [V,List.length_range'] at z
    omega
  have sum : ((blocks N).map opt).sum ≤ subtotal best N := by
    rw [blocks,List.map_map]
    apply Half.mono
    intro d hd
    exact block_bound (mem_children.mp hd).1.pos
  constructor
  · have s : [1] ⊆ V := by
      intro x hx
      obtain rfl : x = 1 := by simpa using hx
      exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
    exact (Classical.choose_spec (cubeSidon_maximum V)).2.2.2 [1] (by simp) s
      (by simp [IsCubeSidon])
  exact Nat.le_trans (PrimeLayers.mono c)
    (Nat.le_trans (Children.subadditive R (blocks N)) (Nat.add_le_add bound sum))

theorem best_telescope {N : Nat} (p : 0 < N) :
    best N + total (loss best) N = N := telescope best (fun n h => (best_cap n h).2) p

/-! ### Upper bound on the loss by a maximal matching of surviving rows

The paper bound `Δ(n) ≤ b + 4ν`: starting from any admissible list `A`
(e.g. a union of local Sidon choices on the parts) and any list `M` of
rows meeting every row inside `A`, deleting the (at most `4|M|`) vertices
of `M` leaves a cube Sidon set.  Taking `M` a maximal matching of the
cross rows gives `Δ ≤ 4Q`. -/

private theorem filter_split (A : List Nat) (p : Nat → Bool) :
    A.length = (A.filter p).length + (A.filter (fun x => !p x)).length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    by_cases h : p a <;>
      simp [h, ih, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem support_flat_len (M : List Quad) :
    (M.flatMap RowExcess.support).length = 4*M.length := by
  induction M with
  | nil => simp
  | cons q M ih =>
    simp only [List.flatMap_cons, List.length_append, RowExcess.support, ih,
        List.length_cons, List.length_nil]
    omega

/-- Deleting the vertices of a hitting family of rows leaves a cube Sidon set.
No disjointness of `M` is required: only that every collision inside `A`
shares a vertex with some row of `M`. -/
theorem delete_rows {N : Nat} {A : List Nat} (nd : A.Nodup)
    (hv : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (M : List Quad)
    (hit : ∀ q, Good N q → QuadInside A q → ∃ r ∈ M, ∃ z ∈ RowExcess.support r, z ∈ RowExcess.support q) :
    A.length ≤ best N + 4*M.length := by
  let U := M.flatMap RowExcess.support
  let B := A.filter (fun x => decide (x ∉ U))
  have bsub : B ⊆ A := List.filter_sublist.subset
  have bnd : B.Nodup := nd.sublist List.filter_sublist
  have brange : ∀ a ∈ B, 1 ≤ a ∧ a ≤ N := fun a ha => hv a (bsub ha)
  have bsid : IsCubeSidon B := by
    refine cubeSidon_of_avoids_collisions brange ?_
    rintro q g ⟨ha,hb,hc,hd⟩
    obtain ⟨r,hr,z,hz,hzq⟩ := hit q g ⟨bsub ha,bsub hb,bsub hc,bsub hd⟩
    have zB : z ∈ B := by
      simp only [RowExcess.support, List.mem_cons, List.not_mem_nil, or_false] at hzq
      rcases hzq with rfl|rfl|rfl|rfl <;> assumption
    have := of_decide_eq_true (List.mem_filter.mp zB).2
    exact this (List.mem_flatMap.mpr ⟨r,hr,hz⟩)
  have ble : B.length ≤ best N := by
    apply (Classical.choose_spec (cubeSidon_maximum (List.range' 1 N))).2.2.2 B bnd _ bsid
    intro x hx
    have := brange x hx
    exact List.mem_range'_1.mpr ⟨this.1,by omega⟩
  have cut : (A.filter (fun x => !decide (x ∉ U))).length ≤ 4*M.length := by
    rw [← support_flat_len M]
    apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
    intro x hx
    have := (List.mem_filter.mp hx).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at this
    exact this
  have hsplit : A.length = B.length + (A.filter (fun x => !decide (x ∉ U))).length :=
    filter_split A (fun x => decide (x ∉ U))
  omega

/-- The canonical separated selection: every vertex outside all child blocks,
together with a maximizer of each child block in ambient coordinates.
Its length is exactly `separate best N`. -/
noncomputable def bestSet (n : Nat) : List Nat :=
  Classical.choose (cubeSidon_maximum (List.range' 1 n))

noncomputable def parts (N : Nat) : List Nat :=
  (List.range' 1 N).filter (fun x => decide (x ∉ (blocks N).flatten)) ++ pick N bestSet

private theorem bestSet_sub (n : Nat) : bestSet n ⊆ List.range' 1 n :=
  (Classical.choose_spec (cubeSidon_maximum (List.range' 1 n))).2.1

theorem parts_nodup (N : Nat) : (parts N).Nodup := by
  obtain ⟨nd,sub,_⟩ := union_spec N
  refine List.nodup_append.mpr ⟨(show (List.range' 1 N).Nodup from List.nodup_range').sublist
    List.filter_sublist, pick_nodup N bestSet
      (fun n => (Classical.choose_spec (cubeSidon_maximum (List.range' 1 n))).1) bestSet_sub, ?_⟩
  rintro x hx _ hy rfl
  exact (of_decide_eq_true (List.mem_filter.mp hx).2)
    (pick_sub_union N bestSet bestSet_sub hy)

theorem parts_range (N : Nat) : ∀ a ∈ parts N, 1 ≤ a ∧ a ≤ N := by
  obtain ⟨_,sub,_⟩ := union_spec N
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · have := List.mem_range'_1.mp (List.filter_sublist.subset h); omega
  · have := List.mem_range'_1.mp (sub (pick_sub_union N bestSet bestSet_sub h)); omega

theorem parts_length (N : Nat) : (parts N).length = separate best N := by
  obtain ⟨nd,sub,len⟩ := union_spec N
  let V := List.range' 1 N
  let U := (blocks N).flatten
  let R := V.filter (fun x => decide (x ∉ U))
  have r : R.Nodup := (show V.Nodup from List.nodup_range').sublist List.filter_sublist
  have a : (R ++ U).Nodup := by
    refine List.nodup_append.mpr ⟨r,nd,?_⟩
    rintro x hx _ hy rfl
    exact (of_decide_eq_true (List.mem_filter.mp hx).2) hy
  have b : R ++ U ⊆ V := List.append_subset.mpr ⟨List.filter_sublist.subset,sub⟩
  have c : V ⊆ R ++ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact List.mem_append.mpr (.inr h)
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
  have e1 := a.length_le_of_subset b
  have e2 := (show V.Nodup from List.nodup_range').length_le_of_subset c
  rw [List.length_append] at e1 e2
  have lenV : V.length = N := List.length_range' ..
  change U.length = volume N at len
  have hR : R.length = N - volume N := by omega
  have : (parts N).length = R.length + (pick N bestSet).length := List.length_append ..
  rw [this, hR, pick_len N bestSet]
  rfl

/-- Paper bound `Δ(n) ≤ b + 4ν` at `b = 0`: if `M` meets every collision inside
the canonical separated selection, the tree loss at `N` is at most `4|M|`.
With `M` a maximal matching of the surviving cross rows this is `Δ ≤ 4ν`. -/
theorem loss_le_rows {N : Nat} (M : List Quad)
    (hit : ∀ q, Good N q → QuadInside (parts N) q →
      ∃ r ∈ M, ∃ z ∈ RowExcess.support r, z ∈ RowExcess.support q) :
    loss best N ≤ 4*M.length := by
  have h := delete_rows (parts_nodup N) (parts_range N) M hit
  rw [parts_length N] at h
  rw [loss]
  omega


/-! ### Matching tests on whole or pruned partitions -/

open Children.LinkCover.Quota

/-- Each child is a copy of the complete prefix. -/
theorem block_opt {d : Nat} (hd : 0 < d) (n : Nat) :
    opt (block n d) = best (n/d) := by
  classical
  have eq : Density.points (LogTickets.SmallFactors n) (n/d) = List.range' 1 (n/d) := by
    apply List.filter_eq_self.mpr
    intro x hx
    have := List.mem_range'_1.mp hx
    have := Nat.div_le_self n d
    exact decide_eq_true (show LogTickets.SmallFactors n x from
      fun _ _ dv => Nat.le_trans (Nat.le_of_dvd (by omega : 0 < x) dv) (by omega))
  simpa only [Children.layer,full,eq,block,best] using Children.opt_layer hd n n

theorem retained_capacity {S : Nat → List Nat} (h : Pruning S) (n : Nat) :
    ((retained S n).map opt).sum = mass S best n := by
  rw [retained,List.map_map]
  apply Half.congr_sum
  intro t ht
  exact block_opt (mem_children.mp ((h n).subset ht)).1.pos n

/-- Use all remaining singletons, including vertices outside every proper node. -/
def partition (n : Nat) :=
  ((List.range' 1 n).filter (fun x => decide (x ∉ (blocks n).flatten))).map (fun x => [x])
    ++ blocks n

theorem partition_excess (n : Nat) : excess (partition n) = loss best n := by
  let V := List.range' 1 n
  let U := (blocks n).flatten
  let L := V.filter (fun x => decide (x ∉ U))
  have sub : U ⊆ V := (union_spec n).2.1
  have cover : V ⊆ L ++ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact List.mem_append.mpr (.inr h)
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
  have joint : opt (L ++ U) = best n :=
    Nat.le_antisymm (PrimeLayers.mono (List.append_subset.mpr ⟨List.filter_sublist.subset,sub⟩))
      (PrimeLayers.mono cover)
  have singleton (x : Nat) : opt [x] = 1 := by
    have ⟨nd,s,_,m⟩ := Classical.choose_spec (cubeSidon_maximum [x])
    exact Nat.le_antisymm (nd.length_le_of_subset s)
      (m [x] (by simp) (List.Subset.refl _) (by simp [IsCubeSidon]))
  have all (W : List Nat) : (W.map (fun x => [x])).flatten = W ∧
      ((W.map (fun x => [x])).map opt).sum = W.length := by
    induction W with
    | nil => simp
    | cons x W ih => simp only [List.map_cons,List.sum_cons,List.flatten_cons,
        List.singleton_append,ih.1,ih.2,singleton,List.length_cons,Nat.add_comm,and_self]
  have cap : ((blocks n).map opt).sum = subtotal best n :=
    retained_capacity (S := children) (fun _ => List.Sublist.refl _) n
  have sep : L.length + subtotal best n = separate best n := by
    have a := parts_length n
    rw [parts,List.length_append,pick_len] at a
    exact a
  change excess (L.map (fun x => [x]) ++ blocks n) = _
  rw [excess,List.map_append,List.sum_append,(all L).2,cap,sep,
    List.flatten_append,(all L).1,joint,loss]

private theorem score_exists (R : List (List Nat)) :
    ∃ b, (∀ t, MatchTest R t → t ≤ b) ∧
      ∀ a, (∀ t, MatchTest R t → t ≤ a) → b ≤ a :=
  Divisors.least ⟨excess R,fun _ test => match_lower test⟩

/-- Minimum over all local choices of their total shortfall plus the
maximum number of pairwise disjoint surviving cross rows. -/
def score (R : List (List Nat)) := Classical.choose (score_exists R)

theorem test_le_score {R : List (List Nat)} {k : Nat} (test : MatchTest R k) :
    k ≤ score R := (Classical.choose_spec (score_exists R)).1 _ test

theorem score_test (R : List (List Nat)) : MatchTest R (score R) := by
  have h := Classical.choose_spec (score_exists R)
  change (∀ t, MatchTest R t → t ≤ score R) ∧
    (∀ a, (∀ t, MatchTest R t → t ≤ a) → score R ≤ a) at h
  by_cases z : score R = 0
  · rw [z]
    exact fun _ _ _ _ => ⟨[],List.Pairwise.nil,by simp,by simp,Nat.zero_le _⟩
  apply Classical.byContradiction
  intro no
  have u := h.2 (score R - 1) (by
    intro t ht
    have := h.1 t ht
    have ne : t ≠ score R := by rintro rfl; exact no ht
    omega)
  omega

theorem score_bounds (R : List (List Nat)) :
    score R ≤ excess R ∧ excess R ≤ 4 * score R := by
  have t : (excess R + 3)/4 ≤ score R :=
    (Classical.choose_spec (score_exists R)).1 _ (match_upper R)
  exact ⟨match_lower (score_test R),by omega⟩

theorem loss_matching (n : Nat) :
    score (partition n) ≤ loss best n ∧ loss best n ≤ 4 * score (partition n) := by
  rw [← partition_excess]
  exact score_bounds _

theorem retained_bounds {S : Nat → List Nat} (h : Pruning S) (n : Nat) :
    score (retained S n) ≤ loss best n ∧
    mass S best n - best n ≤ 4 * score (retained S n) := by
  have sub : (retained S n).Sublist (partition n) :=
    ((h n).map (block n)).trans (List.sublist_append_right _ _)
  have eq := score_bounds (retained S n)
  refine ⟨Nat.le_trans eq.1 (Nat.le_trans (excess_mono sub) (Nat.le_of_eq (partition_excess n))),?_⟩
  have l : opt (retained S n).flatten ≤ best n :=
    PrimeLayers.mono (retained_spec h n).2.1
  rw [← retained_capacity h]
  exact Nat.le_trans (Nat.sub_le_sub_left l _) eq.2

/-- Integer upper charges for the retained matching test. The omitted
volume is paid once per occurrence, without any density denominator. -/
theorem matching_path {S : Nat → List Nat} (h : Pruning S) {N K D : Nat}
    (w u : Nat → Nat)
    (pay : ∀ n, K ≤ n → n ≤ N →
      D*n*(4 * score (retained S n)) ≤ mass S best n*w n ∧ D*missing S n + w n ≤ u n)
    (p : 0 < N) : D*N ≤ D*K*best N + total u N := by
  refine pruned_path h best w u (fun n pn => (best_cap n pn).1) ?_ p
  intro n g b
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (retained_bounds h n).2) (pay n g b).1,
    (pay n g b).2⟩

theorem best_path {N K D : Nat} (w : Nat → Nat) (pk : 0 < K)
    (pay : ∀ n, K ≤ n → n ≤ N → D*n*loss best n ≤ separate best n*w n)
    (p : 0 < N) : D*N ≤ D*K*best N + total w N := path best w pk best_cap pay p

/-- Uniformly bounded mean cost per vertex on the entire tree.
An integer charge w n may be rounded up from n * loss / best. -/
def BoundedCost :=
  ∃ C : Nat, ∀ N, 0 < N → ∃ w : Nat → Nat,
    (∀ n, 0 < n → n ≤ N → n*loss best n ≤ best n*w n) ∧ total w N ≤ C*N

theorem linear_iff :
    (∃ k : Nat, k ≥ 1 ∧ ∀ N : Nat, N ≥ 1 →
      ∃ A : List Nat, A.Nodup ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
        IsCubeSidon A ∧ A.length*k ≥ N) ↔ BoundedCost := by
  constructor
  · rintro ⟨k,_,h⟩
    refine ⟨k,fun N p => ⟨fun n => k*loss best n,?_,?_⟩⟩
    · intro n pn _
      obtain ⟨A,nd,b,hs,den⟩ := h n pn
      have sub : A ⊆ List.range' 1 n := by
        intro x hx
        have := b x hx
        exact List.mem_range'_1.mpr ⟨this.1,by omega⟩
      have le : A.length ≤ best n :=
        (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 A nd sub hs
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans den (Nat.mul_le_mul_right k le))
    · have eq : total (fun n => k*loss best n) N = k*total (loss best) N :=
        Half.mul (scales N) k (fun t => loss best (N/t))
      rw [eq]
      exact Nat.mul_le_mul_left k (by have := best_telescope p; omega)
  · rintro ⟨C,h⟩
    refine ⟨2^(2*C+1),Nat.pow_pos (by decide),fun N p => ?_⟩
    obtain ⟨w,pay,small⟩ := h N p
    have le := dyadic best w best_cap pay (2*C+1) p
    rw [Nat.succ_mul,Nat.mul_assoc 2 C N] at le
    let V := List.range' 1 N
    let A := Classical.choose (cubeSidon_maximum V)
    obtain ⟨nd,sub,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum V)
    refine ⟨A,nd,fun x hx => ?_,sid,?_⟩
    · have := List.mem_range'_1.mp (sub hx)
      omega
    · change N ≤ best N * 2^(2*C+1)
      rw [Nat.mul_comm]
      omega

end
end PrefixTree

namespace TransversalSearch
open Collisions

def probe (q : Quad) : Bits (List Nat) :=
  (RowExcess.support q).map fun x A => decide (x ∈ A)

theorem eliminates {N : Nat} {q : Quad} (g : Good N q) (W : List (List Nat))
    (A) (m : A ∈ hit W (probe q)) : ¬ IsCubeSidon A := by
  have inside (x) (hx : x ∈ RowExcess.support q) : x ∈ A :=
    of_decide_eq_true ((mem_hit.mp m).2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
  obtain ⟨a,b,c,d⟩ : QuadInside A q := GlobalDensity.Separated.inside.mp (fun _ hx => inside _ hx)
  obtain ⟨_,l,i,j,_,e⟩ := g
  exact fun h => h.no_crossing a b c d (by omega) l (by omega) e

open Classical in
/-- W may be the Cartesian product of the local Sidon choices. Only
the allowed cube queries are tested. The threshold is cleared over
integers, and the final bound is for the number of unfiltered states. -/
theorem cube_path {N k d t : Nat} {W : List (List Nat)} (pk : 0 < k)
    (choose : List (List Nat) → Quad → Prop)
    (ok : ∀ L q, choose L q → Good N q)
    (large : (k^4-1)^t * W.length < (k^4)^t * (W.filter (fun A => decide (IsCubeSidon A))).length) :
    ∃ j V, j < t ∧ Path (fun L R => ∃ q, choose L q ∧ probe q = R) k d j W V ∧
      W.length ≤ (k^3*d)^j * V.length ∧ ∀ q, choose V q → ¬balanced k d V (probe q) := by
  let allow := fun L R => ∃ q, choose L q ∧ probe q = R
  let g := fun A => decide (IsCubeSidon A)
  have legal : ∀ L R, allow L R → R.length = 4 ∧ ∀ A ∈ hit L R, g A = false := by
    rintro L _ ⟨q,h,rfl⟩
    exact ⟨rfl,fun A m => decide_eq_false (eliminates (ok L q h) L A m)⟩
  obtain ⟨j,V,lt,p,stop⟩ := short_path (d := d) legal large
  exact ⟨j,V,lt,p,path_size pk p,fun q h => stop _ ⟨q,h,rfl⟩⟩

/-- R98 audit of the R97 challenge. With m ≥ 4q, a terminal history of
depth j ≤ n/(32q) and the decode inequality m s ≤ m J + 2v + 8 m j
(paper (371), TerminalWeight.decode form), the bound q J ≤ n already
forces 4 q s ≤ 7 n. Since J ≤ f ≤ s, "J ≤ δn on every short terminal
history" is equivalent, up to the factor 7/4, to s(n) ≤ δn itself. -/
theorem short_history {m s J v j n q : Nat} (pm : 0 < m) (hm : 4*q ≤ m)
    (dec : m*s ≤ m*J + 2*v + 8*m*j) (hv : v ≤ n) (hj : 32*q*j ≤ n) (hJ : q*J ≤ n) :
    4*q*s ≤ 7*n := by
  apply Nat.le_of_mul_le_mul_left _ pm
  have a := Nat.mul_le_mul_left (4*q) dec
  have b : 4*q*(m*J + 2*v + 8*m*j) = 4*m*(q*J) + 8*q*v + m*(32*q*j) := by
    rw [Nat.mul_add, Nat.mul_add]
    have x1 : 4*q*(m*J) = 4*m*(q*J) := by ac_rfl
    have x2 : 4*q*(2*v) = 8*q*v := by rw [← Nat.mul_assoc, Nat.mul_right_comm 4 q 2]
    have x3 : 4*q*(8*m*j) = m*(32*q*j) := by
      rw [show 32 = 4*8 from rfl]; ac_rfl
    rw [x1, x2, x3]
  have c1 := Nat.mul_le_mul_left (4*m) hJ
  have c2 := Nat.mul_le_mul_left m hj
  have c3 : 8*q*v ≤ 2*m*n := by
    have := Nat.mul_le_mul hm hv
    calc 8*q*v = 2*((4*q)*v) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ 2*(m*n) := Nat.mul_le_mul_left 2 this
      _ = 2*m*n := by rw [Nat.mul_assoc]
  have e : m*(4*q*s) = 4*q*(m*s) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have f : m*(7*n) = 4*m*n + 2*m*n + m*n := by
    rw [Nat.mul_left_comm, Nat.mul_assoc 4 m n, Nat.mul_assoc 2 m n]; omega
  rw [e, f]
  rw [b] at a
  have : 4*m*(q*J) ≤ 4*m*n := c1
  omega

end TransversalSearch

namespace PrefixTree

/-- Markov form of the unconditional telescope (361): the total length
of tree nodes whose loss is at least a 1/q fraction of their length is
at most q N. This holds with no hypothesis on α and no search. -/
theorem heavy_volume {N q : Nat} (p : 0 < N) :
    Half.sum (scales N) (fun t => if N/t ≤ q * loss best (N/t) then N/t else 0) ≤ q*N := by
  have h : ∀ t ∈ scales N,
      (if N/t ≤ q * loss best (N/t) then N/t else 0) ≤ q * loss best (N/t) := by
    intro t _
    split <;> omega
  have m := Half.mono h
  rw [Half.mul] at m
  have tel := best_telescope p
  unfold total at tel
  exact Nat.le_trans m (Nat.mul_le_mul_left q (by omega))

end PrefixTree

namespace PrefixTree
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota
noncomputable section

/-- All vertices outside the children of size at least 12. Every omitted
child can be kept in full before imposing constraints between parts. -/
def freePart (N : Nat) :=
  (List.range' 1 N).filter (fun x => decide (x ∉ (retained largeBlocks N).flatten))

theorem below_twelve {n : Nat} (h : n < 12) : best n = n := by
  have sid : IsCubeSidon (List.range' 1 11) := by
    apply SortCheck.sidon_of_check 12
    all_goals decide +kernel
  obtain ⟨nd,sub,_,mx⟩ := Classical.choose_spec (cubeSidon_maximum (List.range' 1 n))
  have ok : List.range' 1 n ⊆ List.range' 1 11 := by
    intro x hx
    have := List.mem_range'_1.mp hx
    exact List.mem_range'_1.mpr (by omega)
  exact Nat.le_antisymm (by simpa only [List.length_range',best,opt] using nd.length_le_of_subset sub)
    (by simpa only [List.length_range',best,opt] using
      mx _ List.nodup_range' (List.Subset.refl _) (sid.subset ok))

theorem free_size (N : Nat) :
    (freePart N).length + mass largeBlocks id N = N := by
  obtain ⟨nd,sub,len⟩ := retained_spec largeBlocks_pruning N
  let V := (retained largeBlocks N).flatten
  have a : (freePart N ++ V).Nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',nd,?_⟩
    rintro x hx _ hy rfl
    exact of_decide_eq_true (List.mem_filter.mp hx).2 hy
  have b : freePart N ++ V ⊆ List.range' 1 N :=
    List.append_subset.mpr ⟨List.filter_sublist.subset,sub⟩
  have c : List.range' 1 N ⊆ freePart N ++ V := by
    intro x hx
    by_cases h : x ∈ V
    · exact List.mem_append.mpr (.inr h)
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
  have eq := Nat.le_antisymm (a.length_le_of_subset b)
    (List.Nodup.length_le_of_subset List.nodup_range' c)
  simpa only [V,List.length_append,len,List.length_range'] using eq

theorem free_capacity (N : Nat) :
    separate best N = (freePart N).length + mass largeBlocks best N := by
  have eq : subtotal best N + mass largeBlocks id N = volume N + mass largeBlocks best N := by
    unfold subtotal mass largeBlocks volume
    rw [Half.filter_sum,Half.filter_sum,← Half.add,← Half.add]
    apply Half.congr_sum
    intro t _
    by_cases h : 12 ≤ N/t
    · simp [h,Nat.add_comm]
    · simp [h,below_twelve (Nat.lt_of_not_ge h)]
  have := free_size N
  have := volume_le N
  unfold separate
  omega

/-- The gap left by retaining all large children is bounded on both sides.
Any Sidon choice loses at least the cover cost inside the omitted parts. -/
theorem free_gap (N : Nat) :
    excess (retained largeBlocks N) + ((freePart N).length - opt (freePart N)) ≤ loss best N ∧
    loss best N ≤ excess (retained largeBlocks N) + (freePart N).length := by
  let V := (retained largeBlocks N).flatten
  have sub : List.range' 1 N ⊆ freePart N ++ V := by
    intro x hx
    by_cases h : x ∈ V
    · exact List.mem_append.mpr (.inr h)
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
  have up : best N ≤ opt (freePart N) + opt V := by
    have := Children.subadditive (freePart N) [V]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at this
    exact Nat.le_trans (PrimeLayers.mono sub) this
  have lo : opt V ≤ best N := PrimeLayers.mono (retained_spec largeBlocks_pruning N).2.1
  have cap : opt V ≤ mass largeBlocks best N := by
    have := Children.subadditive [] (retained largeBlocks N)
    have z := (Classical.choose_spec (cubeSidon_maximum [])).1.length_le_of_subset
      (Classical.choose_spec (cubeSidon_maximum [])).2.1
    have zl : opt [] = 0 := Nat.eq_zero_of_le_zero z
    rwa [List.nil_append,zl,Nat.zero_add,retained_capacity largeBlocks_pruning] at this
  have fl : opt (freePart N) ≤ (freePart N).length :=
    (Classical.choose_spec (cubeSidon_maximum _)).1.length_le_of_subset
      (Classical.choose_spec (cubeSidon_maximum _)).2.1
  rw [loss,free_capacity,excess,retained_capacity largeBlocks_pruning]
  unfold V at *
  omega

/-- A point deletes at most four of the crossing dilations, once for
each possible coefficient. -/
theorem seeds_free (N : Nat) :
    (seeds N).length ≤ 4*((freePart N).length - opt (freePart N)) := by
  let V := freePart N
  let A := Classical.choose (cubeSidon_maximum V)
  let D := V.filter (fun x => decide (x ∉ A))
  obtain ⟨nd,sub,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum V)
  have size : D.length ≤ V.length - opt V := by
    have dn : D.Nodup := (show V.Nodup from List.Nodup.sublist List.filter_sublist
      List.nodup_range').sublist List.filter_sublist
    have cat : (D ++ A).Nodup := by
      refine List.nodup_append.mpr ⟨dn,nd,?_⟩
      rintro x hx _ hy rfl
      exact of_decide_eq_true (List.mem_filter.mp hx).2 hy
    have le := cat.length_le_of_subset (List.append_subset.mpr ⟨List.filter_sublist.subset,sub⟩)
    rw [List.length_append] at le
    change D.length ≤ V.length - A.length
    omega
  let l := fun x : Nat => [x,x/9,x/10,x/12]
  have s : seeds N ⊆ D.flatMap l := by
    intro d hd
    have pd := (Density.mem.mp hd).1
    have mem {i} (p : 0 < i) (h : i ≤ 12) : d*i ∈ V := by
      obtain ⟨a,b,c⟩ := seed_outside hd p h
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨a,by omega⟩,decide_eq_true c⟩
    apply Classical.byContradiction
    intro no
    have keep {i} (p : 0 < i) (h : i ≤ 12) (hit : d ∈ l (d*i)) : d*i ∈ A := by
      apply Classical.byContradiction
      intro out
      exact no (List.mem_flatMap.mpr ⟨d*i,List.mem_filter.mpr
        ⟨mem p h,decide_eq_true out⟩,hit⟩)
    have a := keep (i := 1) (by decide) (by decide) (by simp [l])
    have b := keep (i := 12) (by decide) (by decide) (by simp [l])
    have c := keep (i := 9) (by decide) (by decide) (by simp [l])
    have e := keep (i := 10) (by decide) (by decide) (by simp [l])
    have cube : (d*1)^3+(d*12)^3 = (d*9)^3+(d*10)^3 := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.mul_add,← Nat.mul_add]
    have := (sid _ a _ b _ c _ e (by omega) (by omega) cube).1
    omega
  have len : (D.flatMap l).length = D.length*4 := by
    rw [List.length_flatMap]
    exact Half.const D 4
  have b := (show (seeds N).Nodup from Density.nodup _ _).length_le_of_subset s
  rw [len] at b
  change _ ≤ 4*(V.length-opt V)
  omega

theorem seeds_loss (N : Nat) :
    4*excess (retained largeBlocks N) + (seeds N).length ≤ 4*loss best N := by
  have := (free_gap N).1
  have := seeds_free N
  omega

/-- Even after simultaneous reoptimization in all parts, the root
coupling and its matching test both grow faster than any fixed power
with exponent below one. -/
theorem coupling_power (q : Nat) : ∃ C : Nat, ∀ N : Nat, 12 ≤ N →
    N^q ≤ C*(score (partition N))^(q+1) ∧ N^q ≤ C*(loss best N)^(q+1) := by
  obtain ⟨c,h⟩ := seeds_power q
  refine ⟨c*16^(q+1),?_⟩
  intro N p
  have := seeds_loss N
  have m := loss_matching N
  have u : (seeds N).length ≤ 16*score (partition N) := by omega
  have a := Nat.le_trans (h N p) (Nat.mul_le_mul_left c (Nat.pow_le_pow_left u (q+1)))
  rw [Nat.mul_pow,← Nat.mul_assoc] at a
  exact ⟨a,Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m.1 _))⟩

open Children.LinkCover MinimalCover

private theorem twentyThree :
    IsCubeSidon ((List.range' 1 23).erase 9) := by
  apply SortCheck.sidon_of_check 12
  all_goals decide +kernel

theorem short_best {h : Nat} (u : h ≤ 23) : h ≤ best h + 1 := by
  let L := (List.range' 1 h).erase 9
  have sub : L ⊆ (List.range' 1 23).erase 9 := by
    intro x hx
    have ne : x ≠ 9 := by
      rintro rfl
      exact List.Nodup.not_mem_erase List.nodup_range' hx
    apply (List.mem_erase_of_ne ne).mpr
    have := List.mem_range'_1.mp (List.erase_subset hx)
    exact List.mem_range'_1.mpr (by omega)
  have bd : L.length ≤ best h :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 L
      (List.Nodup.sublist (List.erase_sublist ..) List.nodup_range')
      List.erase_subset (twentyThree.subset sub)
  unfold L at bd
  by_cases a : 9 ∈ List.range' 1 h
  · rw [List.length_erase_of_mem a,List.length_range'] at bd; omega
  · rw [List.erase_of_not_mem a,List.length_range'] at bd; omega


/-- Test a matching supported on marked coordinates. The deletion allowance
within these coordinates is at most the drop in the local minimum cover
numbers on removing them all at once. -/
theorem coordinate_test (B : Nat → Bool) {R S P : List (List Nat)} (sub : R.Sublist S)
    (ns : S.flatten.Nodup) (mat : Matching P) (rowsub : P ⊆ rows (R.flatten.filter B)) :
    MatchTest S (P.length + (R.map opt).sum - (R.flatten.filter B).length -
      (R.map fun U => opt (U.filter fun x => !B x)).sum) := by
  intro A nd asub good
  let f := fun x => decide (x ∈ A)
  let D := (R.flatten.filter B).filter (fun x => !f x)
  have pay : (S.flatten.filter f).length + (R.map opt).sum ≤
      ((R.flatten.filter B).filter f).length +
      (R.map fun U => opt (U.filter fun x => !B x)).sum + (S.map opt).sum := by
    clear mat rowsub asub D
    induction sub with
    | slnil => simp
    | cons U _ ih =>
      rw [List.flatten_cons] at ns
      obtain ⟨nu,n,_⟩ := List.nodup_append.mp ns
      have h := ih n (fun V hv => good V (.tail _ hv))
      have le : (U.filter f).length ≤ opt U :=
        (Classical.choose_spec (cubeSidon_maximum U)).2.2.2 _
          (nu.sublist List.filter_sublist) List.filter_sublist.subset
          ((good U (.head _)).subset (by
            intro x hx
            have := List.mem_filter.mp hx
            exact List.mem_filter.mpr ⟨of_decide_eq_true this.2,decide_eq_true this.1⟩))
      rw [List.flatten_cons,List.filter_append,List.length_append,List.map_cons,List.sum_cons]
      omega
    | cons_cons U _ ih =>
      rw [List.flatten_cons] at ns
      obtain ⟨nu,n,_⟩ := List.nodup_append.mp ns
      have h := ih n (fun V hv => good V (.tail _ hv))
      have le : ((U.filter f).filter (fun x => !B x)).length ≤
          opt (U.filter fun x => !B x) := by
        apply (Classical.choose_spec (cubeSidon_maximum _)).2.2.2
        · exact (nu.sublist List.filter_sublist).sublist List.filter_sublist
        · intro x hx
          obtain ⟨hx,hb⟩ := List.mem_filter.mp hx
          exact List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1,hb⟩
        · apply (good U (.head _)).subset
          intro x hx
          obtain ⟨hx,hf⟩ := List.mem_filter.mp (List.mem_filter.mp hx).1
          exact List.mem_filter.mpr ⟨of_decide_eq_true hf,decide_eq_true hx⟩
      have eq := MinimalCover.filter_split B (U.filter f)
      have comm : (U.filter f).filter B = (U.filter B).filter f := by
        simp only [List.filter_filter,Bool.and_comm]
      rw [comm] at eq
      simp only [List.flatten_cons,List.filter_append,List.length_append,List.map_cons,List.sum_cons]
      omega
  have count : A.length ≤ (S.flatten.filter f).length :=
    nd.length_le_of_subset (fun x hx => List.mem_filter.mpr ⟨asub hx,decide_eq_true hx⟩)
  have incl : missed P D ⊆ rows A := by
    intro e he
    obtain ⟨hp,live⟩ := mem_missed.mp he
    obtain ⟨a,ha,b,hb,c,hc,d,hd,rel,rfl⟩ := mem_rows.mp (rowsub hp)
    have keep {x} (hx : x ∈ R.flatten.filter B) (m : x ∈ [a,b,c,d]) : x ∈ A :=
      Classical.byContradiction fun no => live x m (List.mem_filter.mpr
        ⟨hx,by simp [f,no]⟩)
    exact mem_rows.mpr ⟨_,keep ha (by simp),_,keep hb (by simp),_,keep hc (by simp),
      _,keep hd (by simp),rel,rfl⟩
  refine ⟨missed P D,mat.filter _,incl,?_,?_⟩
  · intro e he U hu s
    obtain ⟨a,ha,b,hb,c,hc,d,hd,⟨ab,cd,cub,ne⟩,rfl⟩ := mem_rows.mp (incl he)
    have mem {x} (hx : x ∈ A) (m : x ∈ [a,b,c,d]) :
        x ∈ A.filter (fun v => decide (v ∈ U)) :=
      List.mem_filter.mpr ⟨hx,decide_eq_true (s m)⟩
    exact ne (good U hu _ (mem ha (by simp)) _ (mem hb (by simp))
      _ (mem hc (by simp)) _ (mem hd (by simp)) ab cd cub)
  · have l := Mixture.matching_split mat D
    have le : Mixture.cnt D P.flatten ≤ D.length := List.length_filter_le _ _
    have eq : ((R.flatten.filter B).filter f).length + D.length =
        (R.flatten.filter B).length := MinimalCover.filter_split f _
    omega

/-- A fixed matching can be charged only to the internal deletion budgets
of the parts it uses. All other parts may be reoptimized arbitrarily. -/
theorem submatching_test {R S P : List (List Nat)} (sub : R.Sublist S)
    (ns : S.flatten.Nodup) (mat : Matching P) (rowsub : P ⊆ rows R.flatten) :
    MatchTest S (P.length + (R.map opt).sum - R.flatten.length) := by
  have z : opt [] = 0 := Nat.eq_zero_of_le_zero
    ((Classical.choose_spec (cubeSidon_maximum [])).1.length_le_of_subset
      (Classical.choose_spec (cubeSidon_maximum [])).2.1)
  have keep (L : List Nat) : L.filter (fun _ => true) = L := by
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
  have drop (L : List Nat) : L.filter (fun _ => false) = [] := by
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
  have no : (R.map (fun U => opt (U.filter fun _ => false))).sum = 0 := by
    clear sub rowsub
    induction R with
    | nil => rfl
    | cons U R ih => rw [List.map_cons,List.sum_cons,ih,drop,z]
  have result := coordinate_test (fun _ => true) sub ns mat (P := P) (by simpa only [keep] using rowsub)
  simpa only [keep,Bool.not_true,no,Nat.sub_zero] using result

/-- Lift disjoint rows on child scales to disjoint rows at every
selected common coordinate. Charges the full allowance for arbitrary
internal deletions before extracting a coupling lower bound. -/
theorem column_matching {N : Nat} {S : Nat → List Nat} (pr : Pruning S)
    {J : List Nat} (nd : J.Nodup)
    (range : ∀ t ∈ S N, ∀ i ∈ J, 0 < i ∧ i ≤ N/t)
    {W : List (List Nat)} (mw : Matching W) (sub : W ⊆ rows (S N)) :
    ∃ L, Matching L ∧ L ⊆ rows (retained S N).flatten ∧ L.length = W.length * J.length := by
  let V := (retained S N).flatten
  let col := fun (e : List Nat) (i : Nat) => e.map (· * i)
  let L := W.flatMap fun e => J.map (col e)
  have size : L.length = W.length * J.length := by
    rw [show L = W.flatMap (fun e => J.map (col e)) from rfl,List.length_flatMap]
    simpa only [List.length_map,Half.sum] using Half.const W J.length
  have info {t i} (ht : t ∈ S N) (hi : i ∈ J) :
      Child N t ∧ 0 < t*i ∧ t*i ≤ N ∧ t*i ∈ V := by
    obtain ⟨p,h⟩ := range t ht i hi
    have a := mem_children.mp ((pr N).subset ht)
    exact ⟨a,Nat.mul_pos a.1.pos p,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le a.1.pos).mp h,
      List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,
        List.mem_map.mpr ⟨i,List.mem_range'_1.mpr ⟨p,by omega⟩,rfl⟩⟩⟩
  have unpack {e t} (he : e ∈ W) (ht : t ∈ e) : t ∈ S N := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,_,rfl⟩ := mem_rows.mp (sub he)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have uniq {e f i j x} (he : e ∈ W) (hf : f ∈ W) (hi : i ∈ J) (hj : j ∈ J)
      (hx : x ∈ col e i) (hy : x ∈ col f j) : i = j ∧ ∃ t ∈ e, t ∈ f := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hy
    obtain ⟨a,p,h,_⟩ := info (unpack he ht) hi
    have b := (info (unpack hf hu) hj).1
    have tu := a.unique b p h (Nat.dvd_mul_right _ _) ⟨j,eq.symm⟩
    subst u
    exact ⟨Nat.eq_of_mul_eq_mul_left a.1.pos eq.symm,t,ht,hu⟩
  have mat : Matching L := by
    rw [Matching,List.pairwise_flatMap]
    constructor
    · intro e he
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hi hj ne x hx hy =>
        ne (uniq he he hi hj hx hy).1) nd
    refine List.Pairwise.imp_of_mem ?_ mw
    intro e f he hf dis a ha b hb x hx hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    obtain ⟨_,t,l,r⟩ := uniq he hf hi hj hx hy
    exact dis t l r
  have lc : L ⊆ rows V := by
    intro r hr
    obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a,ha,b,hb,c,hc,d,hd,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp (sub he)
    have inside {t} (ht : t ∈ S N) := (info ht hi).2.2.2
    have pi := (range a ha i hi).1
    refine mem_rows.mpr ⟨_,inside ha,_,inside hb,_,inside hc,_,inside hd,
      ⟨Nat.mul_le_mul_right _ ab,Nat.mul_le_mul_right _ cd,?_,?_⟩,rfl⟩
    · simp only [Nat.mul_pow,← Nat.add_mul,eq]
    · exact fun h => ne ⟨Nat.eq_of_mul_eq_mul_right pi h.1,Nat.eq_of_mul_eq_mul_right pi h.2⟩
  exact ⟨L,mat,lc,size⟩

theorem column_score {N : Nat} {S : Nat → List Nat} (pr : Pruning S)
    {J : List Nat} (nd : J.Nodup)
    (range : ∀ t ∈ S N, ∀ i ∈ J, 0 < i ∧ i ≤ N/t)
    {W : List (List Nat)} (mw : Matching W) (sub : W ⊆ rows (S N))
    {T : List (List Nat)} (incl : (retained S N).Sublist T) (nt : T.flatten.Nodup) :
    W.length * J.length ≤ (mass S id N - mass S best N) + score T := by
  obtain ⟨L,mat,lc,size⟩ := column_matching pr nd range mw sub
  have t := test_le_score (submatching_test incl nt mat lc)
  rw [size,retained_capacity pr,(retained_spec pr N).2.2] at t
  omega

theorem column_packing {N : Nat} {S : Nat → List Nat} (pr : Pruning S)
    {J : List Nat} (nd : J.Nodup)
    (range : ∀ t ∈ S N, ∀ i ∈ J, 0 < i ∧ i ≤ N/t)
    {W : List (List Nat)} (mw : Matching W) (sub : W ⊆ rows (S N)) :
    W.length * J.length ≤ (mass S id N - mass S best N) + excess (retained S N) := by
  have := column_score pr nd range mw sub (List.Sublist.refl _) (retained_spec pr N).1
  exact Nat.le_trans this (Nat.add_le_add_left (score_bounds _).1 _)

theorem short_columns {N : Nat} {S : Nat → List Nat} (pr : Pruning S)
    (sizes : ∀ t ∈ S N, 16 ≤ N/t ∧ N/t ≤ 23)
    {W : List (List Nat)} (mw : Matching W) (sub : W ⊆ rows (S N)) :
    16*W.length ≤ (S N).length + excess (retained S N) := by
  have cost : mass S id N ≤ (S N).length + mass S best N := by
    have b : Half.sum (S N) (fun t => N/t) ≤ Half.sum (S N) (fun t => 1 + best (N/t)) :=
      Half.mono (fun t ht => by rw [Nat.add_comm]; exact short_best (sizes t ht).2)
    rw [Half.add,Half.const,Nat.mul_one] at b
    exact b
  have e := column_packing (N := N) (J := List.range' 1 16) pr List.nodup_range'
    (fun t ht i hi => by
      have := List.mem_range'_1.mp hi
      have := (sizes t ht).1
      omega) mw sub
  rw [List.length_range',Nat.mul_comm] at e
  omega

theorem prime_column {V : List Nat} {d : Nat} (pd : 0 < d)
    (h : ∀ p ∈ [12377,18233,15731,15959], d*p ∈ V) :
    [d*12377,d*18233,d*15731,d*15959] ∈ rows V := by
  refine mem_rows.mpr ⟨_,h 12377 (by decide),_,h 18233 (by decide),
    _,h 15731 (by decide),_,h 15959 (by decide),⟨by omega,by omega,?_,by omega⟩,rfl⟩
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.mul_add,← Nat.mul_add]

def labels : List Nat := [12377,18233,15731,15959]

theorem labels_spec {p : Nat} (h : p ∈ labels) :
    Sieve.Prime p ∧ 12377 ≤ p ∧ p ≤ 18233 := by
  have b : 12377 ≤ p ∧ p ≤ 18233 := by simp [labels] at h; omega
  have test : ∀ p ∈ labels, ∀ i ∈ List.range' 2 134, ¬i ∣ p := by decide +kernel
  refine ⟨⟨by omega,?_⟩,b⟩
  rintro t ⟨u,e⟩
  have small (i : Nat) (dv : i ∣ p) : i = 1 ∨ 136 ≤ i := by
    have := Nat.pos_of_dvd_of_pos dv (by omega)
    exact Classical.byContradiction fun no => test p h i (List.mem_range'_1.mpr (by omega)) dv
  rcases small t ⟨u,e⟩ with r|r
  · exact Or.inl r
  rcases small u ⟨t,by rwa [Nat.mul_comm]⟩ with s|s
  · rw [s,Nat.mul_one] at e; exact Or.inr e.symm
  have := Nat.mul_le_mul r s
  omega

/-- Every listed multiplier supplies four actual children with a common
range of sixteen coordinates. The hypothesis on sealed rows is the only
one involving the ambient collision census. -/
def Liftable (N d : Nat) :=
  0 < d ∧ 291728*d ≤ N ∧ N < 297048*d ∧ DenseDivisors 291728 d ∧
  (∀ q, 1 < q → q ∣ d → 18233 < q) ∧ (∀ p ∈ labels, Sealed N (d*p))

theorem Liftable.child {N d p : Nat} (h : Liftable N d) (hp : p ∈ labels) :
    Child N (d*p) ∧ 16 ≤ N/(d*p) ∧ N/(d*p) ≤ 23 := by
  obtain ⟨pd,l,u,dense,rough,closed⟩ := h
  obtain ⟨prime,a,b⟩ := labels_spec hp
  have pos := Nat.mul_pos pd (by omega : 0 < p)
  have := Nat.mul_le_mul_left d a
  have := Nat.mul_le_mul_left d b
  have high : N/(d*p) < 24 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  exact ⟨dense.prime_child pd l prime (by omega) (by omega)
    (fun q x y => Nat.lt_of_le_of_lt b (rough q x y)) (closed _ hp),
    (Nat.le_div_iff_mul_le pos).mpr (by omega),by omega⟩

theorem lifted_score {N : Nat} {D : List Nat} (nd : D.Nodup)
    (ok : ∀ d ∈ D, Liftable N d) :
    12*D.length ≤ score (retained largeBlocks N) := by
  let W := D.map fun d => labels.map (d*·)
  let S := fun n => (largeBlocks n).filter fun t => decide (t ∈ W.flatten)
  have pr : Pruning S :=
    fun n => List.Sublist.trans List.filter_sublist (largeBlocks_pruning n)
  have hit {d p} (hd : d ∈ D) (hp : p ∈ labels) : d*p ∈ S N := by
    obtain ⟨c,b,_⟩ := (ok _ hd).child hp
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_children.mpr c,decide_eq_true (by omega)⟩,
      decide_eq_true (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨d,hd,rfl⟩,
        List.mem_map.mpr ⟨p,hp,rfl⟩⟩)⟩
  have sub : S N ⊆ W.flatten := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have sizes : ∀ t ∈ S N, 16 ≤ N/t ∧ N/t ≤ 23 := by
    intro t ht
    obtain ⟨e,he,h⟩ := List.mem_flatten.mp (sub ht)
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ((ok _ hd).child hp).2
  have rowsub : W ⊆ rows (S N) := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    exact prime_column (ok _ hd).1 (fun _ m => hit hd m)
  have mat : Matching W := by
    rw [Matching,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro d e hd he ne x hx hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hy
    obtain ⟨prp,_,le⟩ := labels_spec hp
    have dv : p ∣ e*q := eq.symm ▸ (Nat.dvd_mul_left p d)
    rcases prp.split dv with a|a
    · exact Nat.not_lt_of_ge le ((ok _ he).2.2.2.2.1 p prp.1 a)
    · have eqp := prp.eq (labels_spec hq).1 a
      subst q
      exact ne (Nat.eq_of_mul_eq_mul_right (by have := prp.1; omega) eq.symm)
  have len : W.flatten.length = D.length*4 := by
    rw [List.length_flatten]
    simp only [W,List.map_map,Function.comp_def,List.length_map]
    exact Half.const D 4
  have l := (show (children N).Nodup from Density.nodup _ _).sublist (pr N)
  have sm := l.length_le_of_subset sub
  have cost : mass S id N ≤ (S N).length + mass S best N := by
    have b : Half.sum (S N) (fun t => N/t) ≤ Half.sum (S N) (fun t => 1 + best (N/t)) :=
      Half.mono (fun t ht => by rw [Nat.add_comm]; exact short_best (sizes t ht).2)
    rw [Half.add,Half.const,Nat.mul_one] at b
    exact b
  have bound := column_score (J := List.range' 1 16) pr List.nodup_range'
    (fun t ht i hi => by
      have := List.mem_range'_1.mp hi
      have := (sizes t ht).1
      omega) mat rowsub (T := retained largeBlocks N) (List.Sublist.map _ List.filter_sublist)
      (retained_spec largeBlocks_pruning N).1
  have ll : W.length = D.length := List.length_map _
  rw [List.length_range'] at bound
  omega

theorem lifted_loss {N : Nat} {D : List Nat} (nd : D.Nodup)
    (ok : ∀ d ∈ D, Liftable N d) :
    12*D.length ≤ excess (retained largeBlocks N) := by
  exact Nat.le_trans (lifted_score nd ok) (score_bounds _).1


/-- The arithmetic condition on d implies all four closure tests, even
for composite d with repeated prime factors. -/
theorem Ready.lift {N d : Nat} (h : Ready N d) : Liftable N d := by
  obtain ⟨pd,l,u,dense,all⟩ := h
  refine ⟨pd,l,u,dense,?_,?_⟩
  · intro q b dv
    obtain ⟨p,hp,v⟩ := Representative.factor b
    exact Nat.lt_of_lt_of_le (all p hp (Nat.dvd_trans v dv)).1 (Nat.le_of_dvd (by omega) v)
  intro p hp
  obtain ⟨prime,a,_⟩ := labels_spec hp
  have pos := Nat.mul_pos pd (by omega : 0 < p)
  have := Nat.mul_le_mul_left d a
  have high : N/(d*p) < 24 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  apply ClosureFactors.inert_sealed pos
  intro q hq dv
  have r : 12377 ≤ q ∧ q%3 = 2 := by
    rcases hq.split dv with v|v
    · have := all q hq v; omega
    · rw [hq.eq prime v]
      exact ⟨a,(show ∀ p ∈ labels, p%3 = 2 by decide) p hp⟩
  have := Nat.pow_le_pow_left r.1 2
  omega

/-- Coupling among children of length at least twelve grows even
without any contribution from the free part of the partition. -/
theorem internal_growth {N k : Nat} (big : 291728*20201^(1200*k) ≤ N) :
    12*k ≤ excess (retained largeBlocks N) ∧
    12*k ≤ score (retained largeBlocks N) ∧
    48*k + (seeds N).length ≤ 4*loss best N := by
  obtain ⟨D,nd,len,ok⟩ := InertPowers.supply big
  have bound := lifted_score nd (fun d hd => (ok d hd).lift)
  have := (score_bounds (retained largeBlocks N)).1
  have := seeds_loss N
  omega

/-! ### Round 100 (Claude): the column partition.
Writing each point as `j*t` with `t` the base of its maximal part gives
column classes `C_j = j*T_{≥j}`. The cube rows are homogeneous, so the
Sidon optimum of a column equals that of its base set (`opt_dilate`), and
any cover of `[1,N]` by columns and pieces of parts bounds `best N`
(`column_split`). Together: `τ(N) ≥ Σ_{j∉B} τ(T_{≥j}) + Σ_t τ_t(B)`. -/

theorem sidon_dilate {j : Nat} (hj : 0 < j) {A : List Nat} (h : IsCubeSidon A) :
    IsCubeSidon (A.map (j * ·)) := by
  intro a ha b hb c hc d hd hab hcd e
  obtain ⟨a',ma,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b',mb,rfl⟩ := List.mem_map.mp hb
  obtain ⟨c',mc,rfl⟩ := List.mem_map.mp hc
  obtain ⟨d',md,rfl⟩ := List.mem_map.mp hd
  have hj3 : 0 < j^3 := Nat.pow_pos hj
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.mul_add,← Nat.mul_add] at e
  have e' := Nat.eq_of_mul_eq_mul_left hj3 e
  have := h a' ma b' mb c' mc d' md (Nat.le_of_mul_le_mul_left hab hj)
    (Nat.le_of_mul_le_mul_left hcd hj) e'
  exact ⟨by rw [this.1],by rw [this.2]⟩

theorem opt_dilate {j : Nat} (hj : 0 < j) (V : List Nat) :
    opt (V.map (j * ·)) = opt V := by
  apply Nat.le_antisymm
  · obtain ⟨nd,sub,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum (V.map (j * ·)))
    let A := Classical.choose (cubeSidon_maximum (V.map (j * ·)))
    have mul : ∀ x ∈ A, j * (x / j) = x := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (sub hx)
      rw [Nat.mul_div_cancel_left v hj]
    have nd' : (A.map (· / j)).Nodup := by
      refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ nd)
      intro x y hx hy ne e
      exact ne (by rw [← mul x hx,← mul y hy,e])
    have sub' : A.map (· / j) ⊆ V := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (sub hx)
      rw [Nat.mul_div_cancel_left v hj]
      exact hv
    have sid' : IsCubeSidon (A.map (· / j)) := by
      intro a ha b hb c hc d hd hab hcd e
      obtain ⟨a',ma,rfl⟩ := List.mem_map.mp ha
      obtain ⟨b',mb,rfl⟩ := List.mem_map.mp hb
      obtain ⟨c',mc,rfl⟩ := List.mem_map.mp hc
      obtain ⟨d',md,rfl⟩ := List.mem_map.mp hd
      have s := (sidon_dilate hj sid)
      have r := sid a' ma b' mb c' mc d' md
        (by rw [← mul a' ma,← mul b' mb]; exact Nat.mul_le_mul_left j hab)
        (by rw [← mul c' mc,← mul d' md]; exact Nat.mul_le_mul_left j hcd)
        (by rw [← mul a' ma,← mul b' mb,← mul c' mc,← mul d' md,Nat.mul_pow,Nat.mul_pow,
              Nat.mul_pow,Nat.mul_pow,← Nat.mul_add,← Nat.mul_add,e])
      exact ⟨by rw [r.1],by rw [r.2]⟩
    have := (Classical.choose_spec (cubeSidon_maximum V)).2.2.2 _ nd' sub' sid'
    rw [List.length_map] at this
    exact this
  · obtain ⟨nd,sub,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum V)
    let A := Classical.choose (cubeSidon_maximum V)
    have nd' : (A.map (j * ·)).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (Nat.eq_of_mul_eq_mul_left hj e)) nd)
    have sub' : A.map (j * ·) ⊆ V.map (j * ·) := List.map_subset _ sub
    have := (Classical.choose_spec (cubeSidon_maximum (V.map (j * ·)))).2.2.2 _ nd' sub'
      (sidon_dilate hj sid)
    rw [List.length_map] at this
    exact this

/-- Any cover of `[1,N]` by one list and a family of lists (e.g. column
classes and pieces of parts) bounds the optimum by the sum of optima. -/
theorem column_split {N : Nat} (V0 : List Nat) (Vs : List (List Nat))
    (cover : List.range' 1 N ⊆ V0 ++ Vs.flatten) :
    best N ≤ opt V0 + (Vs.map opt).sum :=
  Nat.le_trans (PrimeLayers.mono cover) (Children.subadditive V0 Vs)

/-- Columns given by dilated base sets: `best N ≤ opt V0 + Σ opt T_j`. -/
theorem column_dilates {N : Nat} (V0 : List Nat) (T : List (Nat × List Nat))
    (pos : ∀ p ∈ T, 0 < p.1)
    (cover : List.range' 1 N ⊆ V0 ++ (T.map fun p => p.2.map (p.1 * ·)).flatten) :
    best N ≤ opt V0 + (T.map fun p => opt p.2).sum := by
  have h := column_split V0 _ cover
  have eq : ((T.map fun p => p.2.map (p.1 * ·)).map opt) = T.map fun p => opt p.2 := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    exact opt_dilate (pos p hp) p.2
  rw [eq] at h
  exact h

/-- Crossings omitted by the test may depend on the complete local
choice. Only the number of marked points in each child is limited. -/
def maskedTest (N k t : Nat) :=
  ∀ A : List Nat, A.Nodup → A ⊆ (partition N).flatten →
    (∀ U ∈ partition N, IsCubeSidon (A.filter fun x => decide (x ∈ U))) →
    ∀ B : Nat → Bool, (∀ d ∈ children N, ((block N d).filter B).length ≤ k) →
    ∃ P, Matching P ∧ P ⊆ rows A ∧ (∀ e ∈ P, ∀ U ∈ partition N, ¬ e ⊆ U) ∧
      (∀ e ∈ P, ∀ x ∈ e, B x = false) ∧
      t ≤ (((partition N).map opt).sum - A.length) + P.length

theorem partition_subset (N : Nat) : (partition N).flatten ⊆ List.range' 1 N := by
  intro x hx
  obtain ⟨U,hU,m⟩ := List.mem_flatten.mp hx
  rcases List.mem_append.mp hU with h|h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain rfl : x = y := by simpa using m
    exact (List.mem_filter.mp hy).1
  exact (union_spec N).2.1 (List.mem_flatten.mpr ⟨U,h,m⟩)

/-- The matching cost drops by at most the column mass even if the
adversary gets to see the local choice before masking the crossings. -/
theorem mask_score (N k : Nat) :
    maskedTest N k (score (partition N) - columnMass k N) := by
  intro A nd sub good B cap
  obtain ⟨P,mat,incl,cross,b⟩ := score_test _ A nd sub good
  let D := (List.range' 1 N).filter B
  have sm : D.length ≤ columnMass k N := mask_size cap
  refine ⟨missed P D,mat.filter _,fun _ he => incl (mem_missed.mp he).1,
    fun _ he => cross _ (mem_missed.mp he).1,?_,?_⟩
  · intro e he x hx
    have a : x ∈ List.range' 1 N := by
      apply partition_subset N
      apply sub
      obtain ⟨a,ha,b,hb,c,hc,d,hd,_,rfl⟩ := mem_rows.mp (incl (mem_missed.mp he).1)
      simp at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    cases h : B x
    · rfl
    exact False.elim ((mem_missed.mp he).2 x hx (List.mem_filter.mpr ⟨a,h⟩))
  · have := Mixture.matching_split mat D
    have : Mixture.cnt D P.flatten ≤ D.length := List.length_filter_le _ _
    omega

/-- Any choice obeying just the unmarked constraints can be repaired.
This compares the relaxed optimum with the true loss, including switches
of the local maximizers, with coefficient one on the error. -/
theorem mask_loss {N k : Nat} {A : List Nat} (nd : A.Nodup)
    (sub : A ⊆ (partition N).flatten) {B : Nat → Bool}
    (cap : ∀ d ∈ children N, ((block N d).filter B).length ≤ k)
    (survives : ∀ e ∈ rows A, ∃ x ∈ e, B x = true) :
    loss best N ≤ (separate best N - A.length) + columnMass k N := by
  have s := List.Subset.trans sub (partition_subset N)
  have pay : (A.filter B).length ≤ columnMass k N := by
    refine Nat.le_trans ((nd.sublist List.filter_sublist).length_le_of_subset ?_) (mask_size cap)
    intro x hx
    have m := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨s m.1,m.2⟩
  have sid : IsCubeSidon (A.filter fun x => !B x) := by
    intro a ha b hb c hc d hd ab cd eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,hx,bx⟩ := survives _ (mem_rows.mpr ⟨a,(List.mem_filter.mp ha).1,
      b,(List.mem_filter.mp hb).1,c,(List.mem_filter.mp hc).1,d,(List.mem_filter.mp hd).1,
      ⟨ab,cd,eq,ne⟩,rfl⟩)
    have m : x ∈ A.filter fun x => !B x := by
      simp at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    have := (List.mem_filter.mp m).2
    simp [bx] at this
  have le : (A.filter fun x => !B x).length ≤ best N :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _
      (nd.sublist List.filter_sublist) (List.Subset.trans List.filter_sublist.subset s) sid
  have := MinimalCover.filter_split B A
  unfold loss
  omega

/-- For long retained children charge just the fraction v/D of each
local optimum. The mask and the list of rows can depend on A. -/
def MaskedScan (S : Nat → List Nat) (n D v w : Nat) :=
  ∃ (A : List Nat) (B : Nat → Bool) (P : List (List Nat)),
    A.Nodup ∧ A ⊆ (retained S n).flatten ∧ P ⊆ rows A ∧
    (∀ e ∈ rows A, ∃ x ∈ e, x ∈ P.flatten ∨ B x = true) ∧
    (∀ t ∈ S n, D * ((block n t).filter B).length ≤ v * best (n/t)) ∧
    D*n*((mass S best n - A.length) + 4*P.length) ≤ mass S best n*w

theorem maskedScan_bound {S : Nat → List Nat} (pr : Pruning S) {n D v w : Nat}
    (scan : MaskedScan S n D v w) :
    D*n*excess (retained S n) ≤ mass S best n*(w+n*v) := by
  obtain ⟨A,B,P,nd,sub,incl,stop,budget,pay⟩ := scan
  let L := (retained S n).flatten.filter B
  have b : D*L.length ≤ v*mass S best n := by
    unfold L retained mass
    generalize S n = T at budget ⊢
    induction T with
    | nil => simp [Half.sum]
    | cons t T ih =>
      have a := budget t (.head _)
      have c := ih (fun s hs => budget _ (.tail _ hs))
      simp only [List.map_cons,List.flatten_cons,List.filter_append,List.length_append,
        Half.sum,List.sum_cons,Nat.mul_add] at c ⊢
      omega
  have done : excess (retained S n) ≤ (mass S best n - A.length) + 4*P.length + L.length := by
    rw [← retained_capacity pr,← Nat.add_zero (_ + L.length)]
    apply scan_bound (F := []) nd sub incl
    intro e he
    obtain ⟨x,hx,h⟩ := stop e he
    refine Or.inl ⟨x,hx,h.imp_right (fun m => List.mem_filter.mpr ⟨sub ?_,m⟩)⟩
    obtain ⟨a,ha,b,hb,c,hc,d,hd,_,rfl⟩ := mem_rows.mp he
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  refine Nat.le_trans (Nat.mul_le_mul_left (D*n) done) ?_
  rw [Nat.mul_add,Nat.mul_add (mass S best n)]
  refine Nat.add_le_add pay ?_
  rw [Nat.mul_comm D,Nat.mul_assoc,Nat.mul_comm (mass S best n),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ b

/-- Missing children cost their unscaled volume. Masking inside the
retained children costs n*v after clearing denominators, even when the
sum of the retained capacities is small. -/
theorem masked_path {S : Nat → List Nat} (pr : Pruning S) {N K D : Nat}
    (w v : Nat → Nat) (scan : ∀ n, K ≤ n → n ≤ N → MaskedScan S n D (v n) (w n))
    (p : 0 < N) : D*N ≤ D*K*best N +
      total (fun n => D*missing S n + (w n + n*v n)) N := by
  apply pruned_path pr best (fun n => w n + n*v n) _ (fun n pn => (best_cap n pn).1) _ p
  intro n h l
  have sub : opt (retained S n).flatten ≤ best n := PrimeLayers.mono (retained_spec pr n).2.1
  have cost := maskedScan_bound pr (scan n h l)
  rw [excess,retained_capacity pr] at cost
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left sub _)) cost,Nat.le_refl _⟩


/-- Allow an arbitrary extra cover D and a list of reduced coordinates per
child. The cost of the lists is bounded by the local reciprocal sums.
Both D and the lists may be chosen after the entire tuple A is known. -/
theorem residual_loss {N J K : Nat} {A D : List Nat} (nd : A.Nodup)
    (sub : A ⊆ (partition N).flatten) {L : Nat → List Nat}
    (budget : ∀ t ∈ children N, J * Half.sum (L t) (fun b => N/t/b) ≤ K * (N/t))
    (hit : Covers (D ++ LocalSlope.cover N L) (rows A)) :
    J * loss best N ≤ J * ((separate best N - A.length) + D.length) + K*N := by
  have cap : opt A ≤ best N := PrimeLayers.mono (List.Subset.trans sub (partition_subset N))
  have ne : ∀ e ∈ rows A, e ≠ [] := by
    intro e he
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp he
    simp
  have del := (tau_spec ne).2 _ hit
  rw [List.length_append] at del
  have small : loss best N ≤ (separate best N - A.length) + D.length +
      (LocalSlope.cover N L).length := by
    have := opt_add_tau nd
    unfold loss
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left J small)
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (LocalSlope.cover_bound budget) _

/-- After arbitrary local switches, the matching threshold loses at
most the same budget on ignoring rows hit by the two covers. -/
theorem residual_score {N J K : Nat} {A D : List Nat} (nd : A.Nodup)
    (sub : A ⊆ (partition N).flatten)
    (good : ∀ U ∈ partition N, IsCubeSidon (A.filter fun x => decide (x ∈ U)))
    {L : Nat → List Nat}
    (budget : ∀ t ∈ children N, J * Half.sum (L t) (fun b => N/t/b) ≤ K * (N/t)) :
    ∃ P, Matching P ∧ P ⊆ rows A ∧ (∀ e ∈ P, ∀ U ∈ partition N, ¬ e ⊆ U) ∧
      (∀ e ∈ P, ∀ x ∈ e, x ∉ D ++ LocalSlope.cover N L) ∧
      J * score (partition N) ≤
        J * ((((partition N).map opt).sum - A.length) + P.length + D.length) + K*N := by
  obtain ⟨R,mat,incl,cross,b⟩ := score_test _ A nd sub good
  let V := D ++ LocalSlope.cover N L
  refine ⟨missed R V,mat.filter _,fun _ he => incl (mem_missed.mp he).1,
    fun _ he => cross _ (mem_missed.mp he).1,fun _ he => (mem_missed.mp he).2,?_⟩
  have l := Mixture.matching_split mat V
  have c : Mixture.cnt V R.flatten ≤ D.length + (LocalSlope.cover N L).length := by
    rw [← List.length_append]
    exact List.length_filter_le _ V
  have h : score (partition N) ≤ (((partition N).map opt).sum - A.length) +
      (missed R V).length + D.length + (LocalSlope.cover N L).length := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left J h)
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (LocalSlope.cover_bound budget) _

namespace FourColumns
open Half

def feasible (h : Nat) (B : List Nat) :=
  B.Nodup ∧ B ⊆ List.range' 1 h ∧ IsCubeSidon B

/-- A lower bound on the excess for four equal lengths, with every common
column forbidden. The local choices can all change simultaneously. -/
def Forces (h z : Nat) :=
  ∀ A B C D, feasible h A → feasible h B → feasible h C → feasible h D →
    (∀ i ∈ A, i ∈ B → i ∈ C → i ∈ D → False) →
    A.length + B.length + C.length + D.length + z ≤ 4 * best h

private theorem bounded (h : Nat) : ∃ q, ∀ z, Forces h z → z ≤ q := by
  have empty : feasible h [] := by simp [feasible,IsCubeSidon]
  refine ⟨4*best h,fun z hz => ?_⟩
  simpa using hz [] [] [] [] empty empty empty empty (by simp)

private theorem largest (h : Nat) :
    ∃ q, (∀ z, Forces h z → z ≤ q) ∧ ∀ u, (∀ z, Forces h z → z ≤ u) → q ≤ u :=
  Divisors.least (bounded h)

def gap (h : Nat) := Classical.choose (largest h)

theorem gap_spec (h : Nat) : Forces h (gap h) ∧ ∀ z, Forces h z → z ≤ gap h := by
  have m := Classical.choose_spec (largest h)
  change (∀ z, Forces h z → z ≤ gap h) ∧
    ∀ u, (∀ z, Forces h z → z ≤ u) → gap h ≤ u at m
  refine ⟨?_,m.1⟩
  by_cases zero : gap h = 0
  · rw [zero]
    have bound (X) (p : feasible h X) : X.length ≤ best h :=
      (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 X p.1 p.2.1 p.2.2
    intro A B C D a b c d _
    have := bound A a
    have := bound B b
    have := bound C c
    have := bound D d
    omega
  apply Classical.byContradiction
  intro no
  have l := m.2 (gap h - 1) (by
    intro z hz
    have := m.1 z hz
    have n : z ≠ gap h := fun e => no (e ▸ hz)
    omega)
  omega

private theorem filter_split (p : Nat → Bool) (A : List Nat) :
    (A.filter p).length + (A.filter fun i => !p i).length = A.length := by
  induction A with
  | nil => simp
  | cons x A ih => by_cases hx : p x <;> simp [hx] <;> omega

/-- **Upper certificate for the four-column gap.** Four maximum feasible
lists cap `gap h` by the size of their common part: deleting that part
from one of them already empties the fourfold intersection, and costs
exactly its size. In particular four maximum lists with empty common
part prove `gap h = 0`, which makes every charge proportional to
`gap h` (R109 (424), R119 (445), (451)) vacuous at that length. -/
theorem gap_le_common {h : Nat} {A B C D : List Nat}
    (fa : feasible h A) (fb : feasible h B) (fc : feasible h C)
    (fd : feasible h D) (la : A.length = best h) (lb : B.length = best h)
    (lc : C.length = best h) (ld : D.length = best h) :
    gap h ≤ (A.filter fun i => decide (i ∈ B ∧ i ∈ C ∧ i ∈ D)).length := by
  have fa' : feasible h (A.filter fun i => !decide (i ∈ B ∧ i ∈ C ∧ i ∈ D)) :=
    ⟨List.Nodup.sublist List.filter_sublist fa.1,
      List.Subset.trans List.filter_sublist.subset fa.2.1,
      fa.2.2.subset List.filter_sublist.subset⟩
  have none : ∀ i ∈ (A.filter fun i => !decide (i ∈ B ∧ i ∈ C ∧ i ∈ D)),
      i ∈ B → i ∈ C → i ∈ D → False := by
    intro i hi hb hc hd
    have e := (List.mem_filter.mp hi).2
    simp [hb,hc,hd] at e
  have key := (gap_spec h).1 _ B C D fa' fb fc fd none
  have := filter_split (fun i => decide (i ∈ B ∧ i ∈ C ∧ i ∈ D)) A
  omega

/-- The same instance with an empty common part. -/
theorem gap_eq_zero_of_empty_core {h : Nat} {A B C D : List Nat}
    (fa : feasible h A) (fb : feasible h B) (fc : feasible h C)
    (fd : feasible h D) (la : A.length = best h) (lb : B.length = best h)
    (lc : C.length = best h) (ld : D.length = best h)
    (none : ∀ i ∈ A, i ∈ B → i ∈ C → i ∈ D → False) : gap h = 0 := by
  have key := (gap_spec h).1 A B C D fa fb fc fd none
  omega

private theorem count_len {h : Nat} {X : List Nat} (f : feasible h X) :
    Half.sum (List.range' 1 h) (fun x => if x ∈ X then 1 else 0) = X.length := by
  have perm : X.Perm ((List.range' 1 h).filter fun t => decide (t ∈ X)) := by
    refine (List.perm_ext_iff_of_nodup f.1
      (List.Nodup.sublist List.filter_sublist List.nodup_range')).mpr ?_
    intro t
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun ht => ⟨f.2.1 ht,ht⟩,fun ht => ht.2⟩
  rw [← Half.filter_sum (List.range' 1 h) (fun x => x ∈ X) (fun _ => 1),
    Half.const,← perm.length_eq]
  omega

/-- Every point lies outside one of the four lists, so their total size is
at most `3h`. -/
theorem three_cover {h : Nat} {A B C D : List Nat}
    (fa : feasible h A) (fb : feasible h B) (fc : feasible h C)
    (fd : feasible h D) (none : ∀ i ∈ A, i ∈ B → i ∈ C → i ∈ D → False) :
    A.length + B.length + C.length + D.length ≤ 3*h := by
  have key : Half.sum (List.range' 1 h) (fun x =>
      ((if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0)) +
      ((if x ∈ C then 1 else 0) + (if x ∈ D then 1 else 0))) ≤
      Half.sum (List.range' 1 h) (fun _ => 3) := by
    refine Half.mono ?_
    intro x _
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hc : x ∈ C <;>
      by_cases hd : x ∈ D <;> simp [ha,hb,hc,hd]
    exact none x ha hb hc hd
  rw [Half.const,List.length_range',Half.add,Half.add,Half.add,
    count_len fa,count_len fb,count_len fc,count_len fd] at key
  omega

/-- **Lower certificate.** `gap h ≥ 4 f(h) − 3h`: the four-column gap is
forced as soon as the maximum cube-Sidon prefix list exceeds three
quarters of the prefix. Conversely, once `4 f(h) ≤ 3h` this bound is
empty and only the rainbow deficiency can keep `gap h` positive. -/
theorem gap_ge_four_best {h : Nat} : 4 * best h ≤ 3*h + gap h := by
  have bound (X) (p : feasible h X) : X.length ≤ best h :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 X p.1 p.2.1 p.2.2
  have f : Forces h (4 * best h - 3*h) := by
    intro A B C D fa fb fc fd none
    have := three_cover fa fb fc fd none
    have := bound A fa
    have := bound B fb
    have := bound C fc
    have := bound D fd
    omega
  have := (gap_spec h).2 _ f
  omega

def sectionAt (A : List Nat) (t h : Nat) :=
  (List.range' 1 h).filter fun i => decide (t*i ∈ A)

private theorem section_ok {A : List Nat} (sid : IsCubeSidon A) {t : Nat}
    (pt : 0 < t) (h : Nat) : feasible h (sectionAt A t h) := by
  refine ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',
    List.filter_sublist.subset,?_⟩
  have m {i} (hi : i ∈ sectionAt A t h) : t*i ∈ A :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  intro a ha b hb c hc d hd ab cd e
  have k := sid _ (m ha) _ (m hb) _ (m hc) _ (m hd) (Nat.mul_le_mul_left _ ab)
    (Nat.mul_le_mul_left _ cd) (by simp only [Nat.mul_pow,← Nat.mul_add,e])
  exact ⟨Nat.eq_of_mul_eq_mul_left pt k.1,Nat.eq_of_mul_eq_mul_left pt k.2⟩

def shortfall (A : List Nat) (N t : Nat) :=
  best (N/t) - (sectionAt A t (N/t)).length

/-- Cost of extending the optimum from h to m, measured in deletions.
For m ≥ h this is τ(m) - τ(h). -/
def overhang (h m : Nat) := m - h + best h - best m

theorem overhang_le {h m : Nat} (lo : h ≤ m) : overhang h m ≤ m-h := by
  have b : best h ≤ best m := PrimeLayers.mono (by
    intro i hi
    have := List.mem_range'_1.mp hi
    exact List.mem_range'_1.mpr (by omega))
  unfold overhang
  omega

theorem truncate_cost (A : List Nat) {N t h : Nat} (lo : h ≤ N/t) :
    best h ≤ (sectionAt A t h).length + shortfall A N t + overhang h (N/t) := by
  have len : (sectionAt A t (N/t)).length ≤ (sectionAt A t h).length + (N/t-h) := by
    have r : List.range' 1 (N/t) =
        List.range' 1 h ++ List.range' (1+1*h) (N/t-h) := by
      rw [List.range'_append,Nat.add_sub_of_le lo]
    unfold sectionAt
    rw [r,List.filter_append,List.length_append]
    exact Nat.add_le_add_left (Nat.le_trans (List.length_filter_le _ _)
      (Nat.le_of_eq (List.length_range' ..))) _
  unfold shortfall overhang
  omega

/-- Truncating a longer part costs at most its overhang. -/
theorem truncate (A : List Nat) {N t h w : Nat} (lo : h ≤ N/t) (hi : N/t ≤ h+w) :
    best h ≤ (sectionAt A t h).length + shortfall A N t + w := by
  exact Nat.le_trans (truncate_cost A lo)
    (Nat.add_le_add_left (Nat.le_trans (overhang_le lo) (by omega : N/t-h ≤ w)) _)

/-- Homogeneity across arbitrary positive scales. Only the increases
of the four deletion minima need to be subtracted. -/
theorem group_cost {A V : List Nat} (pos : ∀ t ∈ V, 0 < t) (sid : IsCubeSidon A)
    {N h : Nat} {e : List Nat} (row : e ∈ rows V) (lo : ∀ t ∈ e, h ≤ N/t) :
    gap h - sum e (fun t => overhang h (N/t)) ≤ sum e (shortfall A N) := by
  obtain ⟨a,ma,b,mb,c,mc,d,md,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp row
  have ok {t} (ht : t ∈ V) := section_ok sid (pos t ht) h
  have col := (gap_spec h).1 _ _ _ _ (ok ma) (ok mb) (ok mc) (ok md) (by
    intro i ha hb hc hd
    have p := (List.mem_range'_1.mp (List.mem_filter.mp ha).1).1
    have m {t} (hi : i ∈ sectionAt A t h) : t*i ∈ A :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    have s := sid _ (m ha) _ (m hb) _ (m hc) _ (m hd)
      (Nat.mul_le_mul_right _ ab) (Nat.mul_le_mul_right _ cd)
      (by simp only [Nat.mul_pow,← Nat.add_mul,eq])
    exact ne ⟨Nat.eq_of_mul_eq_mul_right p s.1,Nat.eq_of_mul_eq_mul_right p s.2⟩)
  have pay {t} (ht : t ∈ [a,b,c,d]) := truncate_cost A (lo t ht)
  have pa := pay (t := a) (by simp)
  have pb := pay (t := b) (by simp)
  have pc := pay (t := c) (by simp)
  have pd := pay (t := d) (by simp)
  simp only [sum,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  omega

/-- The weaker width bound requires no knowledge of deletion minima. -/
theorem group_on {A V : List Nat} (pos : ∀ t ∈ V, 0 < t) (sid : IsCubeSidon A) {N h w : Nat} {e : List Nat}
    (row : e ∈ rows V)
    (band : ∀ t ∈ e, h ≤ N/t ∧ N/t ≤ h+w) :
    gap h - 4*w ≤ sum e (shortfall A N) := by
  have m := group_cost pos sid row (fun t ht => (band t ht).1)
  have s := Half.mono (g := fun _ => w) (fun t ht => Nat.le_trans (overhang_le (band t ht).1)
    (show N/t-h ≤ w by have := (band t ht).2; omega))
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp row
  rw [Half.const] at s
  change _ ≤ 4*w at s
  exact Nat.le_trans (Nat.sub_le_sub_left s _) m

/-- Restricting any ambient Sidon choice to the four children kills
each common column by homogeneity. -/
theorem group {A : List Nat} (sid : IsCubeSidon A) {N h w : Nat} {e : List Nat}
    (row : e ∈ rows (children N))
    (band : ∀ t ∈ e, h ≤ N/t ∧ N/t ≤ h+w) :
    gap h - 4*w ≤ sum e (shortfall A N) := by
  exact group_on (fun _ ht => (mem_children.mp ht).1.pos) sid row band

private theorem sum_subset {L M : List Nat} (nd : L.Nodup) (nm : M.Nodup)
    (sub : L ⊆ M) (f : Nat → Nat) : sum L f ≤ sum M f := by
  let V := M.filter fun x => decide (x ∈ L)
  have perm : L.Perm V := List.perm_ext_iff_of_nodup nd (nm.sublist List.filter_sublist) |>.mpr
    (by intro x; simp; exact fun a => sub a)
  rw [sum,(perm.map f).sum_nat]
  have sl : V.Sublist M := List.filter_sublist
  clear perm sub nd nm
  clear_value V
  unfold sum
  induction sl with
  | slnil => simp
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega

private theorem sum_flat (E : List (List Nat)) (f : Nat → Nat) :
    sum E (fun e => sum e f) = sum E.flatten f := by
  induction E with
  | nil => simp [sum]
  | cons e E ih =>
    simp only [sum,List.map_cons,List.sum_cons,List.flatten_cons,List.map_append,List.sum_append] at *
    omega

/-- The sum of child shortfalls may exceed the current shortfall
by at most the local loss. This works at non-optimal restrictions. -/
theorem shortfall_step {N : Nat} {A : List Nat} (spec : feasible N A) :
    sum (children N) (shortfall A N) ≤ best N - A.length + loss best N := by
  let U := (blocks N).flatten
  let R := (List.range' 1 N).filter fun x => decide (x ∉ U)
  let f := fun t => (sectionAt A t (N/t)).length
  have s : A ⊆ R ++ U.filter (fun x => decide (x ∈ A)) := by
    intro x hx
    by_cases m : x ∈ U
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨m,decide_eq_true hx⟩))
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨spec.2.1 hx,decide_eq_true m⟩))
  have size := spec.1.length_le_of_subset s
  rw [List.length_append] at size
  have count : (U.filter fun x => decide (x ∈ A)).length = sum (children N) f := by
    unfold U blocks
    generalize children N = C
    induction C with
    | nil => simp [sum]
    | cons t C ih =>
      rw [List.map_cons,List.flatten_cons,List.filter_append,List.length_append,ih]
      simp only [sum,List.map_cons,List.sum_cons,block,List.filter_map,List.length_map,f,
        sectionAt,Function.comp_def]
  have cost : sum (children N) (shortfall A N) + sum (children N) f = subtotal best N := by
    rw [← Half.add]
    apply congr_sum
    intro t ht
    have p := section_ok spec.2.2 (mem_children.mp ht).1.pos (N/t)
    have b : f t ≤ best (N/t) :=
      (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _ p.1 p.2.1 p.2.2
    exact Nat.sub_add_cancel b
  have base : R.length + subtotal best N = separate best N := by
    have p := parts_length N
    rw [parts,List.length_append,pick_len] at p
    exact p
  rw [count] at size
  unfold loss
  omega

/-- Child shortfalls at a global optimum are jointly paid from Δ. -/
theorem total_shortfall (N : Nat) :
    sum (children N) (shortfall (bestSet N) N) ≤ loss best N := by
  have m := Classical.choose_spec (cubeSidon_maximum (List.range' 1 N))
  have p := shortfall_step (N := N) (A := bestSet N) ⟨m.1,m.2.1,m.2.2.1⟩
  rw [show (bestSet N).length = best N from rfl, Nat.sub_self, Nat.zero_add] at p
  exact p

/-- Any number of disjoint groups, with a different target length and
width at each group. All local maximizers may be reoptimized. -/
theorem packed {N : Nat} {E : List (List Nat)} (nd : E.flatten.Nodup)
    (sub : E ⊆ rows (children N)) (h w : List Nat → Nat)
    (band : ∀ e ∈ E, ∀ t ∈ e, h e ≤ N/t ∧ N/t ≤ h e + w e) :
    sum E (fun e => gap (h e) - 4*w e) ≤ loss best N := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  have s : E.flatten ⊆ children N := by
    intro t ht
    obtain ⟨e,he,m⟩ := List.mem_flatten.mp ht
    obtain ⟨a,ma,b,mb,c,mc,d,md,_,rfl⟩ := mem_rows.mp (sub he)
    simp at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  apply Nat.le_trans (Half.mono (g := fun e => sum e (shortfall (bestSet N) N))
    (fun e he => group sid (sub he) (band e he)))
  rw [sum_flat]
  exact Nat.le_trans (sum_subset nd (Density.nodup _ _) s _) (total_shortfall N)

/-! R106 (Claude). Two-sided elementary bounds on the four-part excess.
The lower bound `4 f(h) - 3 h ≤ G(h)` explains the R100 table for small h:
it is exact at h = 12, 24 and positive whenever f(h) > 3h/4. -/

private theorem four_filter (L A B C D : List Nat)
    (no : ∀ i ∈ L, i ∈ A → i ∈ B → i ∈ C → i ∈ D → False) :
    (L.filter (· ∈ A)).length + (L.filter (· ∈ B)).length +
      (L.filter (· ∈ C)).length + (L.filter (· ∈ D)).length ≤ 3 * L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih := ih (fun i hi => no i (List.mem_cons_of_mem _ hi))
    have hx := no x (List.mem_cons_self ..)
    simp only [List.filter_cons, List.length_cons]
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> by_cases c : x ∈ C <;>
      by_cases d : x ∈ D <;> simp_all <;> omega

private theorem len_le_filter {A L : List Nat} (nd : A.Nodup) (s : A ⊆ L) :
    A.length ≤ (L.filter (· ∈ A)).length :=
  nd.length_le_of_subset (fun x hx => List.mem_filter.mpr ⟨s hx, by simpa using hx⟩)

/-- Four subsets of `[1,h]` with empty fourfold intersection have total
size at most `3h` (no Sidon property needed). -/
theorem three_cap {h : Nat} {A B C D : List Nat} (a : feasible h A) (b : feasible h B)
    (c : feasible h C) (d : feasible h D)
    (no : ∀ i ∈ A, i ∈ B → i ∈ C → i ∈ D → False) :
    A.length + B.length + C.length + D.length ≤ 3 * h := by
  have k := four_filter (List.range' 1 h) A B C D (fun i _ => no i)
  have := len_le_filter a.1 a.2.1
  have := len_le_filter b.1 b.2.1
  have := len_le_filter c.1 c.2.1
  have := len_le_filter d.1 d.2.1
  simp only [List.length_range'] at k
  omega

/-- `G(h) ≥ 4 f(h) - 3h`. -/
theorem gap_lower (h : Nat) : 4 * best h ≤ 3 * h + gap h := by
  have F : Forces h (4 * best h - 3 * h) := by
    intro A B C D a b c d no
    have bound (X) (p : feasible h X) : X.length ≤ best h :=
      (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 X p.1 p.2.1 p.2.2
    have := bound A a
    have := bound B b
    have := bound C c
    have := bound D d
    have := three_cap a b c d no
    omega
  have := (gap_spec h).2 _ F
  omega

/-- `G(h) ≤ f(h)`: three maxima and the empty set. -/
theorem gap_le_best (h : Nat) : gap h ≤ best h := by
  have spec := Classical.choose_spec (cubeSidon_maximum (List.range' 1 h))
  have m : feasible h (bestSet h) := ⟨spec.1, spec.2.1, spec.2.2.1⟩
  have e : feasible h [] := by simp [feasible, IsCubeSidon]
  have k := (gap_spec h).1 _ _ _ _ m m m e (by simp)
  have l : (bestSet h).length = best h := rfl
  simp only [List.length_nil] at k
  omega

/-- Below the first taxicab collision the excess is the whole length:
if `best h = h` then `G(h) = h`. -/
theorem gap_full {h : Nat} (full : best h = h) : gap h = h := by
  have := gap_lower h
  have := gap_le_best h
  omega

/-- A common set of tested columns F. Count the choices on its complement
at full Sidon capacity, regardless of how the deletions on F are assigned. -/
theorem gap_away (h : Nat) (F : List Nat) :
    4 * best h ≤ 3 * F.length +
      4 * opt ((List.range' 1 h).filter (· ∉ F)) + gap h := by
  let V := (List.range' 1 h).filter (· ∉ F)
  have bound {A} (a : feasible h A) :
      A.length ≤ (F.filter (· ∈ A)).length + opt V := by
    let B := A.filter (· ∉ F)
    have s : B ⊆ V := by
      intro x hx
      obtain ⟨m,r⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨a.2.1 m,r⟩
    have u : B.length ≤ opt V := (Classical.choose_spec (cubeSidon_maximum V)).2.2.2 B
      (a.1.sublist List.filter_sublist) s (a.2.2.subset List.filter_sublist.subset)
    have t : A ⊆ F.filter (· ∈ A) ++ B := by
      intro x hx
      by_cases m : x ∈ F
      · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨m,by simpa using hx⟩))
      exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hx,by simpa using m⟩))
    have := a.1.length_le_of_subset t
    rw [List.length_append] at this
    omega
  by_cases k : 4 * best h ≤ 3 * F.length + 4 * opt V
  · exact Nat.le_trans k (Nat.le_add_right _ _)
  have l : Forces h (4 * best h - (3 * F.length + 4 * opt V)) := by
    intro A B C D a b c d no
    have := four_filter F A B C D (fun i _ => no i)
    have := bound a
    have := bound b
    have := bound c
    have := bound d
    omega
  have := (gap_spec h).2 _ l
  change 4 * best h ≤ 3 * F.length + 4 * opt V + gap h
  omega

/-- R106's free vertices can all be inserted at once. -/
theorem gap_free {h : Nat} {F : List Nat} (nd : F.Nodup) (sub : F ⊆ List.range' 1 h)
    (free : ∀ e ∈ rows (List.range' 1 h), ∀ x ∈ e, x ∉ F) :
    F.length ≤ gap h := by
  let V := (List.range' 1 h).filter (· ∉ F)
  let A := Classical.choose (cubeSidon_maximum V)
  have m := Classical.choose_spec (cubeSidon_maximum V)
  have n : (F ++ A).Nodup := by
    refine List.nodup_append.mpr ⟨nd,m.1,?_⟩
    rintro x hx _ hy rfl
    exact of_decide_eq_true (List.mem_filter.mp (m.2.1 hy)).2 hx
  have r : F ++ A ⊆ List.range' 1 h :=
    List.append_subset.mpr ⟨sub,List.Subset.trans m.2.1 List.filter_sublist.subset⟩
  have sid : IsCubeSidon (F ++ A) := by
    intro a ha b hb c hc d hd ab cd eq
    apply Classical.byContradiction
    intro bad
    have f := free [a,b,c,d] (mem_rows.mpr ⟨a,r ha,b,r hb,c,r hc,d,r hd,⟨ab,cd,eq,bad⟩,rfl⟩)
    have g {x} (hx : x ∈ F ++ A) (hy : x ∈ [a,b,c,d]) : x ∈ A :=
      (List.mem_append.mp hx).resolve_left (f _ hy)
    exact bad (m.2.2.1 a (g ha (by simp)) b (g hb (by simp))
      c (g hc (by simp)) d (g hd (by simp)) ab cd eq)
  have b : (F ++ A).length ≤ best h :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _ n r sid
  rw [List.length_append] at b
  change F.length + opt V ≤ best h at b
  have l : 4 * best h ≤ 3 * F.length + 4 * opt V + gap h := gap_away h F
  omega

/-- All four lengths at most 23. The single internal deletion at each
scale pays for at most four of the common columns. -/
theorem short_group {A V : List Nat} (pos : ∀ t ∈ V, 0 < t) (sid : IsCubeSidon A)
    {N h : Nat} {e : List Nat} (row : e ∈ rows V) (band : ∀ t ∈ e, h ≤ N/t ∧ N/t ≤ 23) :
    h - 4 ≤ sum e (shortfall A N) := by
  have s := group_cost pos sid row (fun t ht => (band t ht).1)
  have m {t} (ht : t ∈ e) : overhang h (N/t) + h ≤ best h + 1 := by
    have a := band t ht
    have := short_best a.2
    have := short_best (Nat.le_trans a.1 a.2)
    unfold overhang
    omega
  obtain ⟨a,_,b,_,c,_,d,_,_,rfl⟩ := mem_rows.mp row
  have ma := m (t := a) (by simp)
  have mb := m (t := b) (by simp)
  have mc := m (t := c) (by simp)
  have md := m (t := d) (by simp)
  have gl : 4 * best h ≤ 3 * h + gap h := gap_lower h
  simp only [sum,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at s ⊢
  omega

/-! Round 107. A band of arbitrary nodes instead of direct children. -/

theorem section_section (A : List Nat) (N t d : Nat) (pd : 0 < d) :
    sectionAt (sectionAt A t (N/t)) d (N/t/d) = sectionAt A (t*d) (N/(t*d)) := by
  rw [← Nat.div_div_eq_div_mul]
  unfold sectionAt
  apply List.filter_congr
  intro i hi
  obtain ⟨p,b⟩ := List.mem_range'_1.mp hi
  have r : d*i ∈ List.range' 1 (N/t) := by
    have := (Nat.le_div_iff_mul_le pd).mp (show i ≤ N/t/d by omega)
    rw [Nat.mul_comm]
    exact List.mem_range'_1.mpr ⟨Nat.mul_pos p pd,by omega⟩
  simp [List.mem_filter,r,Nat.mul_assoc]

/-- At the global optimum, the shortfall across *all* nodes in [H,H²]
can be charged to losses strictly above the band. -/
theorem band_shortfall {N : Nat} (p : 0 < N) (H : Nat) :
    sum (scales N) (fun t => if H ≤ N/t ∧ N/t ≤ H^2 then
      shortfall (bestSet N) N t else 0) ≤ total (above (H^2) (loss best)) N := by
  let A := bestSet N
  have m := Classical.choose_spec (cubeSidon_maximum (List.range' 1 N))
  have step (t) (ht : t ∈ scales N) :
      sum (children (N/t)) (fun d => shortfall A N (t*d)) ≤
        shortfall A N t + loss best (N/t) := by
    have s := shortfall_step (section_ok (A := A) m.2.2.1 (mem_scales.mp ht).pos (N/t))
    refine Nat.le_trans (Nat.le_of_eq (congr_sum ?_)) s
    intro d hd
    unfold shortfall
    rw [section_section _ _ _ _ (mem_children.mp hd).1.pos,Nat.div_div_eq_div_mul]
  have z : shortfall A N 1 = 0 := by
    have r : A.length ≤ (sectionAt A 1 N).length := by
      exact m.1.length_le_of_subset (fun x hx =>
        List.mem_filter.mpr ⟨m.2.1 hx,by simpa using (show x ∈ A from hx)⟩)
    change best N ≤ _ at r
    unfold shortfall
    rw [Nat.div_one]
    exact Nat.sub_eq_zero_of_le r
  have b := band_charge (H := H) p (shortfall A N) (loss best) step
  rw [z,Nat.zero_add] at b
  exact b

/-- Aggregate any valid row prices across the cut. The internal
restrictions of an ambient optimum need not be local optima. -/
theorem pack_prices {N H : Nat} (p : 0 < N) {E : List (List Nat)} (nd : E.flatten.Nodup)
    (sub : E ⊆ rows (scales N)) (price : List Nat → Nat)
    (pay : ∀ e ∈ E, price e ≤ sum e (shortfall (bestSet N) N))
    (sizes : ∀ t ∈ E.flatten, H ≤ N/t ∧ N/t ≤ H^2) :
    sum E price ≤ total (above (H^2) (loss best)) N := by
  have s : E.flatten ⊆ scales N := by
    intro t ht
    obtain ⟨e,he,m⟩ := List.mem_flatten.mp ht
    obtain ⟨a,ma,b,mb,c,mc,d,md,_,rfl⟩ := mem_rows.mp (sub he)
    simp at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  apply Nat.le_trans (Half.mono pay)
  rw [sum_flat]
  apply Nat.le_trans _ (band_shortfall p H)
  refine Nat.le_trans ?_ (sum_subset nd (Density.nodup _ _) s _)
  apply Half.mono
  intro t ht
  simp [sizes t ht]

/-- The exact correction for unequal lengths. -/
theorem packed_cost {N H : Nat} (p : 0 < N) {E : List (List Nat)} (nd : E.flatten.Nodup)
    (sub : E ⊆ rows (scales N)) (h : List Nat → Nat)
    (lo : ∀ e ∈ E, ∀ t ∈ e, h e ≤ N/t)
    (sizes : ∀ t ∈ E.flatten, H ≤ N/t ∧ N/t ≤ H^2) :
    sum E (fun e => gap (h e) - sum e (fun t => overhang (h e) (N/t))) ≤
      total (above (H^2) (loss best)) N := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  exact pack_prices p nd sub _ (fun e he =>
    group_cost (fun _ ht => (mem_scales.mp ht).pos) sid (sub he) (lo e he)) sizes

/-- Different lengths and widths per scale row are permitted. All scale
nodes in a group need only lie in the same band, at arbitrary depths. -/
theorem packed_band {N H : Nat} (p : 0 < N) {E : List (List Nat)} (nd : E.flatten.Nodup)
    (sub : E ⊆ rows (scales N)) (h w : List Nat → Nat)
    (band : ∀ e ∈ E, ∀ t ∈ e, h e ≤ N/t ∧ N/t ≤ h e + w e)
    (sizes : ∀ t ∈ E.flatten, H ≤ N/t ∧ N/t ≤ H^2) :
    sum E (fun e => gap (h e) - 4*w e) ≤ total (above (H^2) (loss best)) N := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  exact pack_prices p nd sub _ (fun e he =>
    group_on (fun _ ht => (mem_scales.mp ht).pos) sid (sub he) (band e he)) sizes


/-! Round 108. An exact certificate for the four-column gap. A rainbow
4-colouring of the collision rows attains `J = 3h`, so `G(h) = 4 f(h) - 3h`
exactly. Together with `gap_lower` this pins the gap at every length that
admits such a colouring. -/

private def unCol (c : Nat → Nat) (i : Nat) (L : List Nat) :=
  L.filter fun x => !decide (c x = i)

private theorem mem_unCol {c : Nat → Nat} {i x : Nat} {L : List Nat} :
    x ∈ unCol c i L ↔ x ∈ L ∧ c x ≠ i := by
  simp [unCol]

private theorem colour_count (c : Nat → Nat) :
    ∀ L : List Nat, (∀ x ∈ L, c x < 4) →
      (unCol c 0 L).length + (unCol c 1 L).length +
        (unCol c 2 L).length + (unCol c 3 L).length = 3 * L.length := by
  intro L
  induction L with
  | nil => simp [unCol]
  | cons x L ih =>
    intro col
    have ih := ih (fun i hi => col i (List.mem_cons_of_mem _ hi))
    have hx : c x = 0 ∨ c x = 1 ∨ c x = 2 ∨ c x = 3 := by
      have := col x (List.mem_cons_self ..)
      omega
    simp only [unCol] at ih ⊢
    simp only [List.filter_cons, List.length_cons]
    rcases hx with h | h | h | h <;> simp [h] <;> omega

/-- A colouring of `[1,h]` in four colours making every collision row rainbow
certifies `J(h) ≥ 3h`, i.e. an upper bound on the gap. -/
theorem gap_rainbow {h : Nat} (c : Nat → Nat)
    (col : ∀ x ∈ List.range' 1 h, c x < 4)
    (rain : ∀ e ∈ rows (List.range' 1 h), ∀ i, i < 4 → ∃ x ∈ e, c x = i) :
    gap h + 3 * h ≤ 4 * best h := by
  let A : Nat → List Nat := fun i => unCol c i (List.range' 1 h)
  have mem {i x : Nat} (hx : x ∈ A i) : x ∈ List.range' 1 h ∧ c x ≠ i := mem_unCol.mp hx
  have feas (i : Nat) (hi : i < 4) : feasible h (A i) := by
    refine ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',
      List.filter_sublist.subset, ?_⟩
    intro a ha b hb u hu d hd ab cd eq
    apply Classical.byContradiction
    intro bad
    obtain ⟨x, hx, hcx⟩ := rain [a, b, u, d] (mem_rows.mpr
      ⟨a, (mem ha).1, b, (mem hb).1, u, (mem hu).1, d, (mem hd).1, ⟨ab, cd, eq, bad⟩, rfl⟩) i hi
    have hmem : x ∈ A i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    exact (mem hmem).2 hcx
  have no : ∀ i ∈ A 0, i ∈ A 1 → i ∈ A 2 → i ∈ A 3 → False := by
    intro x h0 h1 h2 h3
    have := col x (mem h0).1
    have := (mem h0).2
    have := (mem h1).2
    have := (mem h2).2
    have := (mem h3).2
    omega
  have tot := (gap_spec h).1 (A 0) (A 1) (A 2) (A 3) (feas 0 (by omega))
    (feas 1 (by omega)) (feas 2 (by omega)) (feas 3 (by omega)) no
  have count := colour_count c (List.range' 1 h) col
  rw [List.length_range'] at count
  change (A 0).length + (A 1).length + (A 2).length + (A 3).length = 3 * h at count
  omega

/-- At such a length the gap is exactly `4 f(h) - 3h`, i.e. `h - 4 τ(h)`. -/
theorem gap_rainbow_eq {h : Nat} (c : Nat → Nat)
    (col : ∀ x ∈ List.range' 1 h, c x < 4)
    (rain : ∀ e ∈ rows (List.range' 1 h), ∀ i, i < 4 → ∃ x ∈ e, c x = i) :
    gap h + 3 * h = 4 * best h := by
  have := gap_rainbow c col rain
  have := gap_lower h
  omega

/-! The exact gap at the lengths 12..23 used by the R107 band charge.
`rows_23` is the full collision list of `[1,23]`, `col23` a rainbow
4-colouring of it, so `gap h = h - 4` there, matching the census. -/

private theorem rows_mono {V W : List Nat} (sub : V ⊆ W) {e : List Nat}
    (he : e ∈ rows V) : e ∈ rows W := by
  obtain ⟨a,ha,b,hb,u,hu,d,hd,bad,rfl⟩ := mem_rows.mp he
  exact mem_rows.mpr ⟨a,sub ha,b,sub hb,u,sub hu,d,sub hd,bad,rfl⟩

private def col23 (x : Nat) : Nat :=
  if x = 9 then 2 else if x = 10 then 3 else if x = 12 then 1
  else if x = 15 then 1 else if x = 16 then 3 else 0

private theorem col23_lt (x : Nat) : col23 x < 4 := by
  unfold col23
  repeat' split
  all_goals omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
private theorem rows_23 : rows (List.range' 1 23) =
    [[1,12,9,10],[2,16,9,15],[9,10,1,12],[9,15,2,16]] := by decide

private theorem rainbow_short {h : Nat} (hi : h ≤ 23) :
    ∀ e ∈ rows (List.range' 1 h), ∀ i, i < 4 → ∃ x ∈ e, col23 x = i := by
  intro e he i hi4
  have sub : List.range' 1 h ⊆ List.range' 1 23 := by
    intro x hx
    obtain ⟨p,b⟩ := List.mem_range'_1.mp hx
    exact List.mem_range'_1.mpr ⟨p, by omega⟩
  have m := rows_mono sub he
  rw [rows_23] at m
  have k : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl|rfl <;> decide

private theorem miss_lt {h x : Nat} {A : List Nat} (nd : A.Nodup)
    (sub : A ⊆ List.range' 1 h) (hx : x ∈ List.range' 1 h) (no : x ∉ A) :
    A.length < h := by
  have n : (x :: A).Nodup := List.nodup_cons.mpr ⟨no, nd⟩
  have l := n.length_le_of_subset (fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact sub hy)
  rw [List.length_cons, List.length_range'] at l
  omega

/-- From length 12 on the full interval is not cube-Sidon: `1729` forces a
deletion, so `best h < h`. -/
theorem best_lt {h : Nat} (lo : 12 ≤ h) : best h < h := by
  obtain ⟨nd,sub,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum (List.range' 1 h))
  have mem (x : Nat) (p : 0 < x) (b : x ≤ h) : x ∈ List.range' 1 h :=
    List.mem_range'_1.mpr ⟨p,by omega⟩
  have key : ∃ x ∈ List.range' 1 h, x ∉ Classical.choose (cubeSidon_maximum (List.range' 1 h)) := by
    by_cases h1 : (1:Nat) ∈ Classical.choose (cubeSidon_maximum (List.range' 1 h))
    · by_cases h9 : (9:Nat) ∈ Classical.choose (cubeSidon_maximum (List.range' 1 h))
      · by_cases h10 : (10:Nat) ∈ Classical.choose (cubeSidon_maximum (List.range' 1 h))
        · by_cases h12 : (12:Nat) ∈ Classical.choose (cubeSidon_maximum (List.range' 1 h))
          · exact absurd (sid 1 h1 12 h12 9 h9 10 h10 (by omega) (by omega) (by decide))
              (by decide)
          · exact ⟨12, mem 12 (by omega) lo, h12⟩
        · exact ⟨10, mem 10 (by omega) (by omega), h10⟩
      · exact ⟨9, mem 9 (by omega) (by omega), h9⟩
    · exact ⟨1, mem 1 (by omega) (by omega), h1⟩
  obtain ⟨x,hx,no⟩ := key
  unfold best opt
  exact miss_lt nd sub hx no

/-- `G(h) = h - 4` for every length in the band 12..23, the exact value used
for the R107 group charges. -/
theorem gap_short {h : Nat} (lo : 12 ≤ h) (hi : h ≤ 23) : gap h = h - 4 := by
  have sb := short_best hi
  have bl := best_lt lo
  have e := gap_rainbow_eq col23 (fun x _ => col23_lt x) (rainbow_short hi)
  omega

/-- Where the four-column test is empty: at any length admitting a rainbow
colouring, a density at most 3/4 forces `G(h) = 0`. -/
theorem gap_rainbow_zero {h : Nat} (c : Nat → Nat)
    (col : ∀ x ∈ List.range' 1 h, c x < 4)
    (rain : ∀ e ∈ rows (List.range' 1 h), ∀ i, i < 4 → ∃ x ∈ e, c x = i)
    (dense : 4 * best h ≤ 3 * h) : gap h = 0 := by
  have := gap_rainbow c col rain
  omega

/-! Round 110. The rainbow certificate of R108 is the special case
`X = 0` of a *multi*-colouring certificate: give every point a nonempty
set of colours `S_x ⊆ {0,1,2,3}` so that every collision row still sees
all four colours, and pay the excess `X = Σ_x (|S_x| - 1)`.  Taking
`A_i = {x : i ∉ S_x}` gives four Sidon lists with empty intersection and
total length `3h - X`, whence `G(h) ≤ X + 4 f(h) - 3h`.  Equivalently
`X(h) = joint(h) - h` is the rainbow deficiency and `G = h + X - 4τ`.  -/

/-- The number of colours of `x` among the four. -/
private def cnt (C : Nat → Nat → Bool) (x : Nat) : Nat :=
  (if C x 0 then 1 else 0) + (if C x 1 then 1 else 0) +
    (if C x 2 then 1 else 0) + (if C x 3 then 1 else 0)

/-- The points *not* carrying colour `i`. -/
private def unSet (C : Nat → Nat → Bool) (i : Nat) (L : List Nat) :=
  L.filter fun x => !C x i

/-- The total excess `Σ_{x ∈ L} (|S_x| - 1)` paid by the certificate. -/
def excess (C : Nat → Nat → Bool) (L : List Nat) : Nat :=
  (L.map fun x => cnt C x - 1).sum

private theorem mem_unSet {C : Nat → Nat → Bool} {i x : Nat} {L : List Nat} :
    x ∈ unSet C i L ↔ x ∈ L ∧ C x i = false := by
  simp [unSet]

private theorem unSet_cons (C : Nat → Nat → Bool) (i x : Nat) (L : List Nat) :
    (unSet C i (x :: L)).length =
      (if C x i then 0 else 1) + (unSet C i L).length := by
  by_cases h : C x i = true <;> simp [unSet, h] <;> omega


private theorem excess_cons (C : Nat → Nat → Bool) (x : Nat) (L : List Nat) :
    excess C (x :: L) = (cnt C x - 1) + excess C L := by
  simp [excess]

/-- Counting colours twice: the four complements have total length
`3|L| - excess`, provided every point carries a colour. -/
private theorem multi_count (C : Nat → Nat → Bool) :
    ∀ L : List Nat, (∀ x ∈ L, 1 ≤ cnt C x) →
      (unSet C 0 L).length + (unSet C 1 L).length + (unSet C 2 L).length +
        (unSet C 3 L).length + excess C L = 3 * L.length := by
  intro L
  induction L with
  | nil => simp [unSet, excess]
  | cons x L ih =>
    intro col
    have ih := ih (fun y hy => col y (List.mem_cons_of_mem _ hy))
    have hx : 1 ≤ cnt C x := col x (List.mem_cons_self ..)
    rw [unSet_cons, unSet_cons, unSet_cons, unSet_cons, excess_cons,
      List.length_cons]
    by_cases c0 : C x 0 = true <;> by_cases c1 : C x 1 = true <;>
      by_cases c2 : C x 2 = true <;> by_cases c3 : C x 3 = true <;>
      simp only [c0, c1, c2, c3, cnt, Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;>
      omega

/-- **Multi-colour certificate.** A nonempty colour set at every point of
`[1,h]` such that every collision row sees all four colours bounds the
four-column gap: `G(h) + 3h ≤ 4 f(h) + X`, where `X` is the excess.
`gap_rainbow` is the case `X = 0`. -/
theorem gap_multicolour {h : Nat} (C : Nat → Nat → Bool)
    (col : ∀ x ∈ List.range' 1 h, 1 ≤ cnt C x)
    (rain : ∀ e ∈ rows (List.range' 1 h), ∀ i, i < 4 → ∃ x ∈ e, C x i) :
    gap h + 3 * h ≤ 4 * best h + excess C (List.range' 1 h) := by
  let A : Nat → List Nat := fun i => unSet C i (List.range' 1 h)
  have mem {i x : Nat} (hx : x ∈ A i) : x ∈ List.range' 1 h ∧ C x i = false :=
    mem_unSet.mp hx
  have feas (i : Nat) (hi : i < 4) : feasible h (A i) := by
    refine ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',
      List.filter_sublist.subset, ?_⟩
    intro a ha b hb u hu d hd ab cd eq
    apply Classical.byContradiction
    intro bad
    obtain ⟨x, hx, hcx⟩ := rain [a, b, u, d] (mem_rows.mpr
      ⟨a, (mem ha).1, b, (mem hb).1, u, (mem hu).1, d, (mem hd).1, ⟨ab, cd, eq, bad⟩, rfl⟩) i hi
    have hmem : x ∈ A i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    simp [(mem hmem).2] at hcx
  have no : ∀ i ∈ A 0, i ∈ A 1 → i ∈ A 2 → i ∈ A 3 → False := by
    intro x h0 h1 h2 h3
    have := col x (mem h0).1
    have e0 := (mem h0).2
    have e1 := (mem h1).2
    have e2 := (mem h2).2
    have e3 := (mem h3).2
    unfold cnt at this
    simp [e0, e1, e2, e3] at this
  have tot := (gap_spec h).1 (A 0) (A 1) (A 2) (A 3) (feas 0 (by omega))
    (feas 1 (by omega)) (feas 2 (by omega)) (feas 3 (by omega)) no
  have count := multi_count C (List.range' 1 h) col
  rw [List.length_range'] at count
  change (A 0).length + (A 1).length + (A 2).length + (A 3).length +
    excess C (List.range' 1 h) = 3 * h at count
  omega

/-- The four-column test is *empty* as soon as the excess of some
multi-colouring stays below `3h - 4 f(h)`: then `G(h) = 0`. -/
theorem gap_multicolour_zero {h : Nat} (C : Nat → Nat → Bool)
    (col : ∀ x ∈ List.range' 1 h, 1 ≤ cnt C x)
    (rain : ∀ e ∈ rows (List.range' 1 h), ∀ i, i < 4 → ∃ x ∈ e, C x i)
    (thin : 4 * best h + excess C (List.range' 1 h) ≤ 3 * h) : gap h = 0 := by
  have := gap_multicolour C col rain
  omega

/-- A certificate is only useful where `4 f(h) + X ≥ 3h`: the single
colouring `S_x = {0,1,2,3}` always works, with excess exactly `3h`. -/
theorem excess_full (h : Nat) :
    excess (fun _ _ => true) (List.range' 1 h) = 3 * h := by
  have e : ∀ x, cnt (fun _ _ => true) x - 1 = 3 := by intro x; simp [cnt]
  simp only [excess, List.map_congr_left (fun x _ => e x), List.map_const',
    List.sum_replicate_nat, List.length_range']
  omega

/-! Round 109. Internal pair families and crossing rows can share
coordinates. Multiplicities encode rational weights with denominator D. -/

namespace Weighted
open Families

/-- U is the multiset of coordinates demanded by crossings in this slot.
The internal families may use all m coordinates, including the tail. -/
structure Slot (m D : Nat) (U : List Nat) (L : List Family) : Prop where
  valid : ∀ l ∈ L, Valid l ∧ (bases l).Nodup
  inside : support L ++ U ⊆ List.range' 1 m
  cap : ∀ x ∈ List.range' 1 m, (support L ++ U).count x ≤ D

variable {m D : Nat} {U : List Nat} {L : List Family}

/-- A deletion can pay at most D times, including internal charges. -/
theorem Slot.omissions (s : Slot m D U L) {A : List Nat} (a : feasible m A) :
    Families.cost L + (U.filter (· ∉ A)).length ≤ D * (m - A.length) := by
  let V := List.range' 1 m
  let p := fun x => decide (x ∉ A)
  have miss : (V.filter p).length ≤ m - A.length := by
    have nd : (A ++ V.filter p).Nodup := by
      refine List.nodup_append.mpr ⟨a.1,List.Nodup.sublist List.filter_sublist List.nodup_range',?_⟩
      rintro x hx _ hy rfl
      exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
    have b := nd.length_le_of_subset (List.append_subset.mpr
      (show A ⊆ V ∧ V.filter p ⊆ V from ⟨a.2.1,List.filter_sublist.subset⟩))
    rw [List.length_append,show V.length = m by simp [V]] at b
    omega
  have b : ((support L ++ U).filter p).length ≤ D * (m - A.length) := by
    rw [filter_length_eq_count_sum _ V List.nodup_range' s.inside]
    apply Nat.le_trans (Half.mono (L := V) (g := fun x => if x ∉ A then D else 0)
      (by intro x hx; have := s.cap x hx; simp only [p,decide_eq_true_eq]; split <;> omega))
    rw [← Half.filter_sum V (fun x => x ∉ A) (fun _ => D),Half.const,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ miss
  rw [List.filter_append,List.length_append] at b
  exact Nat.le_trans (Nat.add_le_add_right (a.2.2.omit_overlap s.valid) _) b

/-- Some admissible four lists attain the minimum gap. -/
theorem attained (h : Nat) :
    ∃ A B C F, feasible h A ∧ feasible h B ∧ feasible h C ∧ feasible h F ∧
      (∀ i ∈ A, i ∈ B → i ∈ C → i ∈ F → False) ∧
      A.length + B.length + C.length + F.length + gap h = 4 * best h := by
  apply Classical.byContradiction
  intro no
  have stronger : Forces h (gap h + 1) := by
    intro A B C F a b c f sep
    have := (gap_spec h).1 A B C F a b c f sep
    have neq : A.length + B.length + C.length + F.length + gap h ≠ 4 * best h := fun eq => no ⟨A,B,C,F,a,b,c,f,sep,eq⟩
    omega
  exact Nat.not_succ_le_self _ ((gap_spec h).2 _ stronger)

/-- The joint objective has one mandatory deletion per coordinate of U. -/
theorem gap_slot (s : Slot m D U L) :
    4 * Families.cost L + U.length ≤ D * (4 * (m - best m) + gap m) := by
  obtain ⟨A,B,C,F,a,b,c,f,sep,eq⟩ := attained m
  have need : U.length ≤ (U.filter (· ∉ A)).length + (U.filter (· ∉ B)).length +
      (U.filter (· ∉ C)).length + (U.filter (· ∉ F)).length := by
    clear s
    induction U with
    | nil => simp
    | cons x U ih =>
      have := sep x
      simp only [List.length_cons,List.filter_cons]
      split <;> split <;> split <;> split <;> simp_all only [List.length_cons,
        decide_eq_true_eq] <;> first | omega | grind
  have u := Nat.add_le_add (Nat.add_le_add (s.omissions a) (s.omissions b))
    (Nat.add_le_add (s.omissions c) (s.omissions f))
  rw [← Nat.mul_add,← Nat.mul_add,← Nat.mul_add] at u
  have le {X} (q : feasible m X) : X.length ≤ m := by
    simpa using q.1.length_le_of_subset q.2.1
  have := le a
  have := le b
  have := le c
  have := le f
  refine Nat.le_trans ?_ (Nat.le_trans u ?_)
  · omega
  exact Nat.mul_le_mul_left _ (by omega)

/-- Fill unused multiplicities by copies of the corresponding column. -/
theorem fill {V R : List Nat} (nd : V.Nodup) (sub : R ⊆ V)
    (cap : ∀ i ∈ V, R.count i ≤ D) :
    ∃ U : List Nat, R ++ U ⊆ V ∧ (∀ i ∈ V, (R ++ U).count i ≤ D) ∧
      R.length + U.length = D * V.length := by
  let U := V.flatMap (fun j => List.replicate (D - R.count j) j)
  have incl : R ++ U ⊆ V := by
    refine List.append_subset.mpr ⟨sub,?_⟩
    intro x hx
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hx
    exact (List.mem_replicate.mp h).2.symm ▸ hj
  have full (i) (hi : i ∈ V) : (R ++ U).count i = D := by
    have copies : U.count i = D - R.count i := by
      unfold U
      rw [List.count_flatMap]
      clear sub cap incl
      induction V with
      | nil => simp at hi
      | cons j V ih =>
        obtain ⟨out,n⟩ := List.nodup_cons.mp nd
        simp only [List.map_cons,List.sum_cons,Function.comp_apply,List.count_replicate,
          beq_iff_eq]
        by_cases e : j = i
        · subst j
          have z : ((V.map fun x => if x = i then D - R.count x else 0).sum) = 0 := by
            have zero : ∀ x ∈ V, (if x = i then D - R.count x else 0) = 0 :=
              fun x hx => by have : x ≠ i := fun eq => out (eq ▸ hx); simp [this]
            simpa only [Half.const,Nat.mul_zero] using!
              (Half.congr_sum (g := fun _ => 0) zero)
          simp [Function.comp_def,List.count_replicate,z]
        have hh := ih n ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
        simpa [e,Function.comp_def] using hh
    rw [List.count_append,copies,Nat.add_sub_of_le (cap i hi)]
  refine ⟨U,incl,fun i hi => Nat.le_of_eq (full i hi),?_⟩
  have b := filter_length_eq_count_sum _ V nd incl (fun _ => true)
  rw [List.filter_eq_self.mpr (by simp),List.length_append] at b
  simp only [↓reduceIte] at b
  rw [b,List.map_congr_left full,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

/-- Every k-pair family contributes 2(k-2) to D times the rainbow
deficiency. Families with overlapping support use the same per-point cap. -/
theorem gap_bonus (valid : ∀ l ∈ L, Valid l ∧ (bases l).Nodup)
    (sub : support L ⊆ List.range' 1 m)
    (cap : ∀ i ∈ List.range' 1 m, (support L).count i ≤ D) :
    D * m + 2 * bonus L ≤ D * (4 * (m - best m) + gap m) := by
  obtain ⟨U,incl,hc,len⟩ := fill List.nodup_range' sub cap
  rw [List.length_range'] at len
  have := balance L (fun l hl => (valid l hl).1)
  exact Nat.le_trans (by omega) (gap_slot (show Slot m D U L from ⟨valid,incl,hc⟩))

/-- A row is presented as (scale, coordinate) pairs. The four coordinates
may differ. Neither rows nor their projections have to be disjoint. -/
abbrev Test := List (Nat × Nat)

def project (t : Nat) (r : Test) : List Nat :=
  (r.filter fun p => p.1 == t).map Prod.snd

variable {N : Nat} {S : List Nat} {R : List Test} {F : Nat → List Family}
structure Packing (N D : Nat) (S : List Nat) (R : List Test) (F : Nat → List Family) : Prop where
  nd : S.Nodup
  labels : ∀ r ∈ R, ∀ p ∈ r, p.1 ∈ S
  tested : ∀ r ∈ R, (r.map (fun p => p.1 * p.2)) ∈ rows (List.range' 1 N)
  slots : ∀ t ∈ S, Slot (N/t) D (R.flatMap (project t)) (F t)

private theorem paid {A : List Nat} (sid : IsCubeSidon A) (p : Packing N D S R F) :
    R.length ≤ sum S (fun t =>
      ((R.flatMap (project t)).filter (· ∉ sectionAt A t (N/t))).length) := by
  let w (t : Nat) (r : Test) :=
    ((project t r).filter (· ∉ sectionAt A t (N/t))).length
  have one (r) (hr : r ∈ R) : 1 ≤ sum S (fun t => w t r) := by
    have miss : ∃ q ∈ r, q.1*q.2 ∉ A := by
      apply Classical.byContradiction
      intro no
      have sub : r.map (fun q => q.1*q.2) ⊆ A := by
        intro x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        exact Classical.byContradiction fun n => no ⟨q,hq,n⟩
      obtain ⟨a,_,b,_,c,_,d,_,⟨ab,cd,eq,ne⟩,e⟩ := mem_rows.mp (p.tested r hr)
      rw [e] at sub
      exact ne (sid _ (sub (by simp : a ∈ [a,b,c,d])) _ (sub (by simp))
        _ (sub (by simp)) _ (sub (by simp)) ab cd eq)
    obtain ⟨q,hq,out⟩ := miss
    have k : 1 ≤ w q.1 r := by
      apply List.length_pos_of_mem (a := q.2)
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simp⟩,rfl⟩,?_⟩
      exact decide_eq_true (fun hi => out (of_decide_eq_true (List.mem_filter.mp hi).2))
    have l := sum_subset (by simp : [q.1].Nodup) p.nd
      (by simpa using p.labels r hr q hq) (fun t => w t r)
    simpa [sum] using Nat.le_trans (show 1 ≤ sum [q.1] (fun t => w t r) by
      simpa [sum] using k) l
  have b := Half.mono one
  rw [Half.const,Nat.mul_one,Half.transpose] at b
  simpa only [w,List.filter_flatMap,List.length_flatMap,Half.sum] using b


/-- Local bids can use the full set of feasible internal choices.
An omission at coordinate i also pays for every occurrence of i in U. -/
def Bid (m D : Nat) (U : List Nat) (b : Nat) : Prop :=
  ∀ A, feasible m A → b + (U.filter (· ∉ A)).length ≤ D * (m - A.length)

/-- Average a bid against any list of feasible choices. Repetitions
give arbitrary rational probabilities with a common denominator. -/
theorem Bid.average {b : Nat} (h : Bid m D U b) {C : List (List Nat)}
    (ok : ∀ A ∈ C, feasible m A) :
    C.length * b + sum U (fun x => (C.filter (fun A => x ∉ A)).length) ≤
      D * sum C (fun A => m - A.length) := by
  have count {α : Type} (L : List α) (p : α → Prop) [DecidablePred p] :
      (L.filter fun x => decide (p x)).length = sum L (fun x => if p x then 1 else 0) := by
    rw [← Half.filter_sum L p (fun _ => 1),Half.const,Nat.mul_one]
  have z := Half.mono (L := C) (fun A ha => h A (ok A ha))
  rw [Half.add,Half.const,Half.mul] at z
  have e : sum C (fun A => (U.filter (· ∉ A)).length) =
      sum U (fun x => (C.filter (fun A => x ∉ A)).length) := by
    simp only [count]
    rw [Half.transpose]
  rw [e] at z
  exact z

/-- Each column may be paid by different averages in the different
children. The local distributions need not have any joint realization. -/
theorem bid_limit (b : Nat → Nat)
    (bids : ∀ t ∈ S, Bid (N/t) D (R.flatMap (project t)) (b t))
    (C : Nat → List (List Nat)) (k : Nat)
    (ok : ∀ t ∈ S, (C t).length = k ∧ ∀ A ∈ C t, feasible (N/t) A)
    (hit : ∀ r ∈ R, k ≤ sum S (fun t =>
      sum (project t r) (fun x => ((C t).filter fun A => x ∉ A).length))) :
    k * (R.length + sum S b) ≤
      D * sum S (fun t => sum (C t) (fun A => N/t - A.length)) := by
  let w := fun t x => ((C t).filter fun A => x ∉ A).length
  have one (t) (ht : t ∈ S) :
      k * b t + sum R (fun r => sum (project t r) (w t)) ≤
        D * sum (C t) (fun A => N/t - A.length) := by
    have q := (bids t ht).average (ok t ht).2
    rw [(ok t ht).1] at q
    have e : sum (R.flatMap (project t)) (w t) = sum R (fun r => sum (project t r) (w t)) := by
      rw [List.flatMap_def, ← sum_flat]
      simp only [sum,List.map_map,Function.comp_def]
    rw [← e]
    exact q
  have q := Half.mono one
  rw [Half.add,Half.mul,Half.mul] at q
  have l := Half.mono hit
  rw [Half.const,Half.transpose,Nat.mul_comm] at l
  rw [Nat.mul_add,Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add_left l _) q

/-- The projections of the crossing tests may have overlapping
coordinates. A separate local bid for each slot suffices. -/
theorem Packing.bid_charge (p : Packing N D S R F) (pos : ∀ t ∈ S, 0 < t)
    {A : List Nat} (sid : IsCubeSidon A) (b : Nat → Nat)
    (bids : ∀ t ∈ S, Bid (N/t) D (R.flatMap (project t)) (b t)) :
    R.length + sum S b ≤
      D * (sum S (fun t => N/t - best (N/t)) + sum S (shortfall A N)) := by
  let m := fun t => ((R.flatMap (project t)).filter (· ∉ sectionAt A t (N/t))).length
  have step (t) (ht : t ∈ S) :
      m t + b t ≤ D * ((N/t - best (N/t)) + shortfall A N t) := by
    have a := bids t ht _ (section_ok sid (pos t ht) (N/t))
    rw [Nat.add_comm]
    refine Nat.le_trans a (Nat.mul_le_mul_left _ ?_)
    unfold shortfall
    omega
  have v := Half.mono step
  rw [Half.add,Half.mul,Half.add] at v
  exact Nat.le_trans (Nat.add_le_add_right (paid sid p) _) v

theorem Packing.bid_root (p : Packing N D S R F) (sub : S ⊆ children N)
    (b : Nat → Nat) (bids : ∀ t ∈ S, Bid (N/t) D (R.flatMap (project t)) (b t)) :
    R.length + sum S b ≤
      D * (sum S (fun t => N/t - best (N/t)) + loss best N) := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  have l := sum_subset p.nd (Density.nodup _ _) sub (shortfall (bestSet N) N)
  exact Nat.le_trans (p.bid_charge (fun t ht => (mem_children.mp (sub ht)).1.pos) sid b bids)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_trans l (total_shortfall N)) _))

/-- Only the true separate deletion minima on the selected scales
are subtracted. Different internal certificates are allowed at every scale. -/
theorem Packing.charge (p : Packing N D S R F) (pos : ∀ t ∈ S, 0 < t)
    {A : List Nat} (sid : IsCubeSidon A) :
    R.length + sum S (fun t => Families.cost (F t)) ≤
      D * (sum S (fun t => N/t - best (N/t)) + sum S (shortfall A N)) := by
  exact p.bid_charge pos sid _ (fun t ht _ a => (p.slots t ht).omissions a)

/-- Fractional packing bound on the actual root loss, even with repeated
scales across tests and unequal lengths. -/
theorem Packing.root (p : Packing N D S R F) (sub : S ⊆ children N) :
    R.length + sum S (fun t => Families.cost (F t)) ≤
      D * (sum S (fun t => N/t - best (N/t)) + loss best N) := by
  exact p.bid_root sub _ (fun t ht _ a => (p.slots t ht).omissions a)

/-- The same prices on a cut charge only losses strictly above the cut. -/
theorem Packing.band (p : Packing N D S R F) (sub : S ⊆ scales N)
    (pn : 0 < N) {H : Nat} (sizes : ∀ t ∈ S, H ≤ N/t ∧ N/t ≤ H^2) :
    R.length + sum S (fun t => Families.cost (F t)) ≤
      D * (sum S (fun t => N/t - best (N/t)) + total (above (H^2) (loss best)) N) := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  refine Nat.le_trans (p.charge (fun t ht => (mem_scales.mp (sub ht)).pos) sid)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
  apply Nat.le_trans _ (band_shortfall pn H)
  refine Nat.le_trans ?_ (sum_subset p.nd (Density.nodup _ _) sub _)
  apply Half.mono
  intro t ht
  simp [sizes t ht]

/-- Count a weighted sum with multiplicities on an arbitrary containing list. -/
theorem count_sum {X V : List Nat} (nd : V.Nodup) (sub : X ⊆ V) (w : Nat → Nat) :
    sum X w = sum V (fun i => X.count i * w i) := by
  have eq (Y : List Nat) (i n : Nat) :
      sum Y (fun x => if x = i then n else 0) = Y.count i * n := by
    induction Y with
    | nil => simp [sum]
    | cons x Y ih =>
      simp only [sum,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,
        Nat.add_mul] at *
      split <;> omega
  calc
    sum X w = sum X (fun x => sum V (fun i => if x = i then w i else 0)) := by
      apply Half.congr_sum
      intro x hx
      have q := eq V x (w x)
      rw [nd.count,ite_eq_left (sub hx),Nat.one_mul] at q
      rw [← q]
      apply Half.congr_sum
      intro i _
      by_cases e : x = i
      · subst i
        simp
      simp [e,Ne.symm e]
    _ = _ := by
      rw [Half.transpose]
      exact Half.congr_sum (fun i _ => eq X i (w i))

/-- A fractional deletion vector in quarter units bounds every slot price.
The slack need only cover the loss on internal inequalities where that
vector is infeasible. Ordinary four-point rows need no slack. -/
theorem Slot.ceiling (s : Slot m D U L) (d : Nat → Nat) (err : Family → Nat)
    (lo : ∀ i ∈ List.range' 1 m, 1 ≤ d i)
    (pay : ∀ l ∈ L, 4 * (l.length-1) ≤ sum (bases l) d + err l) :
    4 * Families.cost L + U.length ≤ D * sum (List.range' 1 m) d + sum L err := by
  have a : 4 * Families.cost L ≤ sum (support L) d + sum L err := by
    have q := Half.mono pay
    rw [Half.mul,Half.add] at q
    have b : sum L (fun l => sum (bases l) d) = sum (support L) d := by
      clear q pay s
      induction L with
      | nil => simp [sum,support]
      | cons l L ih => simp [sum,support] at ih ⊢; exact ih
    rw [b] at q
    exact q
  have b : U.length ≤ sum U d := by
    simpa only [Half.const,Nat.mul_one] using Half.mono (L := U) (f := fun _ => 1)
      (g := d) (fun i hi => lo i (s.inside (List.mem_append.mpr (.inr hi))))
  have c : sum (support L ++ U) d ≤ D * sum (List.range' 1 m) d := by
    rw [count_sum List.nodup_range' s.inside,← Half.mul]
    exact Half.mono (fun i hi => Nat.mul_le_mul_right _ (s.cap i hi))
  rw [show sum (support L ++ U) d = sum (support L) d + sum U d by simp [sum]] at c
  omega

theorem Packing.incidences (p : Packing N D S R F) :
    sum S (fun t => (R.flatMap (project t)).length) = 4 * R.length := by
  have eq (t : Nat) (r : Test) : (project t r).length = (r.map Prod.fst).count t := by
    simp [project,List.count_eq_countP,List.countP_eq_length_filter,
      List.filter_map,Function.comp_def]
  have four (r) (hr : r ∈ R) : sum S (fun t => (project t r).length) = 4 := by
    have sub : r.map Prod.fst ⊆ S := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact p.labels r hr a ha
    have b := count_sum p.nd sub (fun _ => 1)
    obtain ⟨_,_,_,_,_,_,_,_,_,e⟩ := mem_rows.mp (p.tested r hr)
    have l := congrArg List.length e
    simp only [List.length_map,List.length_cons,List.length_nil] at l
    simpa only [eq,Half.const,Nat.mul_one,List.length_map,l] using b.symm
  simp only [List.length_flatMap]
  change sum S (fun t => sum R fun r => (project t r).length) = _
  rw [Half.transpose,Half.congr_sum four,Half.const,Nat.mul_comm]

/-- Summing the ceiling over all scales allows arbitrary overlapping mixed
crossings. Every tested row has four slots at price at least a quarter. -/
theorem Packing.ceiling (p : Packing N D S R F) (d : Nat → Nat → Nat)
    (err : Nat → Family → Nat)
    (lo : ∀ t ∈ S, ∀ i ∈ List.range' 1 (N/t), 1 ≤ d t i)
    (pay : ∀ t ∈ S, ∀ l ∈ F t, 4 * (l.length-1) ≤ sum (bases l) (d t) + err t l) :
    4 * (R.length + sum S (fun t => Families.cost (F t))) ≤
      D * sum S (fun t => sum (List.range' 1 (N/t)) (d t)) +
        sum S (fun t => sum (F t) (err t)) := by
  have b := Half.mono (L := S) (fun t ht =>
    (p.slots t ht).ceiling (d t) (err t) (lo t ht) (pay t ht))
  rw [Half.add,Half.mul,p.incidences,Half.add,Half.mul] at b
  omega


/-! Round 111. Limits on weighted tests, including nonaligned rows.
One can average four lists attaining the joint optimum separately in each slot to pay a
quarter per crossing incidence. Pair families have a second ceiling
that holds even if they involve arbitrary large primes. -/

/-- Count the entire support, retaining the loss of one unit of
demand per family relative to the half price. -/
theorem Slot.half (s : Slot m D U L) :
    4 * Families.cost L + 2 * U.length + 4 * L.length ≤ D * (2 * m) := by
  have bal : 2 * Families.cost L + 2 * L.length = (support L).length := by
    have v := s.valid
    clear s
    induction L with
    | nil => simp [Families.cost,support]
    | cons l ls ih =>
      have h := (v l (.head _)).1.1
      have j := ih (fun b hb => v b (.tail _ hb))
      simp only [Families.cost,support,List.map_cons,List.sum_cons,List.length_cons,
        List.flatMap_cons,List.length_append,Families.size] at j ⊢
      omega
  have le : (support L ++ U).length ≤ D * m := by
    have b := count_sum List.nodup_range' s.inside (fun _ => 1)
    simp only [const,Nat.mul_one] at b
    rw [b]
    refine Nat.le_trans (Half.mono s.cap) ?_
    rw [const,List.length_range',Nat.mul_comm]
    exact Nat.le_refl _
  rw [List.length_append] at le
  rw [Nat.mul_left_comm D]
  omega

/-- Compared with the separate optimum, the charge in quarter units
is at most both G and twice the positive part of 2 f(m) - m. -/
def allowance (m : Nat) := min (gap m) (2 * (2 * best m - m))

theorem Slot.allowance_le (s : Slot m D U L) :
    4 * Families.cost L + U.length ≤ D * (4 * (m - best m) + allowance m) := by
  by_cases b : gap m ≤ 2 * (2 * best m - m)
  · rw [allowance,Nat.min_eq_left b]
    exact gap_slot s
  rw [allowance,Nat.min_eq_right (by omega)]
  exact Nat.le_trans (show 4 * Families.cost L + U.length ≤ D * (2*m) by
    have := s.half; omega) (Nat.mul_le_mul_left _ (by omega))

/-- The ceiling is independent of which coordinates the crossings use.
At each length one may use the better of the two prices. -/
theorem Packing.limit (p : Packing N D S R F) :
    4 * (R.length + sum S (fun t => Families.cost (F t))) ≤
      D * (4 * sum S (fun t => N/t - best (N/t)) + sum S (fun t => allowance (N/t))) := by
  have b := Half.mono (L := S) (fun t ht => (p.slots t ht).allowance_le)
  rw [Half.add,Half.mul,p.incidences,Half.mul,Half.add,Half.mul] at b
  rw [Nat.mul_add,Nat.add_comm]
  exact b

/-- Low capacity rules out a positive packing certificate on these
children, even if the internal families are unbounded in size. -/
theorem Packing.no_gain (p : Packing N D S R F) (low : ∀ t ∈ S, 2 * best (N/t) ≤ N/t) :
    R.length + sum S (fun t => Families.cost (F t)) ≤
      D * sum S (fun t => N/t - best (N/t)) := by
  have z : sum S (fun t => allowance (N/t)) = 0 := by
    rw [Half.congr_sum (g := fun _ => 0) (by intro t ht; simp [allowance,
      Nat.sub_eq_zero_of_le (low t ht)]),Half.const,Nat.mul_zero]
  have b := p.limit
  rw [z,Nat.add_zero,Nat.mul_left_comm D] at b
  omega

private def tri (t : Nat) : Family := [(2*t,15*t),(9*t,16*t),(33*t,34*t)]

private theorem tri_cap {T : List Nat} (nd : T.Nodup) (x : Nat) :
    (support (T.map tri)).count x ≤ 6 := by
  let V := [2,15,9,16,33,34]
  have atMost (v) (hv : v ∈ V) :
      sum T (fun t => if v*t = x then 1 else 0) ≤ 1 := by
    have pos : 0 < v := by simp [V] at hv; omega
    have b : (T.map (v*·)).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact nd.imp (fun ne eq => ne (Nat.eq_of_mul_eq_mul_left pos eq))
    have c := b.count (a := x)
    have e : sum T (fun t => if v*t = x then 1 else 0) =
        (T.map (v*·)).count x := by
      clear nd c b
      induction T with
      | nil => simp [sum]
      | cons t T ih =>
        simp only [sum,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq] at ih ⊢
        omega
    rw [e,c]
    split <;> omega
  have eq (t) : (bases (tri t)).count x = sum V (fun v => if v*t = x then 1 else 0) := by
    simp [bases,tri,Families.ends,V,sum,List.count_cons]
    omega
  rw [support,List.flatMap_map,List.count_flatMap]
  change sum T (fun t => (bases (tri t)).count x) ≤ 6
  rw [Half.congr_sum (fun t _ => eq t),Half.transpose]
  exact Nat.le_trans (Half.mono atMost) (by rw [Half.const]; decide)

/-- A positive linear rainbow deficiency from length 34, even before
using any other families or the free coordinates. -/
theorem linear_defect (h : Nat) :
    3 * h + h/34 ≤ 3 * (4 * (h - best h) + gap h) := by
  let T := List.range' 1 (h/34)
  have size (t) (ht : t ∈ T) : 0 < t ∧ 34*t ≤ h := by
    have ⟨p,b⟩ := List.mem_range'_1.mp ht
    exact ⟨p,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by decide : 0<34)).mp (by omega)⟩
  have valid (l) (hl : l ∈ T.map tri) : Valid l ∧ (bases l).Nodup := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    have p := (size t ht).1
    exact ⟨scale_valid (l := [(2,15),(9,16),(33,34)]) p
      (by unfold Valid Compatible; decide),by simp [tri,bases,Families.ends]; omega⟩
  have sub : support (T.map tri) ⊆ List.range' 1 h := by
    intro x hx
    obtain ⟨l,hl,e⟩ := List.mem_flatMap.mp hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    have := size t ht
    simp [bases,tri,Families.ends] at e
    exact List.mem_range'_1.mpr (by omega)
  have b := gap_bonus valid sub (D := 6) (fun x _ => tri_cap List.nodup_range' x)
  have l : bonus (T.map tri) = h/34 := by
    simp [bonus,T,tri,Function.comp_def,List.map_const',List.sum_replicate_nat]
  omega

end Weighted
/-! ## Round 112. Free coordinates force a gap.

A coordinate of `[1,h]` lying in **no** collision row belongs to every
maximum cube-Sidon subset, so each of the four lists of the gap problem
can only avoid it at the price of one unit.  This yields an
*unconditional* lower bound `free h ≤ gap h` with no certificate and no
colouring, where `free h` counts the coordinates in no row. -/

namespace Free

/-- A coordinate in no row of the prefix can be prepended to any
cube-Sidon subset of that prefix. -/
theorem cons {h z : Nat} (hz : ∀ e ∈ rows (List.range' 1 h), z ∉ e)
    (hzr : z ∈ List.range' 1 h) {B : List Nat} (hb : B ⊆ List.range' 1 h)
    (sid : IsCubeSidon B) : IsCubeSidon (z :: B) := by
  intro a ha b hbm c hc d hd hab hcd heq
  have sub : ∀ x ∈ z :: B, x ∈ List.range' 1 h := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hzr
    · exact hb hx
  by_cases e : a = c ∧ b = d
  · exact e
  exfalso
  have mem : [a,b,c,d] ∈ rows (List.range' 1 h) :=
    mem_rows.mpr ⟨a, sub a ha, b, sub b hbm, c, sub c hc, d, sub d hd,
      ⟨hab, hcd, heq, e⟩, rfl⟩
  have hzn := hz _ mem
  have getB : ∀ {x}, x ∈ z :: B → x ∈ [a,b,c,d] → x ∈ B := by
    intro x hx hxl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd hxl hzn
    · exact hx
  exact e (sid a (getB ha (by simp)) b (getB hbm (by simp)) c (getB hc (by simp))
    d (getB hd (by simp)) hab hcd heq)

/-- Any list of free coordinates may be appended at once. -/
theorem append {h : Nat} : ∀ (W A : List Nat),
    (∀ z ∈ W, ∀ e ∈ rows (List.range' 1 h), z ∉ e) →
    (A ++ W ⊆ List.range' 1 h) → IsCubeSidon A → IsCubeSidon (A ++ W) := by
  intro W
  induction W with
  | nil => intro A _ _ sid; simpa using sid
  | cons w W ih =>
    intro A hw sub sid
    have subA : A ⊆ List.range' 1 h := fun x hx => sub (List.mem_append.mpr (.inl hx))
    have hwr : w ∈ List.range' 1 h := sub (by simp)
    have step : IsCubeSidon (A ++ [w]) := by
      refine IsCubeSidon.subset (cons (hw w (by simp)) hwr subA sid) ?_
      intro x hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact List.mem_cons.mpr (.inr h1)
      · exact List.mem_cons.mpr (.inl (by simpa using h1))
    have sub' : (A ++ [w]) ++ W ⊆ List.range' 1 h := by
      rw [List.append_assoc]; simpa using sub
    have := ih (A ++ [w]) (fun z hz => hw z (by simp [hz])) sub' step
    rw [List.append_assoc] at this
    simpa using this

/-- Every feasible list pays one unit for each free coordinate it omits. -/
theorem pay {h : Nat} {A W : List Nat} (fa : feasible h A) (nd : W.Nodup)
    (hw : ∀ z ∈ W, ∀ e ∈ rows (List.range' 1 h), z ∉ e)
    (sw : W ⊆ List.range' 1 h) :
    A.length + (W.filter (· ∉ A)).length ≤ best h := by
  have ndw : (W.filter (· ∉ A)).Nodup := nd.sublist List.filter_sublist
  have disj : ∀ x ∈ A, ∀ y ∈ W.filter (· ∉ A), x ≠ y := by
    intro x hx y hy rfl
    exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
  have ndj : (A ++ W.filter (· ∉ A)).Nodup := List.nodup_append.mpr ⟨fa.1, ndw, disj⟩
  have sub : A ++ W.filter (· ∉ A) ⊆ List.range' 1 h := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · exact fa.2.1 h1
    · exact sw (List.mem_filter.mp h1).1
  have sid := append (W.filter (· ∉ A)) A
    (fun z hz => hw z (List.mem_filter.mp hz).1) sub fa.2.2
  have := (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _ ndj sub sid
  rwa [List.length_append] at this

/-- **Unconditional gap lower bound.**  The four lists of the gap problem
cannot all contain a free coordinate, and omitting it costs a full unit
against the optimum, so `gap h` is at least the number of free
coordinates. -/
theorem gap_ge {h : Nat} {W : List Nat} (nd : W.Nodup)
    (hw : ∀ z ∈ W, ∀ e ∈ rows (List.range' 1 h), z ∉ e)
    (sw : W ⊆ List.range' 1 h) : W.length ≤ gap h := by
  refine (gap_spec h).2 _ ?_
  intro A B C D a b c d sep
  have need : W.length ≤ (W.filter (· ∉ A)).length + (W.filter (· ∉ B)).length +
      (W.filter (· ∉ C)).length + (W.filter (· ∉ D)).length := by
    clear nd hw sw
    induction W with
    | nil => simp
    | cons x W ih =>
      have := sep x
      simp only [List.length_cons, List.filter_cons]
      split <;> split <;> split <;> split <;>
        simp_all only [List.length_cons, decide_eq_true_eq] <;> first | omega | grind
  have ha := pay a nd hw sw
  have hb := pay b nd hw sw
  have hc := pay c nd hw sw
  have hd := pay d nd hw sw
  omega


/-- At `h = 12` the single collision row is `{1,9,10,12}`, so the other
eight coordinates are free and `gap_ge` gives `8 ≤ gap 12`.  The exact
census `G(12) = 8` (R108 MILP, reproduced in `scripts/r112_gap.py`)
shows the bound is attained. -/
theorem gap_twelve : 8 ≤ gap 12 := by
  have : (8:Nat) = ([2,3,4,5,6,7,8,11] : List Nat).length := by decide
  rw [this]
  exact gap_ge (by decide) (by decide) (by decide)

end Free


end FourColumns

end
end PrefixTree

namespace PrefixTree.Switches
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover MinimalCover Families
noncomputable section

/-! Charges from disjoint groups of parts add even in the matching test.
Crossings between the groups can be arbitrary. -/

private theorem capacity {R : List (List Nat)} {A : List Nat} (nd : A.Nodup)
    (sub : A ⊆ R.flatten) (ok : ∀ U ∈ R, IsCubeSidon (A.filter fun x => x ∈ U)) :
    A.length ≤ (R.map opt).sum := by
  have one (U) (hu : U ∈ R) : (A.filter fun x => x ∈ U).length ≤ opt U := by
    refine (Classical.choose_spec (cubeSidon_maximum U)).2.2.2 _
      (nd.sublist List.filter_sublist) ?_ (ok U hu)
    exact fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have s : A ⊆ R.flatMap (fun U => A.filter fun x => x ∈ U) := by
    intro x hx
    obtain ⟨U,hu,h⟩ := List.mem_flatten.mp (sub hx)
    exact List.mem_flatMap.mpr ⟨U,hu,List.mem_filter.mpr ⟨hx,decide_eq_true h⟩⟩
  have b := nd.length_le_of_subset s
  rw [List.length_flatMap] at b
  exact Nat.le_trans b (Half.mono one)

private theorem row_sub {A B e : List Nat} (s : A ⊆ B) (h : e ∈ rows A) :
    e ∈ rows B ∧ e ⊆ A := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,r,rfl⟩ := mem_rows.mp h
  exact ⟨mem_rows.mpr ⟨_,s ha,_,s hb,_,s hc,_,s hd,r,rfl⟩,by simp [ha,hb,hc,hd]⟩

private theorem restrict_test (R : List (List Nat)) {A : List Nat} (nd : A.Nodup)
    (ok : ∀ U ∈ R, IsCubeSidon (A.filter fun x => x ∈ U)) :
    ∃ P, Matching P ∧ P ⊆ rows A ∧ (∀ e ∈ P, e ⊆ R.flatten) ∧
      score R + (A.filter fun x => x ∈ R.flatten).length ≤ (R.map opt).sum + P.length := by
  let B := A.filter fun x => x ∈ R.flatten
  have n : B.Nodup := nd.sublist List.filter_sublist
  have s : B ⊆ R.flatten := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have g : ∀ U ∈ R, IsCubeSidon (B.filter fun x => x ∈ U) := by
    intro U h
    apply (ok U h).subset
    intro x hx
    obtain ⟨hb,p⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.filter_sublist.subset hb,p⟩
  obtain ⟨P,m,r,_,b⟩ := score_test R B n s g
  have step {e} (he : e ∈ P) := row_sub (show B ⊆ A from List.filter_sublist.subset) (r he)
  refine ⟨P,m,fun _ h => (step h).1,fun _ h => List.Subset.trans (step h).2 s,?_⟩
  have := capacity n s g
  change score R + B.length ≤ _
  omega

theorem score_append (R S : List (List Nat)) (dn : (R ++ S).flatten.Nodup) :
    score R + score S ≤ score (R ++ S) := by
  rw [List.flatten_append] at dn
  have dis := (List.nodup_append.mp dn).2.2
  apply test_le_score
  intro A nd sub ok
  obtain ⟨P,m,r,hp,b⟩ := restrict_test R nd (fun U h => ok U (List.mem_append_left _ h))
  obtain ⟨Q,l,t,hq,c⟩ := restrict_test S nd (fun U h => ok U (List.mem_append_right _ h))
  have s : P ++ Q ⊆ rows A := List.append_subset.mpr ⟨r,t⟩
  refine ⟨P ++ Q,List.pairwise_append.mpr ⟨m,l,?_⟩,s,?_,?_⟩
  · intro e he f hf x hx hy
    exact dis x (hp e he hx) x (hq f hf hy) rfl
  · intro e he U hu all
    obtain ⟨a,ha,b,hb,c,hc,d,hd,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp (s he)
    have mem {x} (h : x ∈ A) (u : x ∈ [a,b,c,d]) : x ∈ A.filter (fun y => y ∈ U) :=
      List.mem_filter.mpr ⟨h,decide_eq_true (all u)⟩
    exact ne (ok U hu _ (mem ha (by simp)) _ (mem hb (by simp)) _ (mem hc (by simp))
      _ (mem hd (by simp)) ab cd eq)
  · rw [List.flatten_append] at sub
    have a : A ⊆ (A.filter fun x => x ∈ R.flatten) ++ (A.filter fun x => x ∈ S.flatten) := by
      intro x hx
      rcases List.mem_append.mp (sub hx) with h|h
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)
    have := nd.length_le_of_subset a
    rw [List.length_append] at this
    rw [List.map_append,List.sum_append,List.length_append]
    omega

theorem score_perm {R S : List (List Nat)} (p : R.Perm S) : score R ≤ score S := by
  apply test_le_score
  intro A nd sub ok
  obtain ⟨P,m,r,c,h⟩ := score_test R A nd (List.Subset.trans sub p.flatten.symm.subset)
    (fun U u => ok U (p.subset u))
  rw [(p.map opt).sum_nat] at h
  exact ⟨P,m,r,fun e he U hu => c e he U (p.symm.subset hu),h⟩

/-- Each incompatible group contributes a full unit to Q. -/
theorem groups {G : List (List (List Nat))} {R : List (List Nat)}
    (nd : (G.flatten ++ R).flatten.Nodup) (paid : ∀ U ∈ G, 0 < excess U) :
    G.length + score R ≤ score (G.flatten ++ R) := by
  induction G with
  | nil => simp
  | cons U G ih =>
    rw [List.flatten_cons,List.append_assoc] at nd ⊢
    have h := score_append U (G.flatten ++ R) nd
    rw [List.flatten_append] at nd
    have := ih (List.nodup_append.mp nd).2.1 (fun V v => paid V (.tail _ v))
    have := paid U (.head _)
    have := (score_bounds U).2
    rw [List.length_cons]
    omega

/-- Three parts of lengths 14, 14 and 12 and six singletons. -/
def cells : List (List Nat) :=
  [[349272],[388080],[3500280],[3889200],[3816288],[4240320],
   block 4500000 304721,block 4500000 312751,block 4500000 363439]

def left : List Nat := [2742489,2814759,3270951]
def right : List Nat := [3047210,3127510,3634390]
def ordered : List Nat :=
  [304721,312751,349272,363439,388080,609442,625502,726878,914163,938253,
   1090317,1218884,1251004,1453756,1523605,1563755,1817195,1828326,1876506,2133047,
   2180634,2189257,2437768,2502008,2544073,2742489,2814759,2907512,3047210,3127510,
   3270951,3351931,3440261,3500280,3634390,3656652,3753012,3816288,3889200,3961373,
   3997829,4065763,4240320,4266094,4361268,4378514]
def witness : List Nat :=
  [304721,312751,349272,363439,388080,609442,625502,726878,914163,938253,
   1090317,1218884,1251004,1453756,1523605,1563755,1817195,1828326,1876506,2133047,
   2180634,2189257,2437768,2502008,2544073,2907512,3047210,3270951,3351931,3440261,
   3500280,3656652,3753012,3816288,3889200,3961373,3997829,4065763,4240320,4266094,
   4361268,4378514]

def strip (a : Nat) := ordered.filter fun x => x = a ∨ x ∉ left ++ right
def cut (U D : List Nat) := U.filter fun x => x ∉ D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem strip_sidon (z : Nat) (hz : z ∈ left ++ right) : IsCubeSidon (strip z) := by
  have check : ∀ a ∈ left ++ right, SortCheck.incr (strip a) 0 = true ∧
      SortCheck.incr (SortCheck.ms 12 (SortCheck.sums (strip a))) 0 = true := by
    decide +kernel
  exact SortCheck.sidon_of_check 12 (check z hz).1 (check z hz).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem witness_sidon : IsCubeSidon witness := by
  apply SortCheck.sidon_of_check 12
  all_goals decide +kernel

/-- Two alternative deletion sets leave a local maximizer in every part.
Their uniform mixture will pay every row, including all induced crossings. -/
theorem local_choices : ∀ D ∈ [left,right], ∀ U ∈ cells,
    IsCubeSidon (cut U D) ∧ (cut U D).length = opt U := by
  have check : ∀ D ∈ [left,right], ∀ U ∈ cells, (cut U D).Nodup ∧
      (∃ z ∈ left ++ right, ∀ x ∈ cut U D, x ∈ strip z) ∧
      (U.length ≤ (cut U D).length ∨
       ∃ t ∈ [304721,312751,363439], U = block 4500000 t ∧
         12 ≤ 4500000/t ∧ 4500000/t ≤ (cut U D).length + 1) := by
    decide +kernel
  intro D hd U hu
  obtain ⟨nd,⟨z,hz,s⟩,b⟩ := check D hd U hu
  have sid := (strip_sidon z hz).subset (show cut U D ⊆ strip z from fun x h => s x h)
  refine ⟨sid,Nat.le_antisymm ((Classical.choose_spec (cubeSidon_maximum U)).2.2.2 _
    nd List.filter_sublist.subset sid) ?_⟩
  rcases b with b|⟨t,ht,rfl,lo,hi⟩
  · have a := Classical.choose_spec (cubeSidon_maximum U)
    exact Nat.le_trans (a.1.length_le_of_subset a.2.1) b
  rw [block_opt (by simp at ht; omega : 0 < t)]
  have := FourColumns.best_lt lo
  omega

theorem separate_size : (cells.map opt).sum = 43 := by
  rw [List.map_congr_left (fun U h => (local_choices left (.head _) U h).2.symm)]
  decide +kernel

/-- Only one marked coordinate would put the entire row in a checked Sidon set. -/
theorem two_hits {e} (he : e ∈ rows cells.flatten) :
    2 ≤ (e.filter fun x => x ∈ left).length + (e.filter fun x => x ∈ right).length := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp he
  let E := [a,b,c,d]
  let L := E.filter (fun x => x ∈ left) ++ E.filter (fun x => x ∈ right)
  change 2 ≤ (E.filter fun x => x ∈ left).length + (E.filter fun x => x ∈ right).length
  rw [← List.length_append]
  change 2 ≤ L.length
  apply Nat.le_of_not_gt
  intro small
  have choose : ∃ z ∈ left ++ right, ∀ x ∈ L, x = z := by
    have sub : L ⊆ left ++ right := by
      intro x hx
      rcases List.mem_append.mp hx with l|r
      · exact List.mem_append_left _ (of_decide_eq_true (List.mem_filter.mp l).2)
      · exact List.mem_append_right _ (of_decide_eq_true (List.mem_filter.mp r).2)
    revert sub
    generalize L = W at small ⊢
    intro sub
    cases W with
    | nil => exact ⟨2742489,by decide,by simp⟩
    | cons x W =>
      have : W = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at small
        omega)
      subst W
      exact ⟨x,sub (.head _),by simp⟩
  obtain ⟨z,hz,all⟩ := choose
  have sub : ∀ x ∈ cells.flatten, x ∈ ordered := by decide +kernel
  have mem {x} (hx : x ∈ cells.flatten) (m : x ∈ E) : x ∈ strip z := by
    refine List.mem_filter.mpr ⟨sub x hx,decide_eq_true ?_⟩
    by_cases inD : x ∈ left ++ right
    · apply Or.inl
      apply all
      rcases List.mem_append.mp inD with h|h
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨m,decide_eq_true h⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m,decide_eq_true h⟩)
    exact Or.inr inD
  exact ne (strip_sidon z hz _ (mem ha (by simp [E])) _ (mem hb (by simp [E]))
    _ (mem hc (by simp [E])) _ (mem hd (by simp [E])) ab cd eq)

/-- Pair families can cross part boundaries. Only their combined support
needs to be disjoint for this bound. -/
theorem cross_cost {R : List (List Nat)} {L : List Family}
    (valid : ∀ l ∈ L, Valid l) (nd : (support L).Nodup) (sub : support L ⊆ R.flatten) :
    opt R.flatten + cost L ≤ R.flatten.length := by
  let A := Classical.choose (cubeSidon_maximum R.flatten)
  obtain ⟨n,s,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum R.flatten)
  let W := (support L).filter fun x => x ∉ A
  have m : (A ++ W).Nodup := by
    refine List.nodup_append.mpr ⟨n,nd.sublist List.filter_sublist,?_⟩
    rintro x hx _ hy rfl
    exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
  have b := m.length_le_of_subset (List.append_subset.mpr ⟨s,
    List.Subset.trans List.filter_sublist.subset sub⟩)
  rw [List.length_append] at b
  exact Nat.le_trans (Nat.add_le_add_left (sid.omit_families nd valid) _) b

def pairs : Family := [(38808,304721),(312751,388920),(363439,424032)]

theorem joint_size : opt cells.flatten = 42 := by
  let L := [scale 9 pairs,scale 10 pairs]
  have v : ∀ l ∈ L, Valid l := by
    unfold Valid Compatible
    decide +kernel
  have s : ∀ x ∈ support L, x ∈ cells.flatten := by decide +kernel
  have u := cross_cost (R := cells) v (by decide +kernel) (fun x hx => s x hx)
  have w : ∀ x ∈ witness, x ∈ cells.flatten := by decide +kernel
  have l := (Classical.choose_spec (cubeSidon_maximum cells.flatten)).2.2.2 witness
    (by decide +kernel) (fun x hx => w x hx) witness_sidon
  change 42 ≤ opt cells.flatten at l
  change opt cells.flatten + 4 ≤ 46 at u
  omega

theorem exact_loss : excess cells = 1 ∧ score cells = 1 := by
  have e : excess cells = 1 := by rw [excess,separate_size,joint_size]
  have := score_bounds cells
  omega

/-- The strongest single-row price test on these parts cannot certify any
loss. Multiplicity in F allows rational prices after clearing denominators.
The bid inequality is only required on separately optimal deletions. -/
theorem no_marginal_gain {F : List (List Nat)} (sub : F ⊆ rows cells.flatten)
    {b k : Nat} (bid : ∀ D : List Nat,
      (∀ U ∈ cells, IsCubeSidon (cut U D) ∧ (cut U D).length = opt U) →
      b + (F.flatten.filter fun x => x ∈ D).length ≤ k * 3) :
    b + F.length ≤ k * 3 := by
  have pay : 2 * F.length ≤ (F.flatten.filter fun x => x ∈ left).length +
      (F.flatten.filter fun x => x ∈ right).length := by
    clear bid
    induction F with
    | nil => simp
    | cons e F ih =>
      have := two_hits (sub (.head _))
      have := ih (fun _ h => sub (.tail _ h))
      simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons]
      omega
  have := bid left (local_choices left (.head _))
  have := bid right (local_choices right (.tail _ (.head _)))
  omega

def copy (d : Nat) := cells.map (List.map (d * ·))

theorem copy_loss {d : Nat} (hd : 0 < d) : excess (copy d) = 1 := by
  have eq : ((copy d).map opt) = cells.map opt :=
    (List.map_map ..).trans (List.map_congr_left (fun U _ => opt_dilate hd U))
  have flat : (copy d).flatten = cells.flatten.map (d * ·) := List.map_flatten.symm
  rw [excess,eq,flat,opt_dilate hd,separate_size,joint_size]

private theorem partition_nd (n : Nat) : (partition n).flatten.Nodup := by
  let W := (List.range' 1 n).filter (fun x => decide (x ∉ (blocks n).flatten))
  have eq : (W.map (fun x => [x])).flatten = W := by
    generalize W = X
    induction X with
    | nil => rfl
    | cons x X ih => simp [ih]
  change ((W.map (fun x => [x]) ++ blocks n).flatten).Nodup
  rw [List.flatten_append,eq]
  refine List.nodup_append.mpr ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',
    (union_spec n).1,?_⟩
  rintro x hx _ hy rfl
  exact of_decide_eq_true (List.mem_filter.mp hx).2 hy

/-- A disjoint collection of lifted systems adds to the matching bound
on all remaining parts, even if further rows join distinct systems. -/
theorem root_bound {N : Nat} {D : List Nat} {R : List (List Nat)}
    (pos : ∀ d ∈ D, 0 < d)
    (parts : ((D.map copy).flatten ++ R).Perm (partition N)) :
    D.length + score R ≤ score (partition N) ∧ score (partition N) ≤ loss best N := by
  have b := groups (G := D.map copy) (R := R)
    (parts.flatten.nodup_iff.mpr (partition_nd N)) (by
      intro U hu
      obtain ⟨d,h,rfl⟩ := List.mem_map.mp hu
      rw [copy_loss (pos d h)]
      decide)
  rw [List.length_map] at b
  exact ⟨Nat.le_trans b (score_perm parts),(loss_matching N).1⟩

end
end PrefixTree.Switches

namespace PrefixTree.Increments
open GlobalDensity
open GlobalDensity.PrimeLayers hiding gap
open Children.LinkCover.Quota Children.LinkCover MinimalCover FourColumns
noncomputable section

/-! At an increase of the prefix optimum the last coordinate is compulsory.
It may already lie on many internal rows. -/

private theorem smaller {h : Nat} {A : List Nat} (a : feasible (h+1) A) :
    feasible h (A.erase (h+1)) := by
  refine ⟨a.1.sublist (List.erase_sublist ..),?_,a.2.2.subset List.erase_subset⟩
  intro x hx
  have := List.mem_range'_1.mp (a.2.1 (List.erase_subset hx))
  have ne : x ≠ h+1 := by rintro rfl; exact a.1.not_mem_erase hx
  exact List.mem_range'_1.mpr (by omega)

private theorem larger {h : Nat} {A : List Nat} (a : feasible h A) : feasible (h+1) A := by
  refine ⟨a.1,?_,a.2.2⟩
  intro x hx
  have := List.mem_range'_1.mp (a.2.1 hx)
  exact List.mem_range'_1.mpr (by omega)

private theorem cap {h : Nat} {A : List Nat} (a : feasible h A) : A.length ≤ best h :=
  (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _ a.1 a.2.1 a.2.2

private theorem delta (x : Nat) (A : List Nat) :
    A.length = (A.erase x).length + (if x ∈ A then 1 else 0) := by
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx,List.length_erase_of_mem hx]
    have := List.length_pos_of_mem hx
    omega
  rw [ite_eq_right hx,List.erase_of_not_mem hx,Nat.add_zero]

theorem step (h : Nat) : best h ≤ best (h+1) ∧ best (h+1) ≤ best h + 1 := by
  have good (j : Nat) : ∃ A, feasible j A ∧ A.length = best j := by
    obtain ⟨n,s,c,_⟩ := Classical.choose_spec (cubeSidon_maximum (List.range' 1 j))
    exact ⟨_,⟨n,s,c⟩,rfl⟩
  obtain ⟨A,a,r⟩ := good h
  obtain ⟨B,b,t⟩ := good (h+1)
  have := cap (larger a)
  have := cap (smaller b)
  have := delta (h+1) B
  split at this <;> omega

theorem forced {h : Nat} (inc : best h < best (h+1)) {A : List Nat}
    (a : feasible (h+1) A) (len : A.length = best (h+1)) : h+1 ∈ A := by
  apply Classical.byContradiction
  intro no
  have := cap (smaller a)
  rw [List.erase_of_not_mem no,len] at this
  omega

/-- The optimum for four lists increases by at most three in one step. -/
theorem gap_step (h : Nat) :
    gap (h+1) + 4 * best h ≤ gap h + 4 * best (h+1) ∧
    gap h + 4 * best (h+1) ≤ gap (h+1) + 4 * best h + 3 := by
  constructor
  · have g : Forces h (gap (h+1) + 4 * best h - 4 * best (h+1)) := by
      intro A B C D a b c d no
      have := (gap_spec (h+1)).1 A B C D (larger a) (larger b) (larger c) (larger d) no
      have := cap a
      have := cap b
      have := cap c
      have := cap d
      omega
    have := (gap_spec h).2 _ g
    omega
  have g : Forces (h+1) (gap h + 4 * best (h+1) - (4 * best h + 3)) := by
    intro A B C D a b c d no
    have r := (gap_spec h).1 _ _ _ _ (smaller a) (smaller b) (smaller c) (smaller d)
      (fun i ma mb mc md => no i (List.erase_subset ma) (List.erase_subset mb)
        (List.erase_subset mc) (List.erase_subset md))
    have ea := delta (h+1) A
    have eb := delta (h+1) B
    have ec := delta (h+1) C
    have ed := delta (h+1) D
    have t : A.length + B.length + C.length + D.length ≤
        (A.erase (h+1)).length + (B.erase (h+1)).length +
        (C.erase (h+1)).length + (D.erase (h+1)).length + 3 := by
      have := no (h+1)
      split at ea <;> split at eb <;> split at ec <;> split at ed <;> first | omega | grind
    have := cap a
    have := cap b
    have := cap c
    have := cap d
    omega
  have := (gap_spec (h+1)).2 _ g
  omega

theorem gap_up {h : Nat} (inc : best h < best (h+1)) : gap h < gap (h+1) := by
  have := (gap_step h).2
  omega

def jumps (l k : Nat) := (List.range' (l+1) k).filter (fun h => best (h-1) < best h)

theorem jump_count (l k : Nat) : best l + (jumps l k).length = best (l+k) := by
  induction k with
  | zero => simp [jumps]
  | succ k ih =>
    have := step (l+k)
    unfold jumps at *
    rw [List.range'_1_concat,List.filter_append,List.length_append,
      show l+1+k = l+k+1 by omega, ← Nat.add_assoc l k 1]
    by_cases b : best (l+k) < best (l+k+1) <;> simp [b] <;> omega

theorem positive_count (l k : Nat) :
    best (l+k) ≤ best l + ((List.range' (l+1) k).filter (fun h => 0 < gap h)).length := by
  rw [← jump_count]
  apply Nat.add_le_add_left
  apply (List.Nodup.sublist List.filter_sublist List.nodup_range').length_le_of_subset
  intro h hh
  obtain ⟨m,r⟩ := List.mem_filter.mp hh
  refine List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩
  have pos := List.mem_range'.mp m
  have b := of_decide_eq_true r
  cases h with
  | zero => obtain ⟨_,_,e⟩ := pos; omega
  | succ h =>
    have := gap_up (h := h) b
    omega

/-- In particular, eventual vanishing of the four-column gap is impossible. -/
theorem frequent (t : Nat) (ht : 27 ≤ t) (N : Nat) (p : 0 < N) :
    N^(8*t-216) ≤ Alteration.slopeConstant t *
      ((List.range' 1 N).filter (fun h => 0 < gap h)).length^(9*t) := by
  obtain ⟨A,n,r,s,m⟩ := cubeSidon_eight_ninths_sub t ht N p
  have a : feasible N A := ⟨n,fun x hx => List.mem_range'_1.mpr (by have := r x hx; omega),s⟩
  have z := positive_count 0 N
  rw [below_twelve (by decide : 0 < 12),Nat.zero_add,Nat.zero_add] at z
  exact Nat.le_trans m (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_trans (cap a) z) _))

/-- No tail of the prefix sequence has identically zero gap. -/
theorem arbitrarily_large (l : Nat) : ∃ h, l < h ∧ 0 < gap h := by
  suffices unbounded : ∀ a b C : Nat, 0 < a →
      (∀ N : Nat, 0 < N → N^a ≤ C *
        ((List.range' 1 N).filter (fun h => 0 < gap h)).length^b) →
      ∃ h, l < h ∧ 0 < gap h from
    unbounded _ _ _ (by decide : 0 < 8 * 28 - 216) (frequent 28 (by decide))
  intro a b C pa h
  let N := C * l^b + 1
  let V := (List.range' 1 N).filter (fun h => 0 < gap h)
  apply Classical.byContradiction
  intro no
  have sub : V ⊆ List.range' 1 l := by
    intro x hx
    obtain ⟨m,r⟩ := List.mem_filter.mp hx
    have le := Nat.le_of_not_gt (fun e => no ⟨x,e,of_decide_eq_true r⟩)
    exact List.mem_range'_1.mpr ⟨(List.mem_range'_1.mp m).1,by omega⟩
  have n : V.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range'
  have len := n.length_le_of_subset sub
  rw [List.length_range'] at len
  have high : N ≤ N^a := Nat.le_pow pa
  exact Nat.not_succ_le_self (C*l^b) (Nat.le_trans high (Nat.le_trans (h N (Nat.succ_pos _))
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left len b))))

/-- For four local choices, charge their common coordinates to live columns.
Removing the common coordinates from just one list suffices. -/
theorem live_cost {h : Nat} {A B C D : List Nat}
    (a : feasible h A) (b : feasible h B) (c : feasible h C) (d : feasible h D) :
    A.length + B.length + C.length + D.length + gap h ≤
      4 * best h + (A.filter fun i => decide (i ∈ B ∧ i ∈ C ∧ i ∈ D)).length := by
  let f := fun i => decide (i ∈ B ∧ i ∈ C ∧ i ∈ D)
  have t : feasible h (A.filter fun i => !f i) :=
    ⟨a.1.sublist List.filter_sublist,List.Subset.trans List.filter_sublist.subset a.2.1,
     a.2.2.subset List.filter_sublist.subset⟩
  have g := (gap_spec h).1 _ _ _ _ t b c d (by
    intro i hi mb mc md
    have := (List.mem_filter.mp hi).2
    simp [f,mb,mc,md] at this)
  have := MinimalCover.filter_split f A
  change _ ≤ 4 * best h + (A.filter f).length
  omega

/-- An equal-length row of scales contributes the entire gap to Q.
The matching used in the test consists solely of surviving columns. -/
theorem score_row {N h : Nat} {e V : List Nat}
    (he : e ∈ rows V) (child : ∀ t ∈ e, Child N t) (len : ∀ t ∈ e, N/t = h) :
    gap h ≤ score (e.map (block N)) := by
  obtain ⟨a,_,b,_,c,_,d,_,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp he
  let T := [a,b,c,d]
  have size (t) (ht : t ∈ T) : 0 < t ∧ N/t = h := ⟨(child t ht).1.pos,len t ht⟩
  apply test_le_score
  intro A nd sub ok
  let S := fun t => sectionAt A t h
  have keep {t i} (hi : i ∈ S t) : t*i ∈ A :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  have inBlock {t i} (ht : t ∈ T) (hi : i ∈ S t) : t*i ∈ block N t := by
    rw [block,(size t ht).2]
    exact List.mem_map.mpr ⟨i,(List.mem_filter.mp hi).1,rfl⟩
  have good (t) (ht : t ∈ T) : feasible h (S t) := by
    refine ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',
      List.filter_sublist.subset,?_⟩
    have sid := ok (block N t) (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have mem {i} (hi : i ∈ S t) : t*i ∈ A.filter (fun x => x ∈ block N t) :=
      List.mem_filter.mpr ⟨keep hi,decide_eq_true (inBlock ht hi)⟩
    intro x hx y hy z hz w hw xy zw q
    have v := sid _ (mem hx) _ (mem hy) _ (mem hz) _ (mem hw)
      (Nat.mul_le_mul_left _ xy) (Nat.mul_le_mul_left _ zw) (by simp only [Nat.mul_pow,← Nat.mul_add,q])
    exact ⟨Nat.eq_of_mul_eq_mul_left (size t ht).1 v.1,Nat.eq_of_mul_eq_mul_left (size t ht).1 v.2⟩
  have ma : a ∈ T := by simp [T]
  have mb : b ∈ T := by simp [T]
  have mc : c ∈ T := by simp [T]
  have md : d ∈ T := by simp [T]
  let I := (S a).filter (fun i => decide (i ∈ S b ∧ i ∈ S c ∧ i ∈ S d))
  let col := fun i => [a*i,b*i,c*i,d*i]
  have live {i} (hi : i ∈ I) : ∀ t ∈ T, i ∈ S t := by
    obtain ⟨ha,r⟩ := List.mem_filter.mp hi
    obtain ⟨hb,hc,hd⟩ := of_decide_eq_true r
    intro t ht
    simp [T] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have row {i} (hi : i ∈ I) : col i ∈ rows A := by
    have p := (List.mem_range'_1.mp ((good a ma).2.1 (live hi a ma))).1
    refine mem_rows.mpr ⟨_,keep (live hi a ma),_,keep (live hi b mb),_,keep (live hi c mc),
      _,keep (live hi d md),⟨Nat.mul_le_mul_right _ ab,Nat.mul_le_mul_right _ cd,?_,?_⟩,rfl⟩
    · simp only [Nat.mul_pow,← Nat.add_mul,eq]
    exact fun q => ne ⟨Nat.eq_of_mul_eq_mul_right p q.1,Nat.eq_of_mul_eq_mul_right p q.2⟩
  have mt : Matching (I.map col) := by
    rw [Matching,List.pairwise_map]
    have n : I.Nodup := (good a ma).1.sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ n
    intro i j hi hj nij x hx hy
    obtain ⟨t,ht,tx⟩ := List.mem_map.mp (show x ∈ T.map (· * i) from hx)
    obtain ⟨u,hu,ux⟩ := List.mem_map.mp (show x ∈ T.map (· * j) from hy)
    have p := (List.mem_range'_1.mp ((good t ht).2.1 (live hi t ht))).1
    have bound (v) (hv : v ∈ T) {k} (hk : k ∈ S v) : v*k ≤ N := by
      rw [Nat.mul_comm]
      apply (Nat.le_div_iff_mul_le (size v hv).1).mp
      rw [(size v hv).2]
      have := List.mem_range'_1.mp ((good v hv).2.1 hk)
      omega
    have tu := (child t ht).unique (child u hu)
      (Nat.mul_pos (size t ht).1 p) (bound t ht (live hi t ht))
      (Nat.dvd_mul_right _ _) ⟨j,tx.trans ux.symm⟩
    subst u
    exact nij (Nat.eq_of_mul_eq_mul_left (size t ht).1 (tx.trans ux.symm))
  refine ⟨I.map col,mt,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact row hi
  · intro e he U hu all
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,hx,y,hy,z,hz,w,hw,⟨xy,zw,q,bad⟩,mem⟩ := mem_rows.mp (row hi)
    have mem' {v} (h : v ∈ A) (m : v ∈ [x,y,z,w]) : v ∈ A.filter (fun x => x ∈ U) :=
      List.mem_filter.mpr ⟨h,decide_eq_true (all (by rw [mem]; exact m))⟩
    exact bad (ok U hu _ (mem' hx (by simp)) _ (mem' hy (by simp))
      _ (mem' hz (by simp)) _ (mem' hw (by simp)) xy zw q)
  have cover : A ⊆ T.flatMap (fun t => (S t).map (t * ·)) := by
    intro x hx
    obtain ⟨B,hB,m⟩ := List.mem_flatten.mp (sub hx)
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hB
    rw [block,(size t ht).2] at m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨hi,decide_eq_true hx⟩,rfl⟩⟩
  have le := nd.length_le_of_subset cover
  simp only [T,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    List.length_map] at le
  have cost (t) (ht : t ∈ T) : opt (block N t) = best h := by rw [block_opt (size t ht).1,(size t ht).2]
  have r : (S a).length + (S b).length + (S c).length + (S d).length + gap h ≤
      4*best h + I.length := live_cost (good a ma) (good b mb) (good c mc) (good d md)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost a ma,cost b mb,
    cost c mc,cost d md,List.length_map]
  omega

/-- The gap prices add, leaving the full matching score on unused parts.
The rows may use different common lengths. -/
theorem packed {N : Nat} {R S : List (List Nat)} {E : List (Nat × List Nat)}
    (valid : ∀ r ∈ E, r.2 ∈ rows (children N) ∧ ∀ t ∈ r.2, Child N t ∧ N/t = r.1)
    (ns : S.flatten.Nodup)
    (parts : (E.flatMap (fun r => r.2.map (block N)) ++ R).Perm S) :
    Half.sum E (fun r => gap r.1) + score R ≤ score S := by
  apply Nat.le_trans _ (Switches.score_perm parts)
  have dn := parts.flatten.nodup_iff.mpr ns
  clear parts ns S
  induction E with
  | nil => simp [Half.sum]
  | cons r E ih =>
    rw [List.flatMap_cons,List.append_assoc] at dn ⊢
    obtain ⟨v,h⟩ := valid r (.head _)
    have g := score_row v (fun _ u => (h _ u).1) (fun _ u => (h _ u).2)
    have a := Switches.score_append _ _ dn
    rw [List.flatten_append] at dn
    have b := ih (fun _ u => valid _ (.tail _ u)) (List.nodup_append.mp dn).2.1
    rw [Half.sum,List.map_cons,List.sum_cons,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add g b) a

/-- At least m disjoint scale rows at each increase from l to l+k force
at least m times the increase in the single-list optimum, even if the
internal structure at all those lengths is unknown. -/
theorem jump_bound {N l k m : Nat} {R S : List (List Nat)}
    (W : Nat → List (List Nat))
    (many : ∀ h ∈ jumps l k, m ≤ (W h).length)
    (valid : ∀ h ∈ jumps l k, ∀ e ∈ W h,
      e ∈ rows (children N) ∧ ∀ t ∈ e, Child N t ∧ N/t = h)
    (ns : S.flatten.Nodup)
    (parts : (((jumps l k).flatMap (fun h => (W h).map (fun e => (h,e)))).flatMap
      (fun r => r.2.map (block N)) ++ R).Perm S) :
    (best (l+k) - best l) * m + score R ≤ score S := by
  let E := fun h => (W h).map (fun e => (h,e))
  have p := packed (N := N) (E := (jumps l k).flatMap E) (by
    intro r hr
    obtain ⟨h,hh,mem⟩ := List.mem_flatMap.mp hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact valid h hh e he) ns parts
  have large (h) (hh : h ∈ jumps l k) : m ≤ Half.sum (E h) (fun r => gap r.1) := by
    have pos : 0 < gap h := by
      obtain ⟨i,b⟩ := List.mem_filter.mp hh
      obtain ⟨j,_,hj⟩ := List.mem_range'.mp i
      cases h with
      | zero => omega
      | succ h =>
        have := gap_up (h := h) (of_decide_eq_true b)
        omega
    have u := Half.mono (L := E h) (f := fun _ => 1) (g := fun r => gap r.1) (by
      intro r hr
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      exact pos)
    rw [Half.const,Nat.mul_one,show (E h).length = (W h).length from List.length_map _] at u
    exact Nat.le_trans (many h hh) u
  have a := Half.mono (L := jumps l k) large
  rw [Half.const] at a
  have eq (L : List Nat) : Half.sum L (fun h => Half.sum (E h) (fun r => gap r.1)) =
      Half.sum (L.flatMap E) (fun r => gap r.1) := by
    induction L with
    | nil => rfl
    | cons h L ih =>
      simp only [Half.sum,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,
        List.sum_cons] at ih ⊢
      rw [ih]
  rw [eq] at a
  rw [← jump_count,Nat.add_sub_cancel_left]
  exact Nat.le_trans (Nat.add_le_add_right a _) p

end
end PrefixTree.Increments

namespace PrefixTree.OddCycle
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover
noncomputable section

/-! ## Round 114. The odd-cycle obstruction, abstractly.

`Switches.exact_loss` certifies `excess cells = 1` for the concrete triangle at
`N = 4500000` using a global 42-point witness. The theorems below replace that
global certificate by local data: cyclically arranged blocks, each losing at most
one coordinate locally, two marked coordinates per block, and for each edge of the
cycle two crossing rows whose other coordinates are auxiliary singleton parts.
An odd cycle then forces one extra deletion. All hypotheses are local and
decidable, so longer cycles are reachable without computing the joint optimum. -/

/-- No two-colouring of an odd cycle alternates along every edge. -/
theorem no_alternation {m : Nat} (p : Nat → Bool) (hm : m % 2 = 1)
    (step : ∀ v < m, p ((v + 1) % m) = !p v) : False := by
  have pos : 0 < m := by omega
  have key : ∀ j < m, p j = (if j % 2 = 0 then p 0 else !p 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt hj
      have s := step j (by omega)
      rw [e] at s
      rw [s, ih (by omega)]
      have par : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases par with hp | hp
      · have e2 : (j + 1) % 2 = 1 := by omega
        simp [hp, e2]
      · have e2 : (j + 1) % 2 = 0 := by omega
        simp [hp, e2]
  have last := key (m - 1) (by omega)
  have e : (m - 1) % 2 = 0 := by omega
  rw [e] at last
  simp only [reduceIte] at last
  have s := step (m - 1) (by omega)
  have mm : (m - 1 + 1) % m = 0 := by
    have : m - 1 + 1 = m := by omega
    simp [this]
  rw [mm, last] at s
  cases h : p 0 <;> rw [h] at s <;> simp at s

variable {A U W : List Nat}

/-- Two members of `U` outside a nodup sublist `W` cost two. -/
private theorem two_missing (nd : W.Nodup) (sub : W ⊆ U) {x y : Nat}
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) (nx : x ∉ W) (ny : y ∉ W) :
    W.length + 2 ≤ U.length := by
  have n : (x :: y :: W).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨ny, nd⟩⟩
    simp only [List.mem_cons]
    rintro (rfl | h)
    · exact ne rfl
    · exact nx h
  have := n.length_le_of_subset (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact sub hz)
  simpa using this

/-- A pointwise bound that is tight in the sum is tight everywhere. -/
private theorem tight {α : Type} {L : List α} {f g : α → Nat}
    (le : ∀ x ∈ L, f x ≤ g x) (sum : Half.sum L g ≤ Half.sum L f) :
    ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [Half.sum, List.map_cons, List.sum_cons] at sum
    have hx := le x (.head _)
    have tail : Half.sum L f ≤ Half.sum L g := Half.mono (fun y hy => le y (.tail _ hy))
    have eqx : f x = g x := by
      simp only [Half.sum] at tail
      omega
    have eqs : Half.sum L g ≤ Half.sum L f := by
      simp only [Half.sum] at tail ⊢
      omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact eqx
    · exact ih (fun z hz => le z (.tail _ hz)) eqs y hy

private theorem opt_singleton (s : Nat) : opt [s] = 1 := by
  obtain ⟨nd, sub, _, mx⟩ := Classical.choose_spec (cubeSidon_maximum [s])
  have lo : 1 ≤ opt [s] := by
    have h1 := mx [s] (by simp) (by simp) (by
      intro a ha b hb c hc d hd _ _ eq
      simp only [List.mem_singleton] at ha hb hc hd
      subst ha; subst hb; subst hc; subst hd
      exact ⟨rfl, rfl⟩)
    simpa [opt] using h1
  have hi : opt [s] ≤ 1 := by
    have h2 := nd.length_le_of_subset sub
    simpa [opt] using h2
  omega

/-- The marked coordinates of the cyclic blocks, the auxiliary singletons and the
crossing rows force one unit of excess whenever the cycle has odd length. -/
theorem cycle_excess {m : Nat} {B S : List (List Nat)} {a b : Nat → Nat}
    (hm : m % 2 = 1)
    (sing : ∀ U ∈ S, ∃ s, U = [s])
    (mark : ∀ v < m, ∃ U ∈ B, a v ∈ U ∧ b v ∈ U ∧ a v ≠ b v ∧ U.length ≤ opt U + 1)
    (edgeA : ∀ v < m, ∃ e ∈ rows (B ++ S).flatten, a v ∈ e ∧ a ((v + 1) % m) ∈ e ∧
      ∀ x ∈ e, x = a v ∨ x = a ((v + 1) % m) ∨ x ∈ S.flatten)
    (edgeB : ∀ v < m, ∃ e ∈ rows (B ++ S).flatten, b v ∈ e ∧ b ((v + 1) % m) ∈ e ∧
      ∀ x ∈ e, x = b v ∨ x = b ((v + 1) % m) ∨ x ∈ S.flatten) :
    opt (B ++ S).flatten + 1 ≤ ((B ++ S).map opt).sum := by
  classical
  have pos : 0 < m := by omega
  rcases Nat.lt_or_ge (opt (B ++ S).flatten) (((B ++ S).map opt).sum) with h | h
  · omega
  exfalso
  obtain ⟨nA, subA, sidA, mxA⟩ := Classical.choose_spec (cubeSidon_maximum (B ++ S).flatten)
  let A := Classical.choose (cubeSidon_maximum (B ++ S).flatten)
  have lenA : A.length = opt (B ++ S).flatten := rfl
  -- every part is at its local optimum
  have cap : ∀ U ∈ B ++ S, (A.filter fun x => x ∈ U).length ≤ opt U := by
    intro U _
    refine (Classical.choose_spec (cubeSidon_maximum U)).2.2.2 _
      (nA.sublist List.filter_sublist) (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      (sidA.subset (fun _ hx => List.filter_sublist.subset hx))
  have cover : A.length ≤ Half.sum (B ++ S) (fun U => (A.filter fun x => x ∈ U).length) := by
    have s : A ⊆ (B ++ S).flatMap (fun U => A.filter fun x => x ∈ U) := by
      intro x hx
      obtain ⟨U, hu, hxu⟩ := List.mem_flatten.mp (subA hx)
      exact List.mem_flatMap.mpr ⟨U, hu, List.mem_filter.mpr ⟨hx, decide_eq_true hxu⟩⟩
    have c := nA.length_le_of_subset s
    rw [List.length_flatMap] at c
    exact c
  have eqs : ∀ U ∈ B ++ S, (A.filter fun x => x ∈ U).length = opt U := by
    refine tight cap ?_
    simp only [Half.sum] at cover ⊢
    omega
  -- the auxiliary singletons all survive
  have keep : ∀ x ∈ S.flatten, x ∈ A := by
    intro x hx
    obtain ⟨U, hu, hxu⟩ := List.mem_flatten.mp hx
    obtain ⟨s, rfl⟩ := sing U hu
    have hxs : x = s := by simpa using hxu
    have hcnt := eqs [s] (List.mem_append_right _ hu)
    rw [opt_singleton] at hcnt
    have hp : 0 < (A.filter fun y => y ∈ [s]).length := by omega
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hp
    obtain ⟨ya, ys⟩ := List.mem_filter.mp hy
    have hys : y = s := by simpa using of_decide_eq_true ys
    rw [hxs, ← hys]
    exact ya
  -- a row inside A is impossible
  have norow : ∀ e ∈ rows (B ++ S).flatten, ¬ (∀ x ∈ e, x ∈ A) := by
    intro e he all
    obtain ⟨p, _, q, _, r, _, s, _, ⟨pq, rs, eq, ne⟩, rfl⟩ := mem_rows.mp he
    exact ne (sidA p (all _ (by simp)) q (all _ (by simp)) r (all _ (by simp))
      s (all _ (by simp)) pq rs eq)
  -- at most one marked coordinate of a block is deleted
  have one : ∀ v < m, a v ∈ A ∨ b v ∈ A := by
    intro v hv
    obtain ⟨U, hu, ha, hb, ne, le⟩ := mark v hv
    by_cases ha' : a v ∈ A
    · exact Or.inl ha'
    by_cases hb' : b v ∈ A
    · exact Or.inr hb'
    exfalso
    have na : a v ∉ A := ha'
    have nb : b v ∉ A := hb'
    have sub : (A.filter fun x => x ∈ U) ⊆ U :=
      fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have nax : a v ∉ (A.filter fun x => x ∈ U) := fun hx => na (List.filter_sublist.subset hx)
    have nbx : b v ∉ (A.filter fun x => x ∈ U) := fun hx => nb (List.filter_sublist.subset hx)
    have := two_missing (nA.sublist List.filter_sublist) sub ha hb ne nax nbx
    rw [eqs U (List.mem_append_left _ hu)] at this
    omega
  -- an edge never keeps both of its two coordinates of the same label
  have edge_ne : ∀ (c : Nat → Nat),
      (∀ v < m, ∃ e ∈ rows (B ++ S).flatten, c v ∈ e ∧ c ((v + 1) % m) ∈ e ∧
        ∀ x ∈ e, x = c v ∨ x = c ((v + 1) % m) ∨ x ∈ S.flatten) →
      ∀ v < m, ¬ (c v ∈ A ∧ c ((v + 1) % m) ∈ A) := by
    intro c hc v hv ⟨h1, h2⟩
    obtain ⟨e, he, _, _, inside⟩ := hc v hv
    refine norow e he (fun x hx => ?_)
    rcases inside x hx with rfl | rfl | hs
    · exact h1
    · exact h2
    · exact keep x hs
  have na := edge_ne a edgeA
  have nb := edge_ne b edgeB
  -- the resulting bit alternates along the cycle
  refine no_alternation (m := m) (fun v => decide (a v ∈ A)) hm ?_
  intro v hv
  have hw : (v + 1) % m < m := Nat.mod_lt _ pos
  by_cases hav : a v ∈ A
  · have : a ((v + 1) % m) ∉ A := fun h => na v hv ⟨hav, h⟩
    simp [hav, this]
  · have hbv : b v ∈ A := (one v hv).resolve_left hav
    have : a ((v + 1) % m) ∈ A := by
      rcases one ((v + 1) % m) hw with h | h
      · exact h
      · exact absurd ⟨hbv, h⟩ (nb v hv)
    simp [hav, this]

/-- Packaged form: one unit of excess and one unit of matching score. -/
theorem cycle_loss {m : Nat} {B S : List (List Nat)} {a b : Nat → Nat}
    (hm : m % 2 = 1)
    (sing : ∀ U ∈ S, ∃ s, U = [s])
    (mark : ∀ v < m, ∃ U ∈ B, a v ∈ U ∧ b v ∈ U ∧ a v ≠ b v ∧ U.length ≤ opt U + 1)
    (edgeA : ∀ v < m, ∃ e ∈ rows (B ++ S).flatten, a v ∈ e ∧ a ((v + 1) % m) ∈ e ∧
      ∀ x ∈ e, x = a v ∨ x = a ((v + 1) % m) ∨ x ∈ S.flatten)
    (edgeB : ∀ v < m, ∃ e ∈ rows (B ++ S).flatten, b v ∈ e ∧ b ((v + 1) % m) ∈ e ∧
      ∀ x ∈ e, x = b v ∨ x = b ((v + 1) % m) ∨ x ∈ S.flatten) :
    1 ≤ excess (B ++ S) ∧ 1 ≤ score (B ++ S) := by
  have h := cycle_excess hm sing mark edgeA edgeB
  have e : 1 ≤ excess (B ++ S) := by
    unfold excess
    omega
  have := (score_bounds (B ++ S)).2
  exact ⟨e, by omega⟩

/-! ### Validation: the R113 triangle, with no global witness -/

/-- `[1,…,14]` minus `12` is cube-Sidon, hence `best 14 ≥ 13`. -/
theorem best_14 : 13 ≤ best 14 := by
  have sid : IsCubeSidon [1,2,3,4,5,6,7,8,9,10,11,13,14] :=
    SortCheck.sidon_of_check 8 (by decide +kernel) (by decide +kernel)
  have h := (Classical.choose_spec (cubeSidon_maximum (List.range' 1 14))).2.2.2
    [1,2,3,4,5,6,7,8,9,10,11,13,14] (by decide) (by decide) sid
  simpa [best, opt] using h

theorem best_12 : 11 ≤ best 12 := by
  have sid : IsCubeSidon [1,2,3,4,5,6,7,8,9,10,11] :=
    SortCheck.sidon_of_check 8 (by decide +kernel) (by decide +kernel)
  have h := (Classical.choose_spec (cubeSidon_maximum (List.range' 1 12))).2.2.2
    [1,2,3,4,5,6,7,8,9,10,11] (by decide) (by decide) sid
  simpa [best, opt] using h

/-- The three block scales of the R113 triangle, cyclically. -/
def tri : Nat → Nat := fun v => [304721,312751,363439].getD (v % 3) 0

def triB : List (List Nat) :=
  [block 4500000 304721, block 4500000 312751, block 4500000 363439]

def triS : List (List Nat) :=
  [[349272],[388080],[3500280],[3889200],[3816288],[4240320]]

theorem tri_loss : 1 ≤ excess (triB ++ triS) ∧ 1 ≤ score (triB ++ triS) := by
  refine cycle_loss (m := 3) (a := fun v => 9 * tri v) (b := fun v => 10 * tri v)
    (by decide)
    (by intro U hu
        simp only [triS, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_, rfl⟩) ?_ ?_ ?_
  · intro v hv
    have opts : ∀ t : Nat, 0 < t → opt (block 4500000 t) = best (4500000 / t) :=
      fun t ht => block_opt ht 4500000
    have l0 := opts 304721 (by decide)
    have l1 := opts 312751 (by decide)
    have l2 := opts 363439 (by decide)
    have b14 := best_14
    have b12 := best_12
    have e0 : (4500000 : Nat) / 304721 = 14 := by decide
    have e1 : (4500000 : Nat) / 312751 = 14 := by decide
    have e2 : (4500000 : Nat) / 363439 = 12 := by decide
    rw [e0] at l0; rw [e1] at l1; rw [e2] at l2
    have len : ∀ t : Nat, (block 4500000 t).length = 4500000 / t := by
      intro t; simp [block]
    have v3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases v3 with rfl | rfl | rfl
    · exact ⟨block 4500000 304721, by simp [triB], by decide, by decide, by decide,
        by rw [len, e0, l0]; omega⟩
    · exact ⟨block 4500000 312751, by simp [triB], by decide, by decide, by decide,
        by rw [len, e1, l1]; omega⟩
    · exact ⟨block 4500000 363439, by simp [triB], by decide, by decide, by decide,
        by rw [len, e2, l2]; omega⟩
  · intro v hv
    have v3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases v3 with rfl | rfl | rfl
    · exact ⟨[349272,3500280,2742489,2814759], mem_rows.mpr
        ⟨_, by decide, _, by decide, _, by decide, _, by decide, by decide, rfl⟩,
        by decide, by decide, by decide⟩
    · exact ⟨[2814759,3816288,3270951,3500280], mem_rows.mpr
        ⟨_, by decide, _, by decide, _, by decide, _, by decide, by decide, rfl⟩,
        by decide, by decide, by decide⟩
    · exact ⟨[349272,3816288,2742489,3270951], mem_rows.mpr
        ⟨_, by decide, _, by decide, _, by decide, _, by decide, by decide, rfl⟩,
        by decide, by decide, by decide⟩
  · intro v hv
    have v3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases v3 with rfl | rfl | rfl
    · exact ⟨[388080,3889200,3047210,3127510], mem_rows.mpr
        ⟨_, by decide, _, by decide, _, by decide, _, by decide, by decide, rfl⟩,
        by decide, by decide, by decide⟩
    · exact ⟨[3127510,4240320,3634390,3889200], mem_rows.mpr
        ⟨_, by decide, _, by decide, _, by decide, _, by decide, by decide, rfl⟩,
        by decide, by decide, by decide⟩
    · exact ⟨[388080,4240320,3047210,3634390], mem_rows.mpr
        ⟨_, by decide, _, by decide, _, by decide, _, by decide, by decide, rfl⟩,
        by decide, by decide, by decide⟩

/-! ### From local certificates to the root score -/

/-- Dilating a whole system preserves a unit of excess. -/
theorem dilate_loss {d : Nat} (hd : 0 < d) {R : List (List Nat)} (h : 1 ≤ excess R) :
    1 ≤ excess (R.map (List.map (d * ·))) := by
  have eq : ((R.map (List.map (d * ·))).map opt) = R.map opt :=
    (List.map_map ..).trans (List.map_congr_left (fun U _ => opt_dilate hd U))
  have flat : (R.map (List.map (d * ·))).flatten = R.flatten.map (d * ·) :=
    List.map_flatten.symm
  rw [excess, eq, flat, opt_dilate hd]
  exact h

private theorem partition_nd (n : Nat) : (partition n).flatten.Nodup := by
  let W := (List.range' 1 n).filter (fun x => decide (x ∉ (blocks n).flatten))
  have eq : (W.map (fun x => [x])).flatten = W := by
    generalize W = X
    induction X with
    | nil => rfl
    | cons x X ih => simp [ih]
  change ((W.map (fun x => [x]) ++ blocks n).flatten).Nodup
  rw [List.flatten_append, eq]
  refine List.nodup_append.mpr ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',
    (union_spec n).1, ?_⟩
  rintro x hx _ hy rfl
  exact of_decide_eq_true (List.mem_filter.mp hx).2 hy

/-- Every disjoint group with a unit of excess — in particular every odd cycle
certified by `cycle_loss` — contributes one unit to the root score, hence to the
telescoping loss. No optimality of the local choices and no joint witness is used. -/
theorem root_cycles {N : Nat} {G : List (List (List Nat))} {R : List (List Nat)}
    (each : ∀ U ∈ G, 1 ≤ excess U)
    (parts : (G.flatten ++ R).Perm (partition N)) :
    G.length + score R ≤ score (partition N) ∧ score (partition N) ≤ loss best N := by
  have b := Switches.groups (G := G) (R := R)
    (parts.flatten.nodup_iff.mpr (partition_nd N)) (fun U hu => by
      have := each U hu
      omega)
  exact ⟨Nat.le_trans b (Switches.score_perm parts), (loss_matching N).1⟩

end
end PrefixTree.OddCycle

namespace PrefixTree.OddCycle
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover MinimalCover
noncomputable section
open Classical

/-! ### Simultaneous odd cycles on shared parts

A request is a list of points in one part. Its failure means that all
of them were deleted. A test can have many requests in the same part.
A local certificate uses the optimum after simultaneous deletions.
The disjointness needed for the score concerns only the supports of
possible live rows. -/

structure Test where
  sites : List Nat
  requests : List (List Nat)

def fails (c : Test) (U A : List Nat) : Prop :=
  ∃ D ∈ c.requests, D ⊆ U ∧ ∀ x ∈ D, x ∉ A

def Valid (c : Test) (R : List (List Nat)) : Prop :=
  ∀ A : List Nat, (∀ U ∈ R, ¬ fails c U A) → ∃ e ∈ rows A, e ⊆ c.sites

/-- Only one local optimization problem per union of failed requests
in the part is needed, even for arbitrarily many tests sharing it. -/
def Local (C : List Test) (U : List Nat) (slack : Nat) : Prop :=
  ∀ D : List Nat, D ⊆ U →
    (∀ x ∈ D, ∃ c ∈ C, ∃ W ∈ c.requests, x ∈ W ∧ W ⊆ D) →
    opt (U.filter fun x => x ∉ D) +
      Half.sum C (fun c => if ∃ W ∈ c.requests, W ⊆ D then 1 else 0) ≤ opt U + slack

variable {R : List (List Nat)} {C : List Test} {U A : List Nat} {s : Nat}

theorem Local.pay (h : Local C U s) (nd : A.Nodup)
    (ok : IsCubeSidon (A.filter fun x => x ∈ U)) :
    (A.filter fun x => x ∈ U).length +
      Half.sum C (fun c => if fails c U A then 1 else 0) ≤ opt U + s := by
  let D := U.filter fun x => decide (∃ c ∈ C, ∃ W ∈ c.requests,
    x ∈ W ∧ W ⊆ U ∧ ∀ y ∈ W, y ∉ A)
  have incl (c) (hc : c ∈ C) (W) (hw : W ∈ c.requests) (sub : W ⊆ U)
      (out : ∀ y ∈ W, y ∉ A) : W ⊆ D :=
    fun x hx => List.mem_filter.mpr ⟨sub hx,decide_eq_true ⟨c,hc,W,hw,hx,sub,out⟩⟩
  have b := h D List.filter_sublist.subset (by
    intro x hx
    obtain ⟨c,hc,W,hw,m,sub,out⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
    exact ⟨c,hc,W,hw,m,incl c hc W hw sub out⟩)
  apply Nat.le_trans _ b
  apply Nat.add_le_add
  · refine (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _
      (nd.sublist List.filter_sublist) ?_ ok
    intro x hx
    obtain ⟨ha,hu⟩ := List.mem_filter.mp hx
    refine List.mem_filter.mpr ⟨of_decide_eq_true hu,decide_eq_true ?_⟩
    intro hd
    obtain ⟨_,_,_,_,m,_,out⟩ := of_decide_eq_true (List.mem_filter.mp hd).2
    exact out x m ha
  · apply Half.mono
    intro c hc
    split
    · rename_i e
      obtain ⟨W,hw,sub,out⟩ := e
      simp only [ite_eq_left (show ∃ W ∈ c.requests, W ⊆ D from ⟨W,hw,incl c hc W hw sub out⟩), Nat.le_refl]
    · exact Nat.zero_le _

/-- The parity test works in arbitrary parts, including its auxiliary sites. -/
theorem valid_cycle {c : Test} {m : Nat} {a b : Nat → Nat} {aux : List Nat}
    (odd : m % 2 = 1)
    (pair : ∀ v < m, [a v,b v] ∈ c.requests ∧ ∃ U ∈ R, a v ∈ U ∧ b v ∈ U)
    (single : ∀ x ∈ aux, [x] ∈ c.requests ∧ x ∈ R.flatten)
    (edge : ∀ z ∈ [a,b], ∀ v < m, ∃ e ∈ rows c.sites,
       ∀ x ∈ e, x = z v ∨ x = z ((v+1)%m) ∨ x ∈ aux) :
    Valid c R := by
  intro A h
  have keep (x) (hx : x ∈ aux) : x ∈ A := by
    obtain ⟨req,mem⟩ := single x hx
    obtain ⟨U,hu,mx⟩ := List.mem_flatten.mp mem
    exact Classical.byContradiction fun no =>
      h U hu ⟨[x],req,by simp [mx],by simp [no]⟩
  have one (v) (hv : v < m) : a v ∈ A ∨ b v ∈ A := by
    obtain ⟨req,U,hu,ha,hb⟩ := pair v hv
    by_cases t : a v ∈ A
    · exact .inl t
    exact .inr (Classical.byContradiction fun no =>
      h U hu ⟨[a v,b v],req,by simp [ha,hb],by simp [t,no]⟩)
  apply Classical.byContradiction
  intro none
  have forbid (z) (hz : z ∈ [a,b]) (v) (hv : v < m)
      (i : z v ∈ A) (j : z ((v+1)%m) ∈ A) : False := by
    obtain ⟨e,he,all⟩ := edge z hz v hv
    have inA (x) (hx : x ∈ e) : x ∈ A := by
      rcases all x hx with rfl|rfl|ha
      · exact i
      · exact j
      · exact keep _ ha
    obtain ⟨p,hp,q,hq,r,hr,s,hs,k,rfl⟩ := mem_rows.mp he
    exact none ⟨_,mem_rows.mpr ⟨_,inA p (by simp),_,inA q (by simp),_,inA r (by simp),
      _,inA s (by simp),k,rfl⟩,by simp [hp,hq,hr,hs]⟩
  apply no_alternation (fun v => decide (a v ∈ A)) odd
  intro v hv
  have hw : (v+1)%m < m := Nat.mod_lt _ (by omega)
  by_cases t : a v ∈ A
  · have u : a ((v+1)%m) ∉ A := forbid a (.head _) v hv t
    simp [t,u]
  · have u : a ((v+1)%m) ∈ A := (one _ hw).resolve_right
      (forbid b (.tail _ (.head _)) v hv ((one v hv).resolve_left t))
    simp [t,u]

private theorem term_le {α : Type} {L : List α} {x : α} (f : α → Nat) (hx : x ∈ L) :
    f x ≤ Half.sum L f := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rw [Half.sum,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left_of_le (ih h)

private theorem collect (A : List Nat)
    (valid : ∀ c ∈ C, Valid c R)
    (dis : C.Pairwise fun c d => ∀ x ∈ c.sites, x ∉ d.sites) :
    ∃ P, Matching P ∧ P ⊆ rows A ∧ (∀ e ∈ P, ∃ c ∈ C, e ⊆ c.sites) ∧
      C.length ≤ P.length + Half.sum C (fun c =>
        Half.sum R fun U => if fails c U A then 1 else 0) := by
  induction C with
  | nil => exact ⟨[],List.Pairwise.nil,by simp,by simp,by simp⟩
  | cons c C ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp dis
    obtain ⟨P,m,r,foot,b⟩ := ih (fun d hd => valid d (.tail _ hd)) tail
    have more (e) (he : e ∈ P) : ∃ d ∈ c::C, e ⊆ d.sites := by
      obtain ⟨d,u,v⟩ := foot e he
      exact ⟨d,.tail _ u,v⟩
    by_cases hit : ∃ U ∈ R, fails c U A
    · have pay : 1 ≤ Half.sum R (fun U => if fails c U A then 1 else 0) := by
        obtain ⟨U,hu,q⟩ := hit
        simpa only [q,↓reduceIte] using term_le (fun V => if fails c V A then 1 else 0) hu
      refine ⟨P,m,r,more,?_⟩
      simp only [Half.sum,List.map_cons,List.sum_cons,List.length_cons] at b pay ⊢
      omega
    · obtain ⟨e,he,sub⟩ := valid c (.head _) A (fun U hu q => hit ⟨U,hu,q⟩)
      refine ⟨e::P,List.pairwise_cons.mpr ⟨?_,m⟩,List.cons_subset.mpr ⟨he,r⟩,?_,?_⟩
      · intro f hf x hx hy
        obtain ⟨d,hd,fd⟩ := foot f hf
        exact head d hd x (sub hx) (fd hy)
      · intro f hf
        rcases List.mem_cons.mp hf with rfl|u
        · exact ⟨c,.head _,sub⟩
        · exact more _ u
      · simp only [Half.sum,List.map_cons,List.sum_cons,List.length_cons] at b ⊢
        omega

/-- No multiplicative loss from converting the result to matching score.
Only possible rows of different tests need disjoint supports. -/
theorem packed {slack : List Nat → Nat}
    (valid : ∀ c ∈ C, Valid c R)
    (dis : C.Pairwise fun c d => ∀ x ∈ c.sites, x ∉ d.sites)
    (pay : ∀ U ∈ R, Local C U (slack U)) :
    C.length ≤ score R + Half.sum R slack := by
  suffices C.length - Half.sum R slack ≤ score R by omega
  apply test_le_score
  intro A nd sub ok
  obtain ⟨P,m,r,_,b⟩ := collect A valid dis
  refine ⟨P,m,r,?_,?_⟩
  · intro e he U hu all
    obtain ⟨a,ha,b,hb,c,hc,d,hd,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp (r he)
    have mem {x} (h : x ∈ A) (m : x ∈ [a,b,c,d]) : x ∈ A.filter (fun y => y ∈ U) :=
      List.mem_filter.mpr ⟨h,decide_eq_true (all m)⟩
    exact ne (ok U hu _ (mem ha (by simp)) _ (mem hb (by simp)) _ (mem hc (by simp))
      _ (mem hd (by simp)) ab cd eq)
  · have incl : A ⊆ R.flatMap (fun U => A.filter fun x => x ∈ U) := by
      intro x hx
      obtain ⟨U,hu,h⟩ := List.mem_flatten.mp (sub hx)
      exact List.mem_flatMap.mpr ⟨U,hu,List.mem_filter.mpr ⟨hx,decide_eq_true h⟩⟩
    have l := nd.length_le_of_subset incl
    rw [List.length_flatMap] at l
    have t := Half.mono (L := R) (fun U hu => (pay U hu).pay nd (ok U hu))
    rw [Half.add,Half.add,Half.transpose] at t
    simp only [Half.sum] at b t ⊢
    omega

/-- For a fixed part the union test is also necessary for the uniform
local charge. It even gives the least possible slack. -/
theorem local_iff : Local C U s ↔
    ∀ A : List Nat, A.Nodup → A ⊆ U → IsCubeSidon A →
      A.length + Half.sum C (fun c => if fails c U A then 1 else 0) ≤ opt U + s := by
  constructor
  · intro l A nd sub ok
    have eq : (A.filter fun x => x ∈ U) = A :=
      List.filter_eq_self.mpr fun _ h => decide_eq_true (sub h)
    simpa only [eq] using l.pay nd (by rw [eq]; exact ok)
  · intro bound D du _
    let V := U.filter fun x => x ∉ D
    let B := Classical.choose (cubeSidon_maximum V)
    obtain ⟨nb,sub,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum V)
    have paid := bound B nb (List.Subset.trans sub List.filter_sublist.subset) sid
    apply Nat.le_trans _ paid
    refine Nat.add_le_add (Nat.le_refl _) (Half.mono ?_)
    intro c _
    split
    · rename_i h
      obtain ⟨W,hw,wd⟩ := h
      have fail : fails c U B := by
        refine ⟨W,hw,List.Subset.trans wd du,?_⟩
        intro x hx mem
        exact of_decide_eq_true (List.mem_filter.mp (sub mem)).2 (wd hx)
      simp [fail]
    · exact Nat.zero_le _

/-- At the root, retain the matching score of all unused parts. -/
theorem packed_root {N : Nat} {rest : List (List Nat)} {slack : List Nat → Nat}
    (valid : ∀ c ∈ C, Valid c R)
    (dis : C.Pairwise fun c d => ∀ x ∈ c.sites, x ∉ d.sites)
    (pay : ∀ U ∈ R, Local C U (slack U))
    (parts : (R ++ rest).Perm (partition N)) :
    C.length + score rest ≤ score (partition N) + Half.sum R slack ∧
    score (partition N) ≤ loss best N := by
  have b := packed valid dis pay
  have t := Switches.score_append R rest (parts.flatten.nodup_iff.mpr (partition_nd N))
  have p := Switches.score_perm parts
  exact ⟨by omega,(loss_matching N).1⟩

end
end PrefixTree.OddCycle

namespace PrefixTree.OddCycle
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover
noncomputable section

/-! A seven-cycle, using the up and down steps of R113 once each.
Each quadruple is listed before multiplication by 9 or 10. -/
namespace Seven
def N := 17641984900500000
def scales7 := [1191412541622617,1222808614453927,1226121871025839,1424841188945071,
                 1422129745016791,1192367351966249,1194640729081169]
def t (v : Nat) := scales7.getD v 0
def B := scales7.map (block N)
abbrev Data := Nat × Nat × Nat × Nat
def links : List Data := [
  (151733349245016,1520617764078840,1191412541622617,1222808614453927),
  (4575449551688,1226121871025839,246088187525702,1222808614453927),
  (1226121871025839,1662392475850848,1424841188945071,1524737948333880),
  (192828854032846,1424841188945071,287051530540576,1422129745016791),
  (151854949921752,1659228976634208,1192367351966249,1422129745016791),
  (161675002489394,1194640729081169,240674857232864,1192367351966249),
  (4457973157048,1194640729081169,239769780403642,1191412541622617)]
def endpoints (q : Nat) (r : Data) := [q*r.1,q*r.2.1,q*r.2.2.1,q*r.2.2.2]
def S := ([9,10].flatMap fun q => links.flatMap fun r =>
  (endpoints q r).filter fun x => !(scales7.map (q * ·)).contains x).map fun x => [x]

def check (q v : Nat) (r : Data) : Bool :=
  let a := q*r.1
  let b := q*r.2.1
  let c := q*r.2.2.1
  let d := q*r.2.2.2
  decide (a ≤ b ∧ c ≤ d ∧ a^3+b^3 = c^3+d^3 ∧ ¬(a = c ∧ b = d)) &&
  decide (q*t v ∈ endpoints q r ∧ q*t ((v+1)%7) ∈ endpoints q r) &&
  decide (∀ x ∈ endpoints q r, x = q*t v ∨ x = q*t ((v+1)%7) ∨ x ∈ S.flatten)

private theorem checked : ∀ q ∈ [9,10], ∀ v ∈ List.range 7,
    check q v (links.getD v (0,0,0,0)) = true := by decide +kernel

private theorem marks (v : Nat) (hv : v < 7) :
    ∃ U ∈ B, 9*t v ∈ U ∧ 10*t v ∈ U ∧ 9*t v ≠ 10*t v ∧ U.length ≤ opt U + 1 := by
  have data : ∀ i ∈ List.range 7, t i ∈ scales7 ∧ 0 < t i ∧ (N/t i = 12 ∨ N/t i = 14) :=
    by decide +kernel
  obtain ⟨m,p,h⟩ := data v (List.mem_range.mpr hv)
  have incl (q : Nat) (l : 1 ≤ q) (u : q ≤ 10) : q*t v ∈ block N (t v) := by
    refine List.mem_map.mpr ⟨q,List.mem_range'_1.mpr ⟨l,by omega⟩,Nat.mul_comm _ _⟩
  refine ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,incl 9 (by decide) (by decide),
    incl 10 (by decide) (by decide),by omega,?_⟩
  rw [block_opt p]
  simp only [block,List.length_map,List.length_range']
  rcases h with h | h <;> rw [h] <;> have := best_12 <;> have := best_14 <;> omega

private theorem edge (q) (hq : q ∈ [9,10]) (v) (hv : v < 7) :
    ∃ e ∈ rows (B ++ S).flatten, q*t v ∈ e ∧ q*t ((v+1)%7) ∈ e ∧
      ∀ x ∈ e, x = q*t v ∨ x = q*t ((v+1)%7) ∨ x ∈ S.flatten := by
  let r := links.getD v (0,0,0,0)
  have ck : check q v r = true := checked q hq v (List.mem_range.mpr hv)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ck
  obtain ⟨⟨good,left,right⟩,sub⟩ := ck
  have inV (w) (hw : w < 7) : q*t w ∈ (B ++ S).flatten := by
    obtain ⟨U,u,a,b,_⟩ := marks w hw
    refine List.mem_flatten.mpr ⟨_,List.mem_append_left _ u,?_⟩
    simp at hq
    rcases hq with rfl | rfl <;> assumption
  have all (x) (hx : x ∈ endpoints q r) : x ∈ (B ++ S).flatten := by
    rcases sub x hx with rfl | rfl | h
    · exact inV _ hv
    · exact inV _ (Nat.mod_lt _ (by decide))
    · rw [List.flatten_append]
      exact List.mem_append_right _ h
  exact ⟨_,mem_rows.mpr ⟨_,all (q*r.1) (by simp [endpoints]),_,all (q*r.2.1) (by simp [endpoints]),
    _,all (q*r.2.2.1) (by simp [endpoints]),_,all (q*r.2.2.2) (by simp [endpoints]),good,rfl⟩,
    left,right,sub⟩

theorem loss : 1 ≤ excess (B ++ S) ∧ 1 ≤ score (B ++ S) := by
  refine cycle_loss (m := 7) (a := fun v => 9*t v) (b := fun v => 10*t v)
    (by decide) ?_ marks (edge 9 (by decide)) (edge 10 (by decide))
  intro U hu
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨_,rfl⟩

end Seven
end
end PrefixTree.OddCycle

namespace PrefixTree.RoughEscape
open Sieve Collisions RowExcess

variable {N t h w m x y : Nat}

/-- A nontrivial rough divisor is either prime or at least (h+1)². -/
theorem dichotomy (hw : 1 < w) (rough : ∀ i, 0 < i → i ≤ h → Nat.Coprime w i) :
    h < w ∧ (Prime w ∨ (h+1)^2 ≤ w) := by
  have large (d : Nat) (p : 1 < d) (v : d ∣ w) : h < d := by
    apply Nat.lt_of_not_ge
    intro small
    have := rough d (by omega) small
    unfold Nat.Coprime at this
    rw [Nat.gcd_eq_right v] at this
    omega
  refine ⟨large w hw (Nat.dvd_refl _),?_⟩
  obtain ⟨p,hp,u,e⟩ := Representative.factor hw
  by_cases a : u = 1
  · left
    rwa [e,a,Nat.mul_one]
  have pos := Nat.pos_of_mul_pos_left (show 0 < p*u by omega)
  have f := large p hp.1 ⟨u,e⟩
  have g := large u (by omega) ⟨p,by rw [Nat.mul_comm,e]⟩
  right
  rw [e,Nat.pow_two]
  exact Nat.mul_le_mul f g

/-- At scale t of a rough block, an escaping dilation of a row of height Y
has a shared primitive divisor w. This conclusion requires no closure. -/
theorem shared {Y z : Nat} (pt : 0 < t)
    (rough : ∀ i, 0 < i → i ≤ N/t → Nat.Coprime t i)
    (pm : 0 < m) (fit : m*Y ≤ N) (dx : t ∣ m*x) (dy : t ∣ m*y) (out : ¬t ∣ m*z) :
    ∃ w, N/t < w ∧ w ∣ x ∧ w ∣ y ∧
      (Prime w ∧ Y < w^2 ∨ (N/t+1)^2 ≤ w ∧ Y^2 < w^3) := by
  let g := Nat.gcd t m
  let d := t/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ pt
  have gt : g*d = t := Nat.mul_div_cancel' (Nat.gcd_dvd_left t m)
  have div : d ∣ t := ⟨g,by rw [Nat.mul_comm,gt]⟩
  have cancel (v : Nat) (dv : t ∣ m*v) : d ∣ v := by
    apply (Nat.coprime_div_gcd_div_gcd pg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left pg
    rw [← Nat.mul_assoc,gt,Nat.mul_div_cancel' (Nat.gcd_dvd_right t m)]
    exact dv
  have big : 1 < d := by
    have pd := Nat.pos_of_mul_pos_left (show 0 < g*d by omega)
    have ne : d ≠ 1 := by
      intro e
      rw [e,Nat.mul_one] at gt
      exact out (Nat.dvd_trans (gt ▸ (show g ∣ m from Nat.gcd_dvd_right _ _)) (Nat.dvd_mul_right _ _))
    omega
  have bound : Y < (N/t+1)*d := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [Nat.mul_left_comm,gt,Nat.mul_comm _ t]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right Y
      (Nat.le_of_dvd pm (Nat.gcd_dvd_right t m))) fit) (Nat.lt_mul_div_succ N pt)
  obtain ⟨l,c⟩ := dichotomy (h := N/t) big (fun i a b =>
    Nat.Coprime.coprime_dvd_left div (rough i a b))
  refine ⟨d,l,cancel x dx,cancel y dy,?_⟩
  rcases c with p | a
  · exact .inl ⟨p,by rw [Nat.pow_two]; exact Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_right d l)⟩
  right
  refine ⟨a,?_⟩
  have u := Nat.pow_lt_pow_left bound (show 2 ≠ 0 by decide)
  rw [Nat.mul_pow] at u
  rw [show d^3 = d*d^2 by rw [Nat.pow_succ,Nat.mul_comm]]
  exact Nat.lt_of_lt_of_le u (Nat.mul_le_mul_right _ a)

/-- Points in one residue lattice have determinants divisible by w³. -/
theorem det {x y u v r : Int} (a : (w:Int)^3 ∣ x-r*y)
    (b : (w:Int)^3 ∣ u-r*v) : (w:Int)^3 ∣ x*v-u*y := by
  rw [show x*v-u*y = (x-r*y)*v - (u-r*v)*y by grind]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_left a) (Int.dvd_mul_of_dvd_left b)

/-- Use positive magnitudes, with the sign absorbed in the residue r.
The determinant is then smaller than Y², with no factor of two. -/
theorem ray {Y u v : Nat} {r : Int} (size : Y^2 < w^3)
    (hx : x ≤ Y) (hy : y ≤ Y) (hu : u ≤ Y) (hv : v ≤ Y)
    (a : (w:Int)^3 ∣ (x:Int)-r*y) (b : (w:Int)^3 ∣ (u:Int)-r*v) :
    x*v = u*y := by
  have d := det a b
  rw [← Int.natCast_pow,Int.ofNat_dvd_left,← Int.natCast_mul,← Int.natCast_mul] at d
  rw [Nat.pow_two] at size
  have := Nat.mul_le_mul hx hv
  have := Nat.mul_le_mul hu hy
  apply Classical.byContradiction
  intro no
  have := Nat.le_of_dvd (by omega) d
  omega

end PrefixTree.RoughEscape

namespace PrefixTree.RoughEscape
open GlobalDensity Collisions RowExcess GlobalDensity.PrimeLayers

/-- After repairing the surviving tested matching only omitted rows
can remain. Use their actual number, even if it is less than N. -/
theorem alteration {N m : Nat} {A : List Nat} (ha : InRange N A)
    (F : List Quad) (good : ∀ q ∈ F, Good N q)
    (cover : ∀ q, Good N q → QuadInside A q → q ∈ F) (pm : 0 < m) :
    m^3*A.length ≤ m^4*best N + F.length := by
  let w (_ : Nat) := 1
  obtain ⟨B,hb,sub,hs,bd⟩ := cubeSidon_weighted_selection ha.1 ha.2 F good cover
    pm w (fun _ _ => pm)
  have size (V : List Nat) : (V.map w).sum = V.length := by
    induction V <;> simp [w] at * <;> omega
  have hits (E : List Quad) : Moment.test E w = E.length := by
    induction E <;> simp [Moment.test,w] at * <;> omega
  have use : B ⊆ List.range' 1 N := by
    intro x hx
    have := ha.2 x (sub hx)
    exact List.mem_range'_1.mpr (by omega)
  have cap : B.length ≤ best N :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _ hb use hs
  rw [size,hits] at bd
  exact Nat.le_trans bd (Nat.add_le_add (Nat.mul_le_mul_left _ cap) (Nat.le_refl _))

/-- If shortfall plus four times matching is at most T/2 and
4|F| ≤ m³T, the actual optimum is at least T/(4m). -/
theorem recovery {N m T : Nat} {A : List Nat} (ha : InRange N A)
    (F : List Quad) (good : ∀ q ∈ F, Good N q)
    (cover : ∀ q, Good N q → QuadInside A q → q ∈ F) (pm : 0 < m)
    (mass : T ≤ 2*A.length) (few : 4*F.length ≤ m^3*T) :
    T ≤ 4*m*best N := by
  have b := alteration ha F good cover pm
  have c := Nat.mul_le_mul_left (m^3) mass
  rw [Nat.mul_left_comm] at c
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3) pm)
  rw [← Nat.mul_assoc,Nat.mul_left_comm (m^3),← Nat.pow_succ,show Nat.succ 3 = 4 from rfl,Nat.mul_assoc 4]
  omega

end PrefixTree.RoughEscape

/-! ## Round 116. Three pairs with a common cube difference.

Each scale requires two marked deletions. The resulting lower bound
on excess subtracts the full sum of the internal cover numbers.
In the R113 system there are three auxiliary singleton parts per
scale. The charge per part stays bounded even when the number of
scales grows. At n = 19989145 the 41 scales selected by the greedy
script give a lower bound of 56 and computed excess 57. -/

namespace PrefixTree.ScaleSwitch
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover MinimalCover
noncomputable section

variable {D J L : List Nat} {p q : Nat → Nat → Nat} {j : Nat}

def node (p q : Nat → Nat → Nat) (i j : Nat) : List Nat := [p i j, q i j]

def sites (p q : Nat → Nat → Nat) (j : Nat) : List Nat :=
  node p q 0 j ++ node p q 1 j ++ node p q 2 j

private def hits (D L : List Nat) := (L.filter fun x => decide (x ∈ D)).length

private theorem hits_pos {x : Nat} {L : List Nat} (hx : x ∈ L) (hd : x ∈ D) :
    0 < hits D L :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hd⟩)

private theorem hits_append (A B : List Nat) :
    hits D (A ++ B) = hits D A + hits D B := by
  simp [hits, List.filter_append]

theorem pay_scale (hit : ∀ i l, i < l → l < 3 →
    ∃ x ∈ node p q i j ++ node p q l j, x ∈ D) : 2 ≤ hits D (sites p q j) := by
  have one : ∀ i l, i < l → l < 3 → 0 < hits D (node p q i j) ∨ 0 < hits D (node p q l j) := by
    intro i l il l3
    obtain ⟨x, hx, hd⟩ := hit i l il l3
    rcases List.mem_append.mp hx with h | h
    · exact Or.inl (hits_pos h hd)
    · exact Or.inr (hits_pos h hd)
  have a := one 0 1 (by omega) (by omega)
  have b := one 0 2 (by omega) (by omega)
  have c := one 1 2 (by omega) (by omega)
  simp only [sites, hits_append]
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> omega

private theorem hits_flatMap (D J : List Nat) (f : Nat → List Nat) :
    hits D (J.flatMap f) = Half.sum J (fun j => hits D (f j)) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    simp only [List.flatMap_cons, hits_append, Half.sum, List.map_cons, List.sum_cons, ih]

private theorem hits_le_card (nd : L.Nodup) : hits D L ≤ D.length := by
  have sub : L.filter (fun x => decide (x ∈ D)) ⊆ D := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2
  exact (nd.sublist List.filter_sublist).length_le_of_subset sub

theorem pay (jnd : (J.flatMap (sites p q)).Nodup)
    (hit : ∀ j ∈ J, ∀ i l, i < l → l < 3 →
      ∃ x ∈ node p q i j ++ node p q l j, x ∈ D) :
    2 * J.length ≤ D.length := by
  have key := hits_flatMap D J (sites p q)
  have low : 2 * J.length ≤ Half.sum J (fun j => hits D (sites p q j)) := by
    have := Half.mono (L := J) (f := fun _ => 2)
      (g := fun j => hits D (sites p q j)) (fun j hj => pay_scale (hit j hj))
    rw [Half.const] at this
    omega
  have top := hits_le_card (L := J.flatMap (sites p q)) (D := D) jnd
  omega

/-- Three blocks and the auxiliary singletons at `|J|` scales lose at least
`2|J|` minus the internal cover numbers, however the parts reoptimize. -/
theorem excess_scales {R : List (List Nat)} (nd : R.flatten.Nodup)
    (jnd : (J.flatMap (sites p q)).Nodup)
    (row : ∀ j ∈ J, ∀ i l, i < l → l < 3 →
      ∃ e ∈ rows R.flatten, e ⊆ node p q i j ++ node p q l j) :
    2 * J.length ≤ (R.map (fun U => tau (rows U))).sum + excess R := by
  have ne : ∀ e ∈ rows R.flatten, e ≠ [] := by
    intro e he
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp he
    simp
  obtain ⟨⟨C, cnd, cov, len⟩, _⟩ := tau_spec ne
  have paid := pay (D := C) jnd (fun j hj i l il l3 => by
    obtain ⟨e, he, sub⟩ := row j hj i l il l3
    obtain ⟨x, hx, hc⟩ := cov e he
    exact ⟨x, sub hx, hc⟩)
  have eq := excess_tau (R := R) nd
  omega

private theorem rows_ne {X : List Nat} : ∀ e ∈ rows X, e ≠ [] := by
  intro e he
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp he
  simp

private theorem rows_mem {X e : List Nat} (he : e ∈ rows X) : e ⊆ X := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,_,rfl⟩ := mem_rows.mp he
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> assumption

private theorem rows_sub {X Y : List Nat} (s : X ⊆ Y) {e} (he : e ∈ rows X) : e ∈ rows Y := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,r,rfl⟩ := mem_rows.mp he
  exact mem_rows.mpr ⟨a,s ha,b,s hb,c,s hc,d,s hd,r,rfl⟩

/-- Disjoint vertex sets have independent minimum covers. -/
theorem tau_rows_append {X Y : List Nat} (cnd : (X ++ Y).Nodup) :
    tau (rows X) + tau (rows Y) ≤ tau (rows (X ++ Y)) := by
  obtain ⟨⟨C, nd, cov, len⟩, _⟩ := tau_spec (R := rows (X ++ Y)) rows_ne
  have dis := (List.nodup_append.mp cnd).2.2
  have part (Z : List Nat) (s : Z ⊆ X ++ Y) :
      tau (rows Z) ≤ (C.filter fun x => decide (x ∈ Z)).length := by
    refine (tau_spec rows_ne).2 _ (fun e he => ?_)
    obtain ⟨x, hx, hc⟩ := cov e (rows_sub s he)
    exact ⟨x, hx, List.mem_filter.mpr ⟨hc, decide_eq_true (rows_mem he hx)⟩⟩
  have both : (C.filter fun x => decide (x ∈ X)).length
      + (C.filter fun x => decide (x ∈ Y)).length ≤ C.length := by
    have n : ((C.filter fun x => decide (x ∈ X)) ++ C.filter fun x => decide (x ∈ Y)).Nodup := by
      refine List.nodup_append.mpr ⟨nd.sublist List.filter_sublist,
        nd.sublist List.filter_sublist, ?_⟩
      intro x hx y hy rfl
      exact dis x (of_decide_eq_true (List.mem_filter.mp hx).2) x
        (of_decide_eq_true (List.mem_filter.mp hy).2) rfl
    have := n.length_le_of_subset (by
      intro x hx
      rcases List.mem_append.mp hx with h|h <;> exact (List.mem_filter.mp h).1)
    simpa using this
  have a := part X (fun x h => List.mem_append_left _ h)
  have b := part Y (fun x h => List.mem_append_right _ h)
  omega

/-- Excess is superadditive on disjoint groups of parts. -/
theorem excess_append {R S : List (List Nat)} (nd : (R ++ S).flatten.Nodup) :
    excess R + excess S ≤ excess (R ++ S) := by
  rw [List.flatten_append] at nd
  have er := excess_tau (R := R) (List.nodup_append.mp nd).1
  have es := excess_tau (R := S) (List.nodup_append.mp nd).2.1
  have ers := excess_tau (R := R ++ S) (by rw [List.flatten_append]; exact nd)
  have key := tau_rows_append (X := R.flatten) (Y := S.flatten) nd
  rw [List.flatten_append] at ers
  rw [List.map_append, List.sum_append] at ers
  omega

/-- Many disjoint systems charge their excesses independently. -/
theorem excess_flatten {G : List (List (List Nat))} (nd : G.flatten.flatten.Nodup) :
    Half.sum G excess ≤ excess G.flatten := by
  induction G with
  | nil => simp [Half.sum, excess]
  | cons U G ih =>
    simp only [List.flatten_cons] at nd
    rw [List.flatten_append] at nd
    have step := excess_append (R := U) (S := G.flatten) (by
      rw [List.flatten_append]; exact nd)
    have := ih (List.nodup_append.mp nd).2.1
    simp only [Half.sum, List.map_cons, List.sum_cons, List.flatten_cons] at *
    omega

/-- The three R113 pairs share the cube difference 28236387067787249. -/
theorem common_difference :
    ((304721:Nat)^3 = 38808^3 + 28236387067787249) ∧
    ((388920:Nat)^3 = 312751^3 + 28236387067787249) ∧
    ((424032:Nat)^3 = 363439^3 + 28236387067787249) := ⟨rfl, rfl, rfl⟩

/-- Equal cube differences produce a crossing row at every scale `j`. -/
theorem cross_identity {C : Nat} {B a : Nat → Nat} (h : ∀ i, (B i)^3 = (a i)^3 + C)
    (j i l : Nat) : (j * B i)^3 + (j * a l)^3 = (j * B l)^3 + (j * a i)^3 := by
  simp only [Nat.mul_pow, h i, h l, Nat.mul_add]
  omega

end
end PrefixTree.ScaleSwitch

/-! ## Round 117. Counting crossing dilations and testing six nonsingleton parts. -/

namespace PrefixTree.Switches
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover MinimalCover
noncomputable section

/-! Disjoint vertex tests can share parts. The separate capacities in
the residual system account for simultaneous changes of local optima. -/

variable {W R S : List (List Nat)} {V : List Nat} {d : Nat} {f : List Nat → Nat}

/-- Each failed Sidon test gives a live row. In every other test the
selected set must already have paid the stated number of omissions. -/
theorem live_tests (A : List Nat) (nd : W.flatten.Nodup)
    (pay : ∀ U ∈ W, f U ≤ d ∧ opt U + f U ≤ U.length) :
    ∃ P, Matching P ∧ P ⊆ rows A ∧ (∀ e ∈ P, e ⊆ W.flatten) ∧
      Half.sum W f + (W.flatten.filter fun x => x ∈ A).length ≤
        W.flatten.length + d*P.length := by
  induction W with
  | nil => exact ⟨[],.nil,by simp,by simp,by simp [Half.sum]⟩
  | cons U W ih =>
    rw [List.flatten_cons] at nd ⊢
    obtain ⟨nu,nw,dis⟩ := List.nodup_append.mp nd
    obtain ⟨P,m,r,s,b⟩ := ih nw (fun T ht => pay _ (.tail _ ht))
    obtain ⟨c,h⟩ := pay U (.head _)
    let L := U.filter fun x => x ∈ A
    have lu : L ⊆ U := List.filter_sublist.subset
    have la : L ⊆ A := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have sp : ∀ e ∈ P, e ⊆ U ++ W.flatten :=
      fun _ he _ hx => List.mem_append_right _ (s _ he hx)
    simp only [Half.sum,List.map_cons,List.sum_cons,List.filter_append,List.length_append] at b ⊢
    by_cases hit : ∃ e, e ∈ rows L
    · obtain ⟨e,he⟩ := hit
      obtain ⟨live,sub⟩ := row_sub la he
      refine ⟨e::P,List.pairwise_cons.mpr ⟨?_,m⟩,List.cons_subset.mpr ⟨live,r⟩,?_,?_⟩
      · intro t ht x hx hy
        exact dis x (lu (sub hx)) x (s t ht hy) rfl
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact fun _ hx => List.mem_append_left _ (lu (sub hx))
        exact sp t ht
      · rw [List.length_cons,Nat.mul_succ]
        have := List.length_filter_le (fun x => decide (x ∈ A)) U
        omega
    · have good : IsCubeSidon L := by
        intro a ha b hb c hc e he ab ce eq
        exact Classical.byContradiction fun no =>
          hit ⟨_,mem_rows.mpr ⟨_,ha,_,hb,_,hc,_,he,⟨ab,ce,eq,no⟩,rfl⟩⟩
      have l : L.length ≤ opt U := (Classical.choose_spec (cubeSidon_maximum U)).2.2.2 _
        (nu.sublist List.filter_sublist) lu good
      unfold L at l
      exact ⟨P,m,r,sp,by omega⟩

/-- V may cut through the parts. S can be the remainders of the parts
after deleting V. Then the correction |V| + cap S - cap R is exactly
the drop in the sum of the internal cover numbers. -/
theorem score_reserve (hd : 0 < d) (nd : W.flatten.Nodup)
    (pay : ∀ U ∈ W, f U ≤ d ∧ opt U + f U ≤ U.length)
    (sub : W.flatten ⊆ V) (away : ∀ x ∈ V, x ∉ S.flatten)
    (all : R.flatten ⊆ V ++ S.flatten)
    (small : ∀ U ∈ S, ∃ T ∈ R, U ⊆ T) :
    Half.sum W f + score S + (R.map opt).sum ≤
      V.length + (S.map opt).sum + d * score R := by
  apply Nat.le_of_not_gt
  intro low
  suffices MatchTest R (score R + 1) by
    have := test_le_score this
    omega
  intro A na sa ok
  obtain ⟨P,m,r,hp,b⟩ := live_tests A nd pay
  obtain ⟨Q,l,t,hq,c⟩ := restrict_test S na (by
    intro U hu
    obtain ⟨T,ht,s⟩ := small _ hu
    apply (ok T ht).subset
    intro x hx
    obtain ⟨a,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨a,decide_eq_true (s (of_decide_eq_true u))⟩)
  have both : P ++ Q ⊆ rows A := List.append_subset.mpr ⟨r,t⟩
  refine ⟨P ++ Q,List.pairwise_append.mpr ⟨m,l,?_⟩,both,?_,?_⟩
  · intro e he g hg x hx hy
    exact away x (sub (hp e he hx)) (hq g hg hy)
  · intro e he U hu s
    obtain ⟨a,ha,b,hb,c,hc,k,hk,⟨ab,ck,eq,ne⟩,rfl⟩ := mem_rows.mp (both he)
    have mem {x} (h : x ∈ A) (v : x ∈ [a,b,c,k]) : x ∈ A.filter (fun y => y ∈ U) :=
      List.mem_filter.mpr ⟨h,decide_eq_true (s v)⟩
    exact ne (ok U hu _ (mem ha (by simp)) _ (mem hb (by simp))
      _ (mem hc (by simp)) _ (mem hk (by simp)) ab ck eq)
  · let D := W.flatten.filter fun x => !(decide (x ∈ A))
    have bounds : A.length + D.length ≤ V.length + (A.filter fun x => x ∈ S.flatten).length := by
      have n : (A ++ D).Nodup := by
        refine List.nodup_append.mpr ⟨na,nd.sublist List.filter_sublist,?_⟩
        rintro x hx _ hy rfl
        have := (List.mem_filter.mp hy).2
        simp [hx] at this
      have u : A ++ D ⊆ V ++ (A.filter fun x => x ∈ S.flatten) := by
        intro x hx
        rcases List.mem_append.mp hx with a|a
        · rcases List.mem_append.mp (all (sa a)) with v|v
          · exact List.mem_append_left _ v
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨a,decide_eq_true v⟩)
        exact List.mem_append_left _ (sub (List.mem_filter.mp a).1)
      simpa only [List.length_append] using n.length_le_of_subset u
    have z := MinimalCover.filter_split (fun x => decide (x ∈ A)) W.flatten
    unfold D at bounds
    rw [List.length_append]
    apply Nat.succ_le_of_lt
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [Nat.mul_add,Nat.mul_add]
    have := Nat.le_mul_of_pos_left Q.length hd
    have := Nat.le_mul_of_pos_left ((R.map opt).sum - A.length) hd
    omega


/-- Extending a tuple by empty choices loses at most the separate
capacity of the new parts. -/
theorem score_extension {R S : List (List Nat)} (s : S.Sublist R)
    (n : R.flatten.Nodup) :
    score R + (S.map opt).sum ≤ score S + (R.map opt).sum := by
  have sub : S.flatten ⊆ R.flatten := by
    intro x hx
    obtain ⟨U,hu,h⟩ := List.mem_flatten.mp hx
    exact List.mem_flatten.mpr ⟨U,s.subset hu,h⟩
  have dis : ∀ U ∈ R, ∀ T ∈ R, ∀ x ∈ T, x ∈ U → T = U := by
    have q := (List.pairwise_flatten.mp n).2
    clear s sub
    induction R with
    | nil => simp
    | cons V R ih =>
      rw [List.flatten_cons] at n
      obtain ⟨p,h⟩ := List.pairwise_cons.mp q
      intro U hu T ht x tx ux
      rcases List.mem_cons.mp hu with rfl|hu2 <;> rcases List.mem_cons.mp ht with rfl|ht2
      · rfl
      · exact (p T ht2 x ux x tx rfl).elim
      · exact (p U hu2 x tx x ux rfl).elim
      exact ih (List.nodup_append.mp n).2.1 h U hu2 T ht2 _ tx ux
  have u : MatchTest S (score R + (S.map opt).sum - (R.map opt).sum) := by
    intro A na sa ok
    have g : ∀ U ∈ R, IsCubeSidon (A.filter fun x => x ∈ U) := by
      intro U hu
      by_cases h : U ∈ S
      · exact ok U h
      rw [List.filter_eq_nil_iff.mpr (by
        intro x hx
        obtain ⟨T,ht,t⟩ := List.mem_flatten.mp (sa hx)
        exact fun xu => h (dis U hu T (s.subset ht) x t (of_decide_eq_true xu) ▸ ht))]
      simp [IsCubeSidon]
    obtain ⟨P,m,r,c,b⟩ := score_test R A na (List.Subset.trans sa sub) g
    refine ⟨P,m,r,fun e he T ht => c _ he T (s.subset ht),?_⟩
    have := capacity na (List.Subset.trans sa sub) g
    omega
  have := test_le_score u
  omega

open Families

/-- At most d+1 representations per family. Arbitrary internal
reoptimization is allowed, even if many families use the same parts. -/
theorem family_score {R : List (List Nat)} {L : List Family} {d : Nat} (hd : 0 < d)
    (valid : ∀ l ∈ L, Valid l ∧ l.length ≤ d+1)
    (nd : (support L).Nodup) (sub : support L ⊆ R.flatten) :
    cost L + (R.map opt).sum ≤ R.flatten.length + d * score R := by
  let f := fun U : List Nat => U.length / 2 - 1
  have n : (L.map bases).flatten.Nodup := by simpa only [support,List.flatMap_def] using nd
  have step : ∀ U ∈ L.map bases, f U ≤ d ∧ opt U + f U ≤ U.length := by
    intro U hu
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,m⟩ := valid l hl
    have sn : (bases l).Nodup := (List.pairwise_flatten.mp n).1 _ (List.mem_map.mpr ⟨_,hl,rfl⟩)
    have t := cross_cost (R := [bases l]) (L := [l])
      (by intro k hk; rwa [List.mem_singleton.mp hk]) (by simpa [support] using sn)
      (by simp [support])
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,cost,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at t
    unfold f
    rw [size] at t ⊢
    omega
  have e : Half.sum (L.map bases) f = cost L := by
    rw [Half.sum,List.map_map,cost]
    apply congrArg List.sum
    apply List.map_congr_left
    intro l _
    simp only [Function.comp_apply,f,size]
    omega
  have a := score_reserve (R := R) (S := []) (V := R.flatten) hd n step
    (by simpa only [support,List.flatMap_def] using sub) (by simp) (by simp) (by simp)
  rw [e] at a
  simp only [List.map_nil,List.sum_nil,Nat.add_zero] at a
  omega

end
end PrefixTree.Switches

namespace PrefixTree.Compression
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Families SeedColour
noncomputable section

theorem partition_data (n : Nat) :
    (partition n).flatten ⊆ List.range' 1 n ∧
    ((partition n).map opt).sum = separate best n := by
  let L := (List.range' 1 n).filter (fun x => decide (x ∉ (blocks n).flatten))
  have one (x : Nat) : opt [x] = 1 := by
    obtain ⟨nd,s,_,m⟩ := Classical.choose_spec (cubeSidon_maximum [x])
    exact Nat.le_antisymm (nd.length_le_of_subset s)
      (m [x] (by simp) (List.Subset.refl _) (by simp [IsCubeSidon]))
  have a (W : List Nat) : (W.map (fun x => [x])).flatten = W ∧
      ((W.map (fun x => [x])).map opt).sum = W.length := by
    induction W with
    | nil => simp
    | cons x W ih => simp only [List.map_cons,List.sum_cons,List.flatten_cons,
        List.singleton_append,ih.1,ih.2,one,List.length_cons,Nat.add_comm,and_self]
  have cap : ((blocks n).map opt).sum = subtotal best n :=
    retained_capacity (S := children) (fun _ => List.Sublist.refl _) n
  have t := parts_length n
  rw [parts,List.length_append,pick_len] at t
  change (L.map (fun x => [x]) ++ blocks n).flatten ⊆ _ ∧
    ((L.map (fun x => [x]) ++ blocks n).map opt).sum = _
  rw [List.flatten_append,(a L).1,List.map_append,List.sum_append,(a L).2,cap]
  exact ⟨List.append_subset.mpr ⟨List.filter_sublist.subset,(union_spec n).2.1⟩,t⟩

private def group (L : List Nat) (i : Nat) := L.filter fun x => col x % 4 = i
private def seedRow (d : Nat) := [1,12,9,10].map (d*·)

private theorem group_score (n i : Nat) :
    (group (seeds n) i).length + score (retained largeBlocks n) ≤ score (partition n) := by
  let J := group (seeds n) i
  have info {x} (hx : x ∈ J) : x ∈ seeds n ∧ 0 < x ∧ col x % 4 = i := by
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    exact ⟨a,(Density.mem.mp a).1,of_decide_eq_true b⟩
  have shape {d x} (hx : x ∈ seedRow d) : ∃ a, Seed a ∧ d*a = x := by
    obtain ⟨a,m,e⟩ := List.mem_map.mp hx
    exact ⟨a,by simp [Seed] at *; omega,e⟩
  have dn : (J.map seedRow).flatten.Nodup := by
    rw [← List.flatMap_def,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro d hd
      have := (info hd).2.1
      change (seedRow d).Nodup
      simp [seedRow,List.nodup_cons]
      omega
    · have nj : J.Nodup := (Density.nodup _ _).sublist List.filter_sublist
      refine List.Pairwise.imp_of_mem ?_ nj
      rintro a b ha hb ne _ hx _ hy rfl
      obtain ⟨u,hu,eu⟩ := shape hx
      obtain ⟨v,hv,ev⟩ := shape hy
      exact ne (seed_disjoint (info ha).2.1 (info hb).2.1 hu hv
        ((info ha).2.2.trans (info hb).2.2.symm) (eu.trans ev.symm)).2
  have pay : ∀ U ∈ J.map seedRow, 1 ≤ 1 ∧ opt U + 1 ≤ U.length := by
    intro U hu
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
    have low : opt [1,12,9,10] + 1 ≤ 4 :=
      Switches.cross_cost (R := [[1,12,9,10]]) (L := [[(1,12),(9,10)]])
        (by unfold Valid Compatible; decide) (by decide) (List.Subset.refl _)
    refine ⟨Nat.le_refl 1,?_⟩
    rw [seedRow,opt_dilate (info hd).2.1,List.length_map]
    exact low
  have sub : (J.map seedRow).flatten ⊆ freePart n := by
    intro x hx
    obtain ⟨U,hu,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
    obtain ⟨a,ha,rfl⟩ := shape hx
    unfold Seed at ha
    obtain ⟨p,b,out⟩ := seed_outside (info hd).1 (i := a) (by omega) (by omega)
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨p,by omega⟩,decide_eq_true out⟩
  have step := Switches.score_reserve (R := partition n) (S := retained largeBlocks n)
    (f := fun _ => 1) (by decide : 0 < 1) dn pay sub
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2) (by
      intro x hx
      by_cases h : x ∈ (retained largeBlocks n).flatten
      · exact List.mem_append_right _ h
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨(partition_data n).1 hx,decide_eq_true h⟩))
    (by
      intro U hu
      have s : (retained largeBlocks n).Sublist (partition n) :=
        ((largeBlocks_pruning n).map (block n)).trans (List.sublist_append_right _ _)
      exact ⟨U,s.subset hu,List.Subset.refl _⟩)
  rw [Half.const,List.length_map,Nat.mul_one,Nat.one_mul,(partition_data n).2,
    free_capacity,retained_capacity largeBlocks_pruning] at step
  exact Nat.le_of_add_le_add_right (by rw [Nat.add_comm _ (score (partition n))] at step; exact step)

/-- Matching analogue of seeds_loss. The full retained score survives. -/
theorem seeds_score (n : Nat) :
    4*score (retained largeBlocks n) + (seeds n).length ≤ 4*score (partition n) := by
  have eq (L : List Nat) : (group L 0).length + (group L 1).length +
      (group L 2).length + (group L 3).length = L.length := by
    unfold group
    induction L with
    | nil => rfl
    | cons d L ih =>
      have h : col d % 4 = 0 ∨ col d % 4 = 1 ∨ col d % 4 = 2 ∨ col d % 4 = 3 := by omega
      rcases h with h|h|h|h <;> simp [h] <;> omega
  have := eq (seeds n)
  have := group_score n 0
  have := group_score n 1
  have := group_score n 2
  have := group_score n 3
  omega


theorem short_score_upper (n : Nat) :
    score (partition n) ≤ score (retained largeBlocks n) + (freePart n).length := by
  have s : (retained largeBlocks n).Sublist (partition n) :=
    ((largeBlocks_pruning n).map (block n)).trans (List.sublist_append_right _ _)
  have h := Switches.score_extension s (Switches.partition_nd n)
  rw [(partition_data n).2,free_capacity,retained_capacity largeBlocks_pruning] at h
  omega

end
end PrefixTree.Compression

namespace PrefixTree.Compression
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota
noncomputable section

/-- Charge bands of children against the loss on the parts of length
less than twelve, with the entire retained loss still available. F y
lists the children in this band whose least prime was removed to give y.
The cardinality comparison is the arithmetic input. -/
theorem band_loss {n H A : Nat} {Y : List Nat} {I F : Nat → List Nat}
    (nd : Y.Nodup) (used : ∀ y ∈ Y, 0 < (F y).length)
    (band : ∀ y ∈ Y, ∀ t ∈ F y, Child n t ∧ H ≤ n/t ∧ n/t < 2*H ∧
        ∃ p, 1 < p ∧ t = y*p ∧ ∀ q, 1 < q → q ∣ y → p ≤ q)
    (distinct : ∀ y ∈ Y, (I y).Nodup)
    (ok : ∀ y ∈ Y, ∀ i ∈ I y, Replacement n H 12 y i)
    (count : ∀ y ∈ Y, H*(F y).length ≤ A*(I y).length) :
    Half.sum (Y.flatMap F) (fun t => n/t) +
      8*A*excess (retained largeBlocks n) ≤ 8*A*loss best n := by
  have cores : ∀ y ∈ Y, Core n H y := by
    intro y hy
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (used y hy))
    obtain ⟨a,lo,hi,p,hp,rfl,least⟩ := band y hy t ht
    exact of_child a hp least lo hi
  have b := pack (by decide : 0 < 12) nd cores distinct ok
  have step : H*(Y.flatMap F).length ≤ A*(seeds n).length := by
    have e := Half.mono count
    rw [Half.mul,Half.mul] at e
    simpa only [List.length_flatMap,Half.sum,twelve] using
      Nat.le_trans e (Nat.mul_le_mul_left A b)
  have w : Half.sum (Y.flatMap F) (fun t => n/t) ≤ 2*(H*(Y.flatMap F).length) := by
    have h := Half.mono (L := Y.flatMap F) (f := fun t => n/t) (g := fun _ => 2*H) (by
      intro t ht
      obtain ⟨y,hy,hf⟩ := List.mem_flatMap.mp ht
      exact Nat.le_of_lt (band y hy t hf).2.2.1)
    rw [Half.const,Nat.mul_comm, Nat.mul_assoc] at h
    exact h
  have r := Nat.mul_le_mul_left A (seeds_loss n)
  rw [Nat.mul_add,Nat.mul_left_comm A 4,Nat.mul_left_comm A 4] at r
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

end
end PrefixTree.Compression

namespace PrefixTree.ScaleSwitch
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover MinimalCover
noncomputable section
variable {R : List (List Nat)} {J X W : List Nat} {p q : Nat → Nat → Nat}

/-- Reserve an arbitrary disjoint set for its own minimum transversal.
It may include internal and additional crossing rows. -/
theorem excess_away (nd : R.flatten.Nodup)
    (dis : (J.flatMap (sites p q) ++ W).Nodup)
    (sub : J.flatMap (sites p q) ++ W ⊆ R.flatten)
    (row : ∀ j ∈ J, ∀ i l, i < l → l < 3 →
      ∃ e ∈ rows (J.flatMap (sites p q)), e ⊆ node p q i j ++ node p q l j) :
    2*J.length + tau (rows W) ≤ (R.map (fun U => tau (rows U))).sum + excess R := by
  let V := J.flatMap (sites p q)
  have a : 2*J.length ≤ tau (rows V) := by
    obtain ⟨⟨D,_,cover,size⟩,_⟩ := tau_spec (R := rows V) rows_ne
    rw [← size]
    apply pay (List.nodup_append.mp dis).1
    intro j hj i l il l3
    obtain ⟨e,he,se⟩ := row j hj i l il l3
    obtain ⟨x,hx,hD⟩ := cover e he
    exact ⟨x,se hx,hD⟩
  have b : tau (rows (V ++ W)) ≤ tau (rows R.flatten) := by
    obtain ⟨⟨D,_,cover,size⟩,_⟩ := tau_spec (R := rows R.flatten) rows_ne
    rw [← size]
    exact (tau_spec rows_ne).2 D (fun e he => cover e (rows_sub sub he))
  rw [excess_tau nd]
  exact Nat.le_trans (Nat.add_le_add_right a _) (Nat.le_trans (tau_rows_append dis) b)

private theorem sort_pair {a b : Nat} (ha : a ∈ X) (hb : b ∈ X) :
    min a b ∈ X ∧ max a b ∈ X ∧ (min a b)^3 + (max a b)^3 = a^3+b^3 ∧
      (a = min a b ∨ a = max a b) ∧ (min a b = a ∨ min a b = b) ∧
      (max a b = a ∨ max a b = b) := by
  rcases Nat.le_total a b with h|h
  · simp [Nat.min_eq_left h,Nat.max_eq_right h,ha,hb]
  · simp [Nat.min_eq_right h,Nat.max_eq_left h,ha,hb,Nat.add_comm]

/-- Row membership works regardless of the ordering of the cross pairs. -/
theorem actual_row {a b c d : Nat} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (ac : a ≠ c) (ad : a ≠ d) (eq : a^3+b^3 = c^3+d^3) :
    ∃ e ∈ rows X, e ⊆ [a,d,c,b] := by
  obtain ⟨m,M,h,u,v,w⟩ := sort_pair ha hb
  obtain ⟨s,S,g,_,r,t⟩ := sort_pair hc hd
  refine ⟨_,mem_rows.mpr ⟨_,m,_,M,_,s,_,S,⟨by omega,by omega,h.trans (eq.trans g.symm),
    by omega⟩,rfl⟩,?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at *
  omega

/-- Check only the oriented base differences, distinctness and the
support inclusion. No enumeration of rows of the whole union. -/
theorem difference_away {B a : Nat → Nat} {C : Nat}
    (diff : ∀ i, i < 3 → (B i)^3 = (a i)^3 + C)
    (nd : R.flatten.Nodup)
    (dis : (J.flatMap (sites (fun i j => j*B i) (fun i j => j*a i)) ++ W).Nodup)
    (sub : J.flatMap (sites (fun i j => j*B i) (fun i j => j*a i)) ++ W ⊆ R.flatten) :
    2*J.length + tau (rows W) ≤ (R.map (fun U => tau (rows U))).sum + excess R := by
  let f := sites (fun i j => j*B i) (fun i j => j*a i)
  apply excess_away nd dis sub
  intro j hj i l il l3
  have edge (u : Nat) (hu : u < 3) : j*B u ∈ J.flatMap f ∧ j*a u ∈ J.flatMap f := by
    have e : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    constructor <;> apply List.mem_flatMap.mpr <;> refine ⟨j,hj,?_⟩ <;>
      rcases e with rfl|rfl|rfl <;> simp [f,sites,node]
  have d : (f j).Nodup :=
    (List.pairwise_flatMap.mp (List.nodup_append.mp dis).1).1 _ hj
  have ne : j*B i ≠ j*B l ∧ j*B i ≠ j*a i := by
    have e : (i = 0 ∧ l = 1) ∨ (i = 0 ∧ l = 2) ∨ (i = 1 ∧ l = 2) := by omega
    simp [f,sites,node,List.nodup_cons] at d
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind
  have eq : (j*B i)^3+(j*a l)^3=(j*B l)^3+(j*a i)^3 := by
    simp only [Nat.mul_pow,diff i (by omega),diff l l3,Nat.mul_add]
    omega
  have x := edge i (by omega)
  have y := edge l l3
  exact actual_row x.1 y.2 y.1 x.2 ne.1 ne.2 eq

end
end PrefixTree.ScaleSwitch

namespace PrefixTree.ScaleSwitch.Six
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Families
noncomputable section

def parts6 : List (List Nat) :=
  [27827,9377,58657,43481,81349,74813].map (block 976188)
def triangle : Family := [(37508,55654),(43481,58657),(74813,81349)]

/-- Eight disjoint internal rows in the longest part and four further
crossings. These are disjoint from all twelve triangles. -/
def away : List Family :=
  [(140655,750160,506358,665767),(487604,762541,565253,723502),
   (600128,938512,695696,890464),(84393,543866,206294,534489),
   (328195,918946,553243,862684),(525112,821198,608734,779156),
   (18754,834553,384457,806422),(562620,879855,652215,834810),
   (159409,712652,356326,684521),(65639,787668,590751,656390),
   (440719,909569,618882,843930),(56262,956454,421965,928323)].map
     fun t => [(t.1,t.2.1),(t.2.2.1,t.2.2.2)]

def tests := ((List.range' 1 12).map fun j => scale j triangle) ++ away

set_option maxHeartbeats 6000000 in
theorem joint : opt parts6.flatten ≤ 166 := by
  have v : ∀ l ∈ tests, Valid l := by
    unfold Valid Compatible
    decide +kernel
  have s : ∀ x ∈ support tests, x ∈ parts6.flatten := by decide +kernel
  have u := Switches.cross_cost (R := parts6) v (by decide +kernel) (fun x hx => s x hx)
  change opt parts6.flatten + 36 ≤ 202 at u
  omega

private def keep (h : Nat) (D : List Nat) := (List.range' 1 h).filter (fun j => j ∉ D)

private theorem checked {h m : Nat} (D : List Nat) (len : m = (keep h D).length)
    (inc : SortCheck.incr (keep h D) 0 = true)
    (test : SortCheck.incr (SortCheck.ms 16 (SortCheck.sums (keep h D))) 0 = true) :
    m ≤ best h := by
  rw [len]
  exact (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 (keep h D)
    (SortCheck.nodup_of_incr inc) List.filter_sublist.subset
    (SortCheck.sidon_of_check 16 inc test)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem local104 : 87 ≤ best 104 := by
  apply checked [2,10,17,22,30,33,38,48,50,54,63,64,66,69,72,92,102]
  all_goals decide +kernel

set_option maxHeartbeats 4000000 in
theorem separate6 : 177 ≤ (parts6.map opt).sum := by
  have a : 31 ≤ best 35 := by
    apply checked [2,9,10,18]
    all_goals decide +kernel
  have b : 15 ≤ best 16 := by
    apply checked [9]
    all_goals decide +kernel
  have c : 21 ≤ best 22 := by
    apply checked [9]
    all_goals decide +kernel
  have d : 12 ≤ best 13 := by
    apply checked [1]
    all_goals decide +kernel
  simp only [parts6,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [block_opt (by decide : 0 < 27827),block_opt (by decide : 0 < 9377),
    block_opt (by decide : 0 < 58657),block_opt (by decide : 0 < 43481),
    block_opt (by decide : 0 < 81349),block_opt (by decide : 0 < 74813)]
  change 177 ≤ best 35 + (best 104 + (best 16 + (best 22 + (best 12 + (best 13 + 0)))))
  have := local104
  have := OddCycle.best_12
  omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem score6 : 6 ≤ score parts6 := by
  have v : ∀ l ∈ tests, Valid l ∧ l.length ≤ 2+1 := by
    unfold Valid Compatible
    decide +kernel
  have s : ∀ x ∈ support tests, x ∈ parts6.flatten := by decide +kernel
  have u := Switches.family_score (R := parts6) (by decide : 0 < 2) v
    (by decide +kernel) (fun x hx => s x hx)
  change 36 + (parts6.map opt).sum ≤ 202 + 2 * score parts6 at u
  have := separate6
  omega

/-- A six-part system with no singletons. Only the finite excess is
asserted here. Membership of the six parts at the root is checked separately. -/
theorem six_loss : 11 ≤ excess parts6 ∧ 6 ≤ score parts6 := by
  have := score6
  have := separate6
  have := joint
  unfold excess
  omega

end
end PrefixTree.ScaleSwitch.Six

/-! ## Round 118. Packing many triangle systems: the composable gain. -/

namespace PrefixTree.ScaleSwitch.Pack
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover
open MinimalCover PrefixTree.ScaleSwitch
noncomputable section

/-- One triangle system: its parts, its scale list and the two marked
coordinates of each of the three nodes. -/
structure Site where
  parts : List (List Nat)
  scales : List Nat
  p : Nat → Nat → Nat
  q : Nat → Nat → Nat

/-- The gain of a system that composes over disjoint systems: twice the number
of scales, minus the internal cover numbers of its own parts. -/
def gain (S : Site) : Nat :=
  2 * S.scales.length - (S.parts.map (fun U => tau (rows U))).sum

/-- A system carries a triangle on its three nodes at each of its scales. -/
def Carries (S : Site) : Prop :=
  S.parts.flatten.Nodup ∧ (S.scales.flatMap (sites S.p S.q)).Nodup ∧
    ∀ j ∈ S.scales, ∀ i l, i < l → l < 3 →
      ∃ e ∈ rows S.parts.flatten, e ⊆ node S.p S.q i j ++ node S.p S.q l j

theorem gain_le_excess {S : Site} (h : Carries S) : gain S ≤ excess S.parts := by
  have := excess_scales (R := S.parts) (J := S.scales) (p := S.p) (q := S.q)
    h.1 h.2.1 h.2.2
  unfold gain
  omega

/-- **Packing.** Vertex-disjoint triangle systems charge their gains
independently: the excess of the whole family is at least the sum of
`2|J| - Σ τ` over the systems, with full reoptimization inside all parts. -/
theorem excess_pack {G : List Site} (nd : (G.map Site.parts).flatten.flatten.Nodup)
    (car : ∀ S ∈ G, Carries S) :
    Half.sum G gain ≤ excess (G.map Site.parts).flatten := by
  have h1 : Half.sum (G.map Site.parts) excess ≤ excess (G.map Site.parts).flatten :=
    excess_flatten nd
  have h2 := Half.mono (L := G) (f := gain) (g := fun S => excess S.parts)
    (fun S hS => gain_le_excess (car S hS))
  have h3 : Half.sum G (fun S => excess S.parts) = Half.sum (G.map Site.parts) excess := by
    simp only [Half.sum, List.map_map]
    rfl
  omega

theorem tau_nil : tau [] = 0 :=
  Nat.le_antisymm ((tau_spec (R := []) (by simp)).2 [] (by simp [Covers])) (Nat.zero_le _)

/-- Row-free parts carry no internal fee. -/
theorem fees_zero {R : List (List Nat)} (rf : ∀ U ∈ R, rows U = []) :
    (R.map (fun U => tau (rows U))).sum = 0 := by
  induction R with
  | nil => rfl
  | cons U R ih =>
    have h := rf U (List.mem_cons_self ..)
    have := ih (fun V hV => rf V (List.mem_cons_of_mem _ hV))
    simp only [List.map_cons, List.sum_cons, h, tau_nil, this]

/-- **Uniform packing.** `k` vertex-disjoint systems, each with `m` scales and
with row-free parts (every part shorter than the first collision), force an
excess of at least `2 k m`. All hypotheses are local and decidable. -/
theorem excess_uniform {G : List Site} {m : Nat}
    (nd : (G.map Site.parts).flatten.flatten.Nodup)
    (car : ∀ S ∈ G, Carries S)
    (sc : ∀ S ∈ G, m ≤ S.scales.length)
    (rf : ∀ S ∈ G, ∀ U ∈ S.parts, rows U = []) :
    G.length * (2 * m) ≤ excess (G.map Site.parts).flatten := by
  have key := excess_pack nd car
  have low : Half.sum G (fun _ => 2 * m) ≤ Half.sum G gain := by
    refine Half.mono (fun S hS => ?_)
    have := sc S hS
    have z := fees_zero (rf S hS)
    unfold gain
    omega
  rw [Half.const] at low
  omega

end
end PrefixTree.ScaleSwitch.Pack

/-! ## Round 119. Simultaneous cover drops, also for tests sharing whole parts. -/

namespace PrefixTree.ScaleSwitch.Pack
open GlobalDensity GlobalDensity.PrimeLayers Children.LinkCover.Quota Children.LinkCover
open MinimalCover PrefixTree.ScaleSwitch
noncomputable section

def marks (S : Site) := S.scales.flatMap (sites S.p S.q)
def outside (V U : List Nat) := U.filter fun x => decide (x ∉ V)
def drop (V U : List Nat) := tau (rows U) - tau (rows (outside V U))

variable {U V X Y : List Nat} {R : List (List Nat)} {S : Site} {G : List Site}

theorem tau_mono (sub : X ⊆ Y) : tau (rows X) ≤ tau (rows Y) := by
  obtain ⟨⟨D,_,c,l⟩,_⟩ := tau_spec (R := rows Y) rows_ne
  rw [← l]
  exact (tau_spec rows_ne).2 D fun e he => c e (rows_sub sub he)

/-- The entire internal cover price of the marked subset must be
included in the drop, even if a particular optimum misses the marks. -/
theorem inside_le_drop (nd : U.Nodup) (nv : V.Nodup) (sub : V ⊆ U) :
    tau (rows V) ≤ drop V U := by
  have b : (V ++ outside V U).Nodup := by
    refine List.nodup_append.mpr ⟨nv,nd.sublist List.filter_sublist,?_⟩
    rintro x hx _ hy rfl
    exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
  have := Nat.le_trans (tau_rows_append b)
    (tau_mono (Y := U) (List.append_subset.mpr ⟨sub,List.filter_sublist.subset⟩))
  unfold drop
  omega

theorem drop_sum (V : List Nat) (R : List (List Nat)) :
    Half.sum R (drop V) + ((R.map (outside V)).map (fun U => tau (rows U))).sum =
      (R.map (fun U => tau (rows U))).sum := by
  rw [List.map_map]
  change Half.sum R (drop V) + Half.sum R (fun U => tau (rows (outside V U))) = _
  rw [← Half.add]
  apply Half.congr_sum
  intro U _
  exact Nat.sub_add_cancel (tau_mono (X := outside V U) List.filter_sublist.subset)

/-- All marked vertices are charged at once. The entire excess of the
pruned parts, including their remaining crossings, is still available. -/
theorem reserve (nd : R.flatten.Nodup) (nv : V.Nodup) (sub : V ⊆ R.flatten) :
    tau (rows V) + excess (R.map (outside V)) ≤ Half.sum R (drop V) + excess R := by
  have eq : (R.map (outside V)).flatten = outside V R.flatten :=
    List.filter_flatten.symm
  have n : (R.map (outside V)).flatten.Nodup := eq.symm ▸
    (show (outside V R.flatten).Nodup from nd.sublist List.filter_sublist)
  have rem := excess_tau n
  rw [eq] at rem
  have all := excess_tau nd
  have d := drop_sum V R
  have l := inside_le_drop nd nv sub
  unfold drop at l
  have := tau_mono (X := outside V R.flatten) List.filter_sublist.subset
  omega

theorem marked_cost (car : Carries S) : 2*S.scales.length ≤ tau (rows (marks S)) := by
  obtain ⟨⟨D,_,c,l⟩,_⟩ := tau_spec (R := rows (marks S)) rows_ne
  rw [← l]
  apply pay car.2.1
  intro j hj i k ik k3
  have part (u : Nat) (hu : u < 3) : node S.p S.q u j ⊆ marks S := by
    intro x hx
    refine List.mem_flatMap.mpr ⟨j,hj,?_⟩
    have e : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases e with rfl|rfl|rfl <;> simp [sites,hx]
  obtain ⟨e,he,se⟩ := car.2.2 j hj i k ik k3
  have h : e ⊆ marks S := se.trans (List.append_subset.mpr
    ⟨part i (by omega),part k k3⟩)
  obtain ⟨a,_,b,_,u,_,v,_,r,rfl⟩ := mem_rows.mp he
  obtain ⟨x,hx,hD⟩ := c _ (mem_rows.mpr ⟨a,h (by simp),b,h (by simp),u,h (by simp),
    v,h (by simp),r,rfl⟩)
  exact ⟨x,se hx,hD⟩

theorem marked_total (nd : (G.flatMap marks).Nodup) (car : ∀ S ∈ G, Carries S) :
    Half.sum G (fun S => 2*S.scales.length) ≤ tau (rows (G.flatMap marks)) := by
  induction G with
  | nil => simp [Half.sum]
  | cons S G ih =>
    rw [List.flatMap_cons] at nd ⊢
    exact Nat.le_trans (Nat.add_le_add (marked_cost (car S (.head _)))
      (ih (List.nodup_append.mp nd).2.1 (fun T h => car T (.tail _ h)))) (tau_rows_append nd)

/-- Systems in G may share parts. Their marked points must be disjoint.
The price is a single simultaneous drop per part of R. -/
theorem shared_drops (nd : R.flatten.Nodup) (nv : (G.flatMap marks).Nodup)
    (sub : G.flatMap marks ⊆ R.flatten) (car : ∀ S ∈ G, Carries S) :
    Half.sum G (fun S => 2*S.scales.length) + excess (R.map (outside (G.flatMap marks))) ≤
      Half.sum R (drop (G.flatMap marks)) + excess R :=
  Nat.le_trans (Nat.add_le_add_right (marked_total nv car) _) (reserve nd nv sub)

theorem root_drops (n : Nat) (nv : (G.flatMap marks).Nodup)
    (sub : G.flatMap marks ⊆ (partition n).flatten) (car : ∀ S ∈ G, Carries S) :
    Half.sum G (fun S => 2*S.scales.length) +
      excess ((partition n).map (outside (G.flatMap marks))) ≤
      Half.sum (partition n) (drop (G.flatMap marks)) + loss best n := by
  rw [← partition_excess]
  exact shared_drops (Switches.partition_nd n) nv sub car

def net (S : Site) := 2*S.scales.length - Half.sum S.parts (drop (marks S))

/-- Disjoint groups of parts permit clipping each bound separately at zero. -/
theorem excess_pack_drops (nd : (G.map Site.parts).flatten.flatten.Nodup)
    (car : ∀ S ∈ G, Carries S) (sub : ∀ S ∈ G, marks S ⊆ S.parts.flatten) :
    Half.sum G net ≤ excess (G.map Site.parts).flatten := by
  apply Nat.le_trans _ (excess_flatten nd)
  simp only [Half.sum,List.map_map]
  apply Half.mono (L := G) (f := net) (g := fun S => excess S.parts)
  intro S hs
  have a := car S hs
  have := marked_cost a
  have := reserve (V := marks S) a.1 a.2.1 (sub S hs)
  unfold net
  omega

private theorem cap_fee (nd : R.flatten.Nodup) :
    (R.map opt).sum + (R.map (fun U => tau (rows U))).sum = R.flatten.length := by
  induction R with
  | nil => simp
  | cons U R ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨a,b,_⟩ := List.nodup_append.mp nd
    have := ih b
    have := opt_add_tau a
    simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append]
    omega

theorem capacity_drop (nd : R.flatten.Nodup) (nv : V.Nodup) (sub : V ⊆ R.flatten) :
    (R.map opt).sum + Half.sum R (drop V) =
      V.length + ((R.map (outside V)).map opt).sum := by
  have eq : (R.map (outside V)).flatten = outside V R.flatten :=
    List.filter_flatten.symm
  have n : (R.map (outside V)).flatten.Nodup := eq.symm ▸
    (show (outside V R.flatten).Nodup from nd.sublist List.filter_sublist)
  have both : (V ++ outside V R.flatten).Nodup := by
    refine List.nodup_append.mpr ⟨nv,nd.sublist List.filter_sublist,?_⟩
    rintro x hx _ hy rfl
    exact of_decide_eq_true (List.mem_filter.mp hy).2 hx
  have h : (V ++ outside V R.flatten).Perm R.flatten := by
    apply (List.perm_ext_iff_of_nodup both nd).mpr
    intro x
    simp only [List.mem_append,outside,List.mem_filter,decide_eq_true_eq]
    by_cases v : x ∈ V
    · simp [v,sub v]
    simp [v]
  have z := h.length_eq
  rw [List.length_append] at z
  have rem := cap_fee n
  rw [eq] at rem
  have := cap_fee nd
  have := drop_sum V R
  omega

/-- Split multi-scale systems into single layers. Each layer still
costs two, with one matching unit counting twice for a live layer. -/
theorem score_shared (nd : R.flatten.Nodup) (nv : (G.flatMap marks).Nodup)
    (sub : G.flatMap marks ⊆ R.flatten)
    (car : ∀ S ∈ G, Carries S ∧ S.scales.length = 1) :
    G.length * 2 + score (R.map (outside (G.flatMap marks))) ≤
      Half.sum R (drop (G.flatMap marks)) + 2 * score R := by
  let V := G.flatMap marks
  have eq : (R.map (outside V)).flatten = outside V R.flatten :=
    List.filter_flatten.symm
  have w : (G.map marks).flatten = V := List.flatMap_def.symm
  have a : ∀ U ∈ G.map marks, 2 ≤ 2 ∧ opt U + 2 ≤ U.length := by
    intro U hu
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hu
    obtain ⟨c,l⟩ := car S hS
    have := marked_cost c
    have := opt_add_tau (V := marks S) c.2.1
    omega
  have z := Switches.score_reserve (R := R) (S := R.map (outside V)) (V := V)
    (f := fun _ => 2) (by decide : 0 < 2) (w.symm ▸ nv) a
    (by rw [w]; exact List.Subset.refl _) (by
      rw [eq]
      exact fun _ hx hy => of_decide_eq_true (List.mem_filter.mp hy).2 hx) (by
      rw [eq]
      intro x hx
      by_cases v : x ∈ V
      · exact List.mem_append_left _ v
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true v⟩)) (by
      intro U hu
      obtain ⟨T,ht,rfl⟩ := List.mem_map.mp hu
      exact ⟨T,ht,List.filter_sublist.subset⟩)
  rw [Half.const,List.length_map,← capacity_drop nd nv sub] at z
  unfold V at z
  omega

variable {m t : Nat}

theorem drop_prefix (nd : U.Nodup) (pos : 0 < t)
    (part : (List.range' 1 m).map (t*·) ⊆ U)
    (used : (List.range' 1 m).map (t*·) ⊆ V) :
    m - best m ≤ drop V U := by
  let L := (List.range' 1 m).map (t*·)
  have dn : L.Nodup := List.pairwise_map.mpr (List.Pairwise.imp
    (fun ne e => ne (Nat.eq_of_mul_eq_mul_left pos e)) List.nodup_range')
  have cost := opt_add_tau dn
  have p := inside_le_drop nd dn part
  have sub : outside V U ⊆ outside L U := by
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨a,decide_eq_true fun u => of_decide_eq_true b (used u)⟩
  have := tau_mono sub
  have o : opt L = best m := opt_dilate pos _
  have l : L.length = m := by simp [L]
  unfold drop at p ⊢
  omega

/-- Ceiling for the simultaneous-drop certificate with six full
progressions. This is not an upper bound on the actual excess. -/
theorem six_ceiling (nd : R.flatten.Nodup) (six : R.length = 6)
    (tracks : ∀ U ∈ R, ∃ t, 0 < t ∧ (List.range' 1 m).map (t*·) ⊆ U ∧
        (List.range' 1 m).map (t*·) ⊆ V) :
    2*m - Half.sum R (drop V) ≤ 6*best m - 4*m := by
  have l : Half.sum R (fun _ => m - best m) ≤ Half.sum R (drop V) := by
    apply Half.mono
    intro U hu
    obtain ⟨t,p,s,v⟩ := tracks U hu
    exact drop_prefix ((List.pairwise_flatten.mp nd).1 U hu) p s v
  rw [Half.const,six] at l
  omega

end
end PrefixTree.ScaleSwitch.Pack

namespace PrefixTree.FourColumns
open Half MinimalCover
noncomputable section

private theorem subset_count (V : List Nat) : (Partition.sets V).length = 2^V.length := by
  induction V with
  | nil => simp [Partition.sets]
  | cons x V ih => simp only [Partition.sets,List.length_append,List.length_map,ih,
      List.length_cons,Nat.pow_succ]; omega

/-- At scale t encode each incident row by the subset of prime factors
placed in its common multiplier. Extra primes with boundedly many
choices may be included in V. Clear the dyadic weights by D. -/
theorem subset_load {E : List (List Nat × Nat)} {D t : Nat}
    (V : List Nat) (code : List Nat × Nat → List Nat)
    (unique : ((E.filter fun p => decide (t ∈ p.1)).map code).Nodup)
    (bits : ∀ p ∈ E, t ∈ p.1 → code p ∈ Partition.sets V ∧ 2^V.length*p.2 ≤ D) :
    Mixture.load E t ≤ D := by
  let L := E.filter fun p => decide (t ∈ p.1)
  have ok (p) (hp : p ∈ L) := bits p (List.mem_filter.mp hp).1
    (of_decide_eq_true (List.mem_filter.mp hp).2)
  have sub : L.map code ⊆ Partition.sets V := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (ok _ hp).1
  have len : (L.map code).length ≤ (Partition.sets V).length :=
    unique.length_le_of_subset sub
  rw [List.length_map,subset_count] at len
  have pay := Half.mono (L := L) (f := fun p => 2^V.length*p.2) (g := fun _ => D)
    (fun p hp => (ok p hp).2)
  rw [Half.mul,Half.const] at pay
  have eq : Mixture.load E t = sum L Prod.snd :=
    (Half.filter_sum E (fun p => t ∈ p.1) Prod.snd).symm
  rw [eq]
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans pay (Nat.mul_le_mul_right _ len))
    (Nat.pow_pos (by decide : 0 < 2))

end
end PrefixTree.FourColumns

/-! Direct-child scale rows may come from overlapping collections of
matchings. The following charge uses their total vertex load. -/

namespace PrefixTree.FourColumns
open GlobalDensity
open GlobalDensity.PrimeLayers hiding gap
open Children.LinkCover.Quota Children.LinkCover MinimalCover Half
noncomputable section

private theorem compare_lengths {a b : Nat} (le : a ≤ b) :
    best b + a ≤ best a + b ∧ gap b + 4*best a ≤ gap a + 4*best b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have := (Increments.step (a+k)).2
    have := (Increments.gap_step (a+k)).1
    omega

/-- Backward window. The change in gap cancels the change in deletion
cost, so the width has the same coefficient as in a forward window. -/
theorem group_backward {A : List Nat} (sid : IsCubeSidon A)
    {N h w : Nat} {e : List Nat} (row : e ∈ rows (children N))
    (band : ∀ t ∈ e, h ≤ N/t+w ∧ N/t ≤ h) :
    gap h - 4*w ≤ sum e (shortfall A N) := by
  let k := h-w
  have small : ∀ t ∈ e, k ≤ N/t := fun t ht => Nat.sub_le_iff_le_add.mpr (band t ht).1
  have pay := group_cost (fun _ ht => (mem_children.mp ht).1.pos) sid row small
  have kh : k ≤ h := Nat.sub_le _ _
  have cost := compare_lengths kh
  have b : sum e (fun t => overhang k (N/t)) ≤ sum e (fun _ => overhang k h) := by
    refine Half.mono ?_
    intro t ht
    have := small t ht
    have := (compare_lengths (band t ht).2).1
    unfold overhang
    omega
  rw [Half.const] at b
  have len : e.length = 4 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp row
    rfl
  rw [len,overhang] at b
  have : h ≤ k+w := by unfold k; omega
  omega

private theorem incidence {E : List (List Nat × Nat)} {D : Nat}
    (load : ∀ t, Mixture.load E t ≤ D) (V : List Nat) (f : Nat → Nat) :
    sum E (fun p => p.2 * sum V (fun t => if t ∈ p.1 then f t else 0)) ≤ D * sum V f := by
  have eq (p : List Nat × Nat) :
      p.2 * sum V (fun t => if t ∈ p.1 then f t else 0) =
      sum V (fun t => f t * (if t ∈ p.1 then p.2 else 0)) := by
    rw [← Half.mul]
    apply congr_sum
    intro t _
    by_cases h : t ∈ p.1 <;> simp [h,Nat.mul_comm]
  rw [Half.congr_sum (L := E) (fun p _ => eq p)]
  rw [Half.transpose,← Half.mul]
  apply Half.mono
  intro t _
  rw [Half.mul,Nat.mul_comm D]
  exact Nat.mul_le_mul_left _ (load t)

/-- Weighted direct-root estimate. Weights have common denominator D.
A failed scale can be charged once at its own price, regardless of
the number of different representations used by the construction. -/
theorem weighted_root {N D : Nat} {E : List (List Nat × Nat)}
    (load : ∀ t, Mixture.load E t ≤ D)
    (h w : List Nat → Nat) (F : List Nat) (price : Nat → Nat)
    (valid : ∀ p ∈ E,
      (p.1.Nodup ∧ p.1 ∈ rows (children N) ∧
        ((∀ t ∈ p.1, h p.1 ≤ N/t ∧ N/t ≤ h p.1 + w p.1) ∨
         (∀ t ∈ p.1, h p.1 ≤ N/t + w p.1 ∧ N/t ≤ h p.1))) ∨
      ∃ t ∈ p.1, t ∈ F ∧ gap (h p.1) - 4*w p.1 ≤ price t) :
    sum E (fun p => p.2 * (gap (h p.1) - 4*w p.1)) ≤
      D * (loss best N + sum F price) := by
  let f := shortfall (bestSet N) N
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  have charge (p : List Nat × Nat) (hp : p ∈ E) :
      gap (h p.1) - 4*w p.1 ≤
        sum (children N) (fun t => if t ∈ p.1 then f t else 0) +
        sum F (fun t => if t ∈ p.1 then price t else 0) := by
    rcases valid p hp with ⟨nd,row,win⟩|⟨t,mt,ft,cost⟩
    · have sub : p.1 ⊆ children N := by
        obtain ⟨a,ma,b,mb,c,mc,d,md,_,r⟩ := mem_rows.mp row
        rw [r]
        intro t ht
        simp at ht
        rcases ht with rfl|rfl|rfl|rfl <;> assumption
      have perm : p.1.Perm ((children N).filter (fun t => decide (t ∈ p.1))) := by
        apply (List.perm_ext_iff_of_nodup nd
          ((Density.nodup _ _).sublist List.filter_sublist)).mpr
        intro t
        simp
        exact fun ht => sub ht
      have g : gap (h p.1) - 4*w p.1 ≤ sum p.1 f :=
        win.elim (group sid row) (group_backward sid row)
      rw [← Half.filter_sum]
      exact Nat.le_trans g (Nat.le_trans (Nat.le_of_eq (perm.map f).sum_nat) (Nat.le_add_right _ _))
    · have l : price t ≤ sum F (fun v => if v ∈ p.1 then price v else 0) := by
        have m : price t ∈ F.map (fun v => if v ∈ p.1 then price v else 0) :=
          List.mem_map.mpr ⟨t,ft,ite_eq_left mt⟩
        obtain ⟨L,R,e⟩ := List.append_of_mem m
        unfold Half.sum
        rw [e,List.sum_append,List.sum_cons]
        omega
      omega
  apply Nat.le_trans (Half.mono (L := E) (fun p hp => Nat.mul_le_mul_left p.2 (charge p hp)))
  simp only [Nat.mul_add]
  rw [Half.add]
  exact Nat.add_le_add (Nat.le_trans (incidence load _ f)
    (Nat.mul_le_mul_left D (total_shortfall N))) (incidence load F price)

/-! Each test uses four scales t*q. The q's may differ, and many
tests may use the same direct child t. Price the simultaneous failures
on all its projections, with the original optimum on the whole child. -/
namespace Tracks

def traceAt (N : Nat) (A : List Nat) (v : Nat) :=
  sectionAt A v (N/v)

theorem trace_mul (N : Nat) (A : List Nat) (t : Nat) {q : Nat} (pq : 0 < q) :
    traceAt (N/t) (traceAt N A t) q = traceAt N A (t*q) := by
  unfold traceAt sectionAt
  rw [← Nat.div_div_eq_div_mul]
  apply List.filter_congr
  intro i hi
  have ⟨p,h⟩ := List.mem_range'_1.mp hi
  have bound : q*i ≤ N/t := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le pq).mp (by omega)
  have m : q*i ∈ List.range' 1 (N/t) :=
    List.mem_range'_1.mpr ⟨Nat.mul_pos pq p,by omega⟩
  simp [m,Nat.mul_assoc]

/-- Every common column of a scale row would give a genuine collision.
No comparison of the four individual lengths is needed. -/
theorem incompatible {N : Nat} {A V : List Nat} (sid : IsCubeSidon A)
    {a b c d : Nat} (edge : [a,b,c,d] ∈ rows V) :
    ∀ i ∈ traceAt N A a, i ∈ traceAt N A b → i ∈ traceAt N A c →
      i ∈ traceAt N A d → False := by
  obtain ⟨x,_,y,_,z,_,w,_,⟨xy,zw,eq,ne⟩,r⟩ := mem_rows.mp edge
  simp only [List.cons.injEq] at r
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := r
  intro i ha hb hc hd
  have pi := (List.mem_range'_1.mp (List.mem_filter.mp ha).1).1
  have hit {t} (h : i ∈ traceAt N A t) : t*i ∈ A :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have e := sid _ (hit ha) _ (hit hb) _ (hit hc) _ (hit hd)
    (Nat.mul_le_mul_right _ xy) (Nat.mul_le_mul_right _ zw)
    (by simp only [Nat.mul_pow,← Nat.add_mul,eq])
  exact ne ⟨Nat.eq_of_mul_eq_mul_right pi e.1,Nat.eq_of_mul_eq_mul_right pi e.2⟩

def labels (N : Nat) (P : Nat → List Nat) :=
  (children N).flatMap (fun t => (P t).map (t*·))

theorem labels_spec {N : Nat} {P : Nat → List Nat}
    (valid : ∀ t ∈ children N, ∀ q ∈ P t, 0 < q ∧ q ≤ N/t)
    {v : Nat} (hv : v ∈ labels N P) : 0 < v ∧ v ≤ N := by
  obtain ⟨t,mt,ht⟩ := List.mem_flatMap.mp hv
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp ht
  have p := (mem_children.mp mt).1.pos
  have ⟨a,b⟩ := valid t mt q mq
  exact ⟨Nat.mul_pos p a,Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.mul_div_le _ _)⟩

theorem labels_nodup {N : Nat} {P : Nat → List Nat}
    (valid : ∀ t ∈ children N, ∀ q ∈ P t, 0 < q ∧ q ≤ N/t)
    (nd : ∀ t ∈ children N, (P t).Nodup) : (labels N P).Nodup := by
  rw [labels,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro t mt
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun ne e => ne
      (Nat.eq_of_mul_eq_mul_left (mem_children.mp mt).1.pos e)) (nd t mt)
  refine List.Pairwise.imp_of_mem ?_ (Density.nodup (Child N) N)
  intro t u mt mu ne v mv w mw e
  have ⟨p,b⟩ := labels_spec valid (List.mem_flatMap.mpr ⟨t,mt,mv⟩)
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp mv
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mw
  exact ne ((mem_children.mp mt).unique (mem_children.mp mu) p b
    (Nat.dvd_mul_right _ _) ⟨r,e⟩)

def Bill (P : Nat → List Nat) (N t : Nat) (w : Nat → List Nat → Nat) (B : List Nat) :=
  sum (P t) fun q => w (t*q) (traceAt (N/t) B q)

/-- A joint price can depend on the entire pattern in a projection,
even if it is nonlinear in the individual membership bits. -/
def Pays (N : Nat) (w : Nat → List Nat → Nat) (demand : List Nat → Nat)
    (e : List Nat) : Prop :=
  ∀ a b c d, e = [a,b,c,d] → ∀ A B C D,
    feasible (N/a) A → feasible (N/b) B → feasible (N/c) C → feasible (N/d) D →
    (∀ i ∈ A, i ∈ B → i ∈ C → i ∈ D → False) →
    demand e ≤ w a A + (w b B + (w c C + w d D))

theorem row_bill {N : Nat} {P : Nat → List Nat}
    (valid : ∀ t ∈ children N, ∀ q ∈ P t, 0 < q ∧ q ≤ N/t)
    {A : List Nat} (sid : IsCubeSidon A) {e : List Nat}
    (row : e ∈ rows (labels N P)) {w : Nat → List Nat → Nat} {demand : List Nat → Nat}
    (pay : Pays N w demand e) :
    demand e ≤ sum e (fun v => w v (traceAt N A v)) := by
  obtain ⟨a,ma,b,mb,c,mc,d,md,_,rfl⟩ := mem_rows.mp row
  have ok {v} (m : v ∈ labels N P) := section_ok sid (labels_spec valid m).1 (N/v)
  simpa only [traceAt,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
    pay a b c d rfl _ _ _ _ (ok ma) (ok mb) (ok mc) (ok md) (incompatible sid row)

/-- Count each label at most once. Its multiples may overlap any number
of other tracks in the same child. -/
theorem charge {N : Nat} {P : Nat → List Nat}
    (valid : ∀ t ∈ children N, ∀ q ∈ P t, 0 < q ∧ q ≤ N/t)
    (nd : ∀ t ∈ children N, (P t).Nodup)
    {E : List (List Nat)} (matching : E.flatten.Nodup) (sub : E ⊆ rows (labels N P))
    {w : Nat → List Nat → Nat} {demand : List Nat → Nat}
    (pay : ∀ e ∈ E, Pays N w demand e)
    {A : List Nat} (sid : IsCubeSidon A) :
    sum E demand ≤ sum (children N) (fun t => Bill P N t w (traceAt N A t)) := by
  have inside : E.flatten ⊆ labels N P := by
    intro v hv
    obtain ⟨e,he,m⟩ := List.mem_flatten.mp hv
    obtain ⟨a,ma,b,mb,c,mc,d,md,_,rfl⟩ := mem_rows.mp (sub he)
    simp at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  let f := fun v => w v (traceAt N A v)
  have h : sum E demand ≤ sum E (fun e => sum e f) :=
    Half.mono (fun e he => row_bill valid sid (sub he) (pay e he))
  rw [sum_flat] at h
  apply Nat.le_trans h
  apply Nat.le_trans (sum_subset matching (labels_nodup valid nd) inside f)
  rw [labels,List.flatMap_def,← sum_flat]
  simp only [sum,List.map_map,Function.comp_def]
  apply Nat.le_of_eq
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  unfold Bill sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  exact congrArg (w (t*q)) (trace_mul N A t (valid t ht q hq).1).symm

/-- Root bound after reoptimization. The allowance is imposed on each
whole child, never separately on each track. -/
theorem root_bound {N K : Nat} {P : Nat → List Nat}
    (valid : ∀ t ∈ children N, ∀ q ∈ P t, 0 < q ∧ q ≤ N/t)
    (nd : ∀ t ∈ children N, (P t).Nodup)
    {E : List (List Nat)} (matching : E.flatten.Nodup) (sub : E ⊆ rows (labels N P))
    {w : Nat → List Nat → Nat} {demand : List Nat → Nat}
    (pay : ∀ e ∈ E, Pays N w demand e) (allowance : Nat → Nat)
    (cap : ∀ t ∈ children N, ∀ B, feasible (N/t) B →
      Bill P N t w B ≤ allowance t + K * (best (N/t) - B.length)) :
    sum E demand ≤ sum (children N) allowance + K * loss best N := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  have h := charge valid nd matching sub pay sid
  have bound := Half.mono (L := children N) fun t ht =>
    cap t ht _ (section_ok sid (mem_children.mp ht).1.pos (N/t))
  rw [Half.add,Half.mul] at bound
  exact Nat.le_trans h (Nat.le_trans bound
    (Nat.add_le_add_left (Nat.mul_le_mul_left K (total_shortfall N)) _))

/-- If all four passing traces would have a common coordinate, at
least one pays the minimum length of the row. -/
def penalty (good : Nat → List Nat → Bool) (N v : Nat) (B : List Nat) :=
  if good v B then 0 else N/v

theorem pays_of_intersection {N : Nat} {e : List Nat} {demand : List Nat → Nat}
    (good : Nat → List Nat → Bool) (size : ∀ v ∈ e, demand e ≤ N/v)
    (test : ∀ a b c d, e = [a,b,c,d] → ∀ A B C D,
      feasible (N/a) A → feasible (N/b) B → feasible (N/c) C → feasible (N/d) D →
      good a A → good b B → good c C → good d D →
      ∃ i ∈ A, i ∈ B ∧ i ∈ C ∧ i ∈ D) :
    Pays N (penalty good N) demand e := by
  intro a b c d r A B C D fa fb fc fd no
  subst e
  have ha := size a (by simp)
  have hb := size b (by simp)
  have hc := size c (by simp)
  have hd := size d (by simp)
  unfold penalty
  split
  case isFalse => omega
  split
  case isFalse => omega
  split
  case isFalse => omega
  split
  case isFalse => omega
  obtain ⟨i,ia,ib,ic,id⟩ := test a b c d rfl A B C D fa fb fc fd
    (by assumption) (by assumption) (by assumption) (by assumption)
  exact (no i ia ib ic id).elim

/-- A threshold test only needs to bound the bill on choices close
to optimum. The crude total available cost handles the other choices. -/
theorem threshold {N t M C L : Nat} {P : Nat → List Nat}
    (good : Nat → List Nat → Bool)
    (budget : sum (P t) (fun q => N/(t*q)) ≤ M * C)
    (small : ∀ B, feasible (N/t) B → best (N/t) - B.length < M →
      Bill P N t (penalty good N) B ≤ L) (B) (f : feasible (N/t) B) :
    Bill P N t (penalty good N) B ≤ L + C * (best (N/t) - B.length) := by
  rcases Nat.lt_or_ge (best (N/t) - B.length) M with h|h
  · exact Nat.le_trans (small B f h) (Nat.le_add_right _ _)
  have b : Bill P N t (penalty good N) B ≤ sum (P t) (fun q => N/(t*q)) := by
    refine Half.mono ?_
    intro q _
    unfold penalty
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  rw [Nat.mul_comm M] at budget
  exact Nat.le_trans b (Nat.le_trans budget
    (Nat.le_trans (Nat.mul_le_mul_left C h) (Nat.le_add_left _ _)))

def mult (P : List Nat) (x : Nat) :=
  sum P (fun q => if q ∣ x then 1 else 0)

private theorem num_multiples (m q : Nat) (p : 0 < q) :
    sum (List.range' 1 m) (fun x => if q ∣ x then 1 else 0) = m/q := by
  have nd : ((List.range' 1 (m/q)).map (q*·)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun ne e => ne (Nat.eq_of_mul_eq_mul_left p e))
      List.nodup_range'
  have e : ((List.range' 1 (m/q)).map (q*·)).Perm
      ((List.range' 1 m).filter fun x => decide (q ∣ x)) := by
    apply (List.perm_ext_iff_of_nodup nd
      (List.Nodup.sublist List.filter_sublist List.nodup_range')).mpr
    intro x
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq,List.mem_range'_1]
    constructor
    · rintro ⟨i,⟨pi,b⟩,rfl⟩
      have := Nat.mul_pos p pi
      have bi := (Nat.le_div_iff_mul_le p).mp (show i ≤ m/q by omega)
      rw [Nat.mul_comm] at bi
      exact ⟨⟨by omega,by omega⟩,Nat.dvd_mul_right _ _⟩
    · rintro ⟨⟨px,b⟩,i,rfl⟩
      have := Nat.pos_of_mul_pos_left px
      have bi := (Nat.le_div_iff_mul_le p).mpr (show i*q ≤ m by
        rw [Nat.mul_comm]; omega)
      exact ⟨i,⟨by omega,by omega⟩,rfl⟩
  rw [← Half.filter_sum (List.range' 1 m) (fun x => q ∣ x) (fun _ => 1),
    Half.const,← e.length_eq,List.length_map,List.length_range',Nat.mul_one]

/-- Exact number of potential track incidences in a whole child. -/
theorem first_moment (m : Nat) {P : List Nat} (pos : ∀ q ∈ P, 0 < q) :
    sum (List.range' 1 m) (mult P) = sum P (fun q => m/q) := by
  unfold mult
  rw [Half.transpose]
  exact Half.congr_sum (fun q hq => num_multiples m q (pos q hq))

/-- The extra cost of overlaps is governed by pairwise lcms, without
any independence assumption on the integers in the child. -/
theorem second_moment (m : Nat) {P : List Nat} (pos : ∀ q ∈ P, 0 < q) :
    sum (List.range' 1 m) (fun x => (mult P x)^2) =
      sum P (fun q => sum P (fun r => m/(Nat.lcm q r))) := by
  let f := fun (x q : Nat) => if q ∣ x then 1 else 0
  have square (x : Nat) : (mult P x)^2 =
      sum P (fun q => sum P (fun r => if Nat.lcm q r ∣ x then 1 else 0)) := by
    change (sum P (f x))^2 = _
    rw [Nat.pow_two,← Half.mul]
    apply Half.congr_sum
    intro q _
    rw [Nat.mul_comm,← Half.mul]
    apply Half.congr_sum
    intro r _
    have iff : Nat.lcm q r ∣ x ↔ q ∣ x ∧ r ∣ x :=
      ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,
        Nat.dvd_trans (Nat.dvd_lcm_right _ _) h⟩,fun h => Nat.lcm_dvd h.1 h.2⟩
    by_cases h : q ∣ x <;> by_cases k : r ∣ x <;> simp [f,iff,h,k]
  rw [Half.congr_sum (L := List.range' 1 m) (fun x _ => square x),Half.transpose]
  apply Half.congr_sum
  intro q hq
  rw [Half.transpose]
  exact Half.congr_sum (fun r hr => num_multiples m _ (Nat.lcm_pos (pos q hq) (pos r hr)))

/-! ### R122 (Claude). Cauchy–Schwarz for the track incidences

Astra R121 §4 closes with: the matched label rows number `≫ Bn`, the
second moment of the actual degrees is `O(nB²)` by (461), hence *every*
transversal (and so every maximal matching) has size `≫ n`. The step is
formalized here in exact integer form. Nothing about the rows is used
beyond "`T` meets each of them"; the degree bound enters as a hypothesis,
and `second_moment` supplies the right-hand side. -/

private theorem sum_cons {α : Type} (x : α) (L : List α) (f : α → Nat) :
    sum (x :: L) f = f x + sum L f := rfl

private theorem le_sum {α : Type} {L : List α} {a : α} (h : a ∈ L) (f : α → Nat) :
    f a ≤ sum L f := by
  induction L with
  | nil => cases h
  | cons x L ih =>
    rw [sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem sum_sublist {α : Type} {S L : List α} (h : S.Sublist L) (f : α → Nat) :
    sum S f ≤ sum L f := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [sum_cons]; exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons a _ ih => rw [sum_cons,sum_cons]; exact Nat.add_le_add_left ih _

private theorem two_mul_le_sq (a b : Nat) : 2*(a*b) ≤ a^2 + b^2 := by
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : a^2 + (a+d)^2 = 2*(a*(a+d)) + d^2 := by grind
    rw [e]
    exact Nat.le_add_right _ _
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (b+d)^2 + b^2 = 2*((b+d)*b) + d^2 := by grind
    rw [e]
    exact Nat.le_add_right _ _

/-- Integer Cauchy–Schwarz on any list: `(Σ f)² ≤ |L| · Σ f²`. -/
theorem sq_sum_le {α : Type} (L : List α) (f : α → Nat) :
    (sum L f)^2 ≤ L.length * sum L (fun a => (f a)^2) := by
  induction L with
  | nil => simp [sum]
  | cons x L ih =>
    have key : 2*(f x * sum L f) ≤ L.length * (f x)^2 + sum L (fun a => (f a)^2) := by
      have t : sum L (fun a => 2*(f x * f a)) ≤ sum L (fun a => (f x)^2 + (f a)^2) :=
        Half.mono (fun a _ => two_mul_le_sq (f x) (f a))
      rw [Half.add,Half.const] at t
      refine Nat.le_trans (Nat.le_of_eq ?_) t
      rw [show (fun a => 2*(f x * f a)) = (fun a => (2*f x) * f a) from
        funext (fun a => by rw [Nat.mul_assoc]),Half.mul,Nat.mul_assoc]
    rw [sum_cons,sum_cons,List.length_cons,
      show (f x + sum L f)^2 = (f x)^2 + 2*(f x * sum L f) + (sum L f)^2 by grind,
      show (L.length+1) * ((f x)^2 + sum L (fun a => (f a)^2))
        = (f x)^2 + (L.length * (f x)^2 + sum L (fun a => (f a)^2))
          + L.length * sum L (fun a => (f a)^2) by grind]
    exact Nat.add_le_add (Nat.add_le_add_left key _) ih

/-- Degree of a vertex in a list of rows. -/
def rowDeg (E : List (List Nat)) (v : Nat) := (E.filter fun e => decide (v ∈ e)).length

private theorem rowDeg_sum (E : List (List Nat)) (v : Nat) :
    rowDeg E v = sum E (fun e => if v ∈ e then 1 else 0) := by
  rw [← Half.filter_sum E (fun e => v ∈ e) (fun _ => 1),Half.const,Nat.mul_one]
  rfl

/-- A transversal carries all the rows: `|E| ≤ Σ_{v ∈ T} deg v`. -/
theorem hits_le_deg {E : List (List Nat)} {T : List Nat}
    (hit : ∀ e ∈ E, ∃ v ∈ T, v ∈ e) : E.length ≤ sum T (rowDeg E) := by
  rw [Half.congr_sum (fun v _ => rowDeg_sum E v),Half.transpose,
    show E.length = sum E (fun _ => 1) by rw [Half.const,Nat.mul_one]]
  refine Half.mono (fun e he => ?_)
  obtain ⟨v,hv,hve⟩ := hit e he
  have one : (1:Nat) = (if v ∈ e then 1 else 0) := by simp [hve]
  exact Nat.le_trans (Nat.le_of_eq one) (le_sum hv (fun v => if v ∈ e then 1 else 0))

/-- The second-moment transversal bound: every list `T` meeting all rows
satisfies `|E|² ≤ |T| · Σ_V (deg)²`, for any ambient list `V ⊇ T`. -/
theorem transversal_lower {E : List (List Nat)} {T V : List Nat}
    (hit : ∀ e ∈ E, ∃ v ∈ T, v ∈ e) (sub : T.Sublist V) :
    E.length^2 ≤ T.length * sum V (fun v => (rowDeg E v)^2) :=
  Nat.le_trans (Nat.pow_le_pow_left (hits_le_deg hit) 2)
    (Nat.le_trans (sq_sum_le T (rowDeg E))
      (Nat.mul_le_mul_left _ (sum_sublist sub _)))

/-- R121 §4 verbatim: if each actual vertex `a ≤ m` carries at most
`D(a) = #{q ∈ P : q ∣ a}` of the rows, then every transversal obeys
`|E|² ≤ |T| · Σ_{q,r} ⌊m/[q,r]⌋`. With (461) bounding the right factor by
`O(m B²)` and `|E| ≫ B m`, this forces `|T| ≫ m`. -/
theorem transversal_tracks {E : List (List Nat)} {T P : List Nat} {m : Nat}
    (hit : ∀ e ∈ E, ∃ v ∈ T, v ∈ e) (sub : T.Sublist (List.range' 1 m))
    (pos : ∀ q ∈ P, 0 < q) (bound : ∀ a, rowDeg E a ≤ mult P a) :
    E.length^2 ≤ T.length * sum P (fun q => sum P (fun r => m/(Nat.lcm q r))) := by
  rw [← second_moment m pos]
  exact Nat.le_trans (transversal_lower hit sub)
    (Nat.mul_le_mul_left _ (Half.mono (fun a _ => Nat.pow_le_pow_left (bound a) 2)))

/-! ### R123. Incidences of dilated label rows in the direct children

Columns are selected independently for each row. Neither the child
coordinates nor the resulting rows are assumed disjoint. -/

private theorem sum_flat_any {α : Type} (E : List (List α)) (f : α → Nat) :
    sum E (fun e => sum e f) = sum E.flatten f := by
  induction E with
  | nil => simp [sum]
  | cons e E ih =>
    simp only [sum,List.map_cons,List.sum_cons,List.flatten_cons,List.map_append,List.sum_append] at *
    omega

/-- Materialize the selected columns, retaining all multiplicities. -/
def columns (E : List (List Nat)) (J : List Nat → List Nat) :=
  E.flatMap fun e => (J e).map fun j => e.map (· * j)

theorem columns_length (E : List (List Nat)) (J : List Nat → List Nat) :
    (columns E J).length = sum E (fun e => (J e).length) := by
  simp only [columns,List.length_flatMap,List.length_map,sum]

private theorem column_dvd {v : Nat} (pv : 0 < v) {L : List Nat} (nd : L.Nodup)
    (x : Nat) :
    sum L (fun j => if v*j = x then 1 else 0) ≤ if v ∣ x then 1 else 0 := by
  rw [← Half.filter_sum L (fun j => v*j = x) (fun _ => 1),Half.const,Nat.mul_one]
  split
  · rename_i h
    obtain ⟨i,rfl⟩ := h
    have sub : (L.filter fun j => decide (v*j = v*i)) ⊆ [i] := by
      intro j hj
      exact List.mem_singleton.mpr (Nat.eq_of_mul_eq_mul_left pv
        (of_decide_eq_true (List.mem_filter.mp hj).2))
    exact (nd.sublist List.filter_sublist).length_le_of_subset sub
  · rename_i h
    rw [List.filter_eq_nil_iff.mpr (fun j _ eq => h ⟨j,(of_decide_eq_true eq).symm⟩)]
    exact Nat.le_refl _

/-- Each label contributes at most one column at a given physical point. -/
theorem degree_columns {E : List (List Nat)} {J : List Nat → List Nat}
    (pos : ∀ v ∈ E.flatten, 0 < v) (nd : ∀ e ∈ E, (J e).Nodup) (x : Nat) :
    rowDeg (columns E J) x ≤ mult E.flatten x := by
  rw [rowDeg_sum,columns,List.flatMap_def,← sum_flat_any,mult,← sum_flat]
  simp only [sum,List.map_map,Function.comp_def]
  apply Half.mono (L := E)
  intro e he
  let f := fun j v : Nat => if v*j = x then 1 else 0
  have b : sum (J e) (fun j => if x ∈ e.map (· * j) then 1 else 0) ≤
      sum (J e) (fun j => sum e (f j)) := by
    refine Half.mono ?_
    intro j _
    split
    · rename_i h
      obtain ⟨v,hv,r⟩ := List.mem_map.mp h
      have l := le_sum hv (f j)
      simpa only [f,r,↓reduceIte] using l
    · exact Nat.zero_le _
  rw [Half.transpose] at b
  exact Nat.le_trans b (Half.mono (L := e) (fun v hv =>
    column_dvd (pos v (List.mem_flatten.mpr ⟨e,he,hv⟩)) (nd e he) x))

/-- A label dividing a point of a child must belong to that same
child. The point can have several distinct incident labels. -/
theorem recover_dvd {N t a v : Nat} {P : Nat → List Nat}
    (ht : t ∈ children N) (ha : a ∈ List.range' 1 (N/t))
    (hv : v ∈ labels N P) (d : v ∣ t*a) :
    ∃ q ∈ P t, q ∣ a ∧ v = t*q := by
  obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  have ⟨pa,ba⟩ := List.mem_range'_1.mp ha
  have pt := (mem_children.mp ht).1.pos
  have b := Nat.le_trans (Nat.mul_le_mul_left t (by omega : a ≤ N/t)) (Nat.mul_div_le N t)
  have := (mem_children.mp ht).unique (mem_children.mp hu) (Nat.mul_pos pt pa) b
    (Nat.dvd_mul_right t a) (Nat.dvd_trans (Nat.dvd_mul_right u q) d)
  subst u
  exact ⟨q,hq,(Nat.mul_dvd_mul_iff_left pt).mp d,rfl⟩

theorem degree_child {N t a : Nat} {P : Nat → List Nat}
    {E : List (List Nat)} {J : List Nat → List Nat}
    (valid : ∀ u ∈ children N, ∀ q ∈ P u, 0 < q ∧ q ≤ N/u)
    (matching : E.flatten.Nodup) (inside : E.flatten ⊆ labels N P)
    (nd : ∀ e ∈ E, (J e).Nodup)
    (ht : t ∈ children N) (ha : a ∈ List.range' 1 (N/t)) :
    rowDeg (columns E J) (t*a) ≤ mult (P t) a := by
  apply Nat.le_trans (degree_columns (fun _ h => (labels_spec valid (inside h)).1) nd (t*a))
  have sub : (E.flatten.filter fun v => decide (v ∣ t*a)) ⊆
      ((P t).filter fun q => decide (q ∣ a)).map (t*·) := by
    intro v hv
    have ⟨m,d⟩ := List.mem_filter.mp hv
    obtain ⟨q,hq,div,eq⟩ := recover_dvd ht ha (inside m) (of_decide_eq_true d)
    exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true div⟩,eq.symm⟩
  have b := (matching.sublist List.filter_sublist).length_le_of_subset sub
  rw [List.length_map] at b
  unfold mult
  rw [← Half.filter_sum E.flatten (fun v => v ∣ t*a) (fun _ => 1),
    ← Half.filter_sum (P t) (fun q => q ∣ a) (fun _ => 1),Half.const,Half.const,
    Nat.mul_one,Nat.mul_one]
  exact b

def budget (N : Nat) (P : Nat → List Nat) :=
  sum (children N) fun t => sum (P t) fun q => sum (P t) fun r => (N/t)/(Nat.lcm q r)

/-- The lcm budget is summed over owners, with the local length
and its own list of allowed residuals for each owner. -/
theorem root_moment {N : Nat} {P : Nat → List Nat}
    {E : List (List Nat)} {J : List Nat → List Nat}
    (valid : ∀ u ∈ children N, ∀ q ∈ P u, 0 < q ∧ q ≤ N/u)
    (matching : E.flatten.Nodup) (inside : E.flatten ⊆ labels N P)
    (nd : ∀ e ∈ E, (J e).Nodup) :
    sum (blocks N).flatten (fun x => (rowDeg (columns E J) x)^2) ≤ budget N P := by
  rw [← sum_flat,blocks,budget]
  simp only [sum,List.map_map,Function.comp_def,block]
  apply Half.mono (L := children N)
  intro t ht
  apply Nat.le_trans _ (Nat.le_of_eq (second_moment (N/t)
    (P := P t) (fun q hq => (valid t ht q hq).1)))
  exact Half.mono (L := List.range' 1 (N/t)) fun a ha =>
    Nat.pow_le_pow_left (degree_child valid matching inside nd ht ha) 2

/-- Transversal estimate on the physical tree, including arbitrary
repetitions of child owners across the label rows. -/
theorem transversal_root {N : Nat} {P : Nat → List Nat}
    {E : List (List Nat)} {J : List Nat → List Nat} {T : List Nat}
    (valid : ∀ u ∈ children N, ∀ q ∈ P u, 0 < q ∧ q ≤ N/u)
    (matching : E.flatten.Nodup) (inside : E.flatten ⊆ labels N P)
    (nd : ∀ e ∈ E, (J e).Nodup)
    (hit : ∀ e ∈ columns E J, ∃ v ∈ T, v ∈ e)
    (nt : T.Nodup) (sub : T ⊆ (blocks N).flatten) :
    (sum E (fun e => (J e).length))^2 ≤ T.length * budget N P := by
  rw [← columns_length]
  exact Nat.le_trans (Nat.pow_le_pow_left (hits_le_deg hit) 2)
    (Nat.le_trans (sq_sum_le T _) (Nat.mul_le_mul_left _
      (Nat.le_trans (sum_subset nt (union_spec N).1 sub _)
        (root_moment valid matching inside nd))))

/-- A high degree at a few exceptional points need not inflate the
cost attributed to every omission. Charge only the part above k
separately. This bound is exact for disjoint rows at k = 1. -/
theorem clipped {F : List (List Nat)} {T V : List Nat}
    (hit : ∀ e ∈ F, ∃ v ∈ T, v ∈ e) (nt : T.Nodup) (nv : V.Nodup)
    (sub : T ⊆ V) (k : Nat) :
    F.length ≤ T.length * k + sum V (fun x => rowDeg F x - k) := by
  have b : sum T (rowDeg F) ≤ sum T (fun x => k + (rowDeg F x - k)) :=
    Half.mono (fun x _ => by omega)
  rw [Half.add,Half.const] at b
  exact Nat.le_trans (hits_le_deg hit)
    (Nat.le_trans b (Nat.add_le_add_left (sum_subset nt nv sub _) _))

/-- The selected positive dilations are actual cube-sum rows. -/
theorem columns_rows {V W : List Nat} {E : List (List Nat)} {J : List Nat → List Nat}
    (sub : E ⊆ rows W) (pos : ∀ e ∈ E, ∀ j ∈ J e, 0 < j)
    (marked : (columns E J).flatten ⊆ V) :
    columns E J ⊆ rows V := by
  intro r hr
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have pj := pos e he j hj
  obtain ⟨a,_,b,_,c,_,d,_,⟨ab,cd,eq,ne⟩,rfl⟩ := mem_rows.mp (sub he)
  have m : [a*j,b*j,c*j,d*j] ⊆ V := fun x hx => marked (List.mem_flatten.mpr ⟨_,hr,hx⟩)
  refine mem_rows.mpr ⟨_,m (by simp : a*j ∈ _),_,m (by simp : b*j ∈ _),
    _,m (by simp : c*j ∈ _),_,m (by simp : d*j ∈ _),
    ⟨Nat.mul_le_mul_right _ ab,Nat.mul_le_mul_right _ cd,?_,?_⟩,rfl⟩
  · simp only [Nat.mul_pow,← Nat.add_mul,eq]
  · exact fun h => ne ⟨Nat.eq_of_mul_eq_mul_right pj h.1,Nat.eq_of_mul_eq_mul_right pj h.2⟩

open ScaleSwitch.Pack

/-- All columns compete for the same omissions. Only the simultaneous
drop in a part can be recovered, and the remaining parts still pay
their joint excess. -/
theorem marked_loss {N : Nat} {V : List Nat} {F : List (List Nat)}
    (nv : V.Nodup) (sub : V ⊆ (partition N).flatten) (row : F ⊆ rows V)
    (k : Nat) :
    F.length + Children.LinkCover.Quota.excess ((partition N).map (outside V)) * k ≤
      (sum (partition N) (drop V) + loss best N) * k +
        sum V (fun x => rowDeg F x - k) := by
  obtain ⟨⟨D,nd,c,l⟩,_⟩ := tau_spec (R := rows V) (by
    intro e he
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := mem_rows.mp he
    simp)
  let T := V.filter fun x => decide (x ∈ D)
  have nt : T.Nodup := nv.sublist List.filter_sublist
  have size := nt.length_le_of_subset (show T ⊆ D from fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2)
  have hit : ∀ e ∈ F, ∃ v ∈ T, v ∈ e := by
    intro e he
    obtain ⟨v,hv,hd⟩ := c e (row he)
    obtain ⟨a,ha,b,hb,u,hu,w,hw,_,rfl⟩ := mem_rows.mp (row he)
    refine ⟨v,List.mem_filter.mpr ⟨?_,decide_eq_true hd⟩,hv⟩
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> assumption
  have r := reserve (Switches.partition_nd N) nv sub
  rw [partition_excess] at r
  have z := Nat.mul_le_mul_right k (Nat.le_trans
    (Nat.add_le_add_right (Nat.le_trans size (Nat.le_of_eq l)) _) r)
  rw [Nat.add_mul] at z
  have := clipped hit nt nv List.filter_sublist.subset k
  omega

/-! ### Charging different mixed demands at repeated owners

Only one factor in the degree moment needs a price. The other
counts all rows incident to the same owner. -/

private theorem cross_le {x y a b c d : Nat} (h : x^2 ≤ a*b) (k : y^2 ≤ c*d) :
    2*(x*y) ≤ a*d+c*b := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h k))
  rcases Nat.le_total (a*d) (c*b) with l|l
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le l
    have e : (a*d+c*b)^2 = 2^2*(a*b*(c*d)) + r^2 := by
      have u : a*b*(c*d) = a*d*(c*b) := by grind
      rw [u,hr]
      grind
    rw [e]
    exact Nat.le_add_right _ _
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le l
    have e : (a*d+c*b)^2 = 2^2*(a*b*(c*d)) + r^2 := by
      have u : a*b*(c*d) = a*d*(c*b) := by grind
      rw [u,hr]
      grind
    rw [e]
    exact Nat.le_add_right _ _

theorem product_cauchy {L : List Nat} {f g h : Nat → Nat}
    (b : ∀ x ∈ L, (f x)^2 ≤ g x * h x) :
    (sum L f)^2 ≤ sum L g * sum L h := by
  induction L with
  | nil => simp [sum]
  | cons x L ih =>
    have u := b x (.head _)
    have v := ih (fun y hy => b y (.tail _ hy))
    have w := cross_le u v
    rw [sum_cons,sum_cons,sum_cons,Nat.add_mul,Nat.mul_add,Nat.mul_add,
      show (f x + sum L f)^2 =
        (f x)^2 + 2*(f x * sum L f) + (sum L f)^2 by grind]
    omega

private theorem min_sum (L : List Nat) (p : Nat) (f : Nat → Nat) :
    min p (sum L f) ≤ sum L (fun x => min p (f x)) := by
  induction L with
  | nil => simp [sum]
  | cons x L ih =>
    rw [sum_cons,sum_cons]
    omega

def loadAt {α : Type} (E : List α) (O : α → List Nat) (p : α → Nat) (t : Nat) :=
  sum E fun e => if t ∈ O e then p e else 0

def mixedMoment {α : Type} (V : List Nat) (E : List α) (O : α → List Nat) (p : α → Nat) :=
  sum V (fun t => loadAt E O (fun _ => 1) t * loadAt E O p t)

/-- Weighted charging without extracting a matching. Each price can
be paid by the shortfalls at the owners of its row. -/
theorem weighted_charge {α : Type} {V : List Nat} {E : List α}
    {O : α → List Nat} {p : α → Nat} {s : Nat → Nat}
    (nv : V.Nodup) (valid : ∀ e ∈ E, (O e).Nodup ∧ O e ⊆ V)
    (pay : ∀ e ∈ E, p e ≤ sum (O e) s) :
    (sum E p)^2 ≤ sum V s * mixedMoment V E O p := by
  let c := fun (e : α) (t : Nat) => if t ∈ O e then min (p e) (s t) else 0
  have b : sum E p ≤ sum E (fun e => sum V (c e)) := by
    refine Half.mono ?_
    intro e he
    have z := min_sum (O e) (p e) s
    rw [Nat.min_eq_left (pay e he)] at z
    refine Nat.le_trans z (Nat.le_trans (Nat.le_of_eq ?_)
      (sum_subset (valid e he).1 nv (valid e he).2 (c e)))
    exact Half.congr_sum (fun t ht => by simp [c,ht])
  rw [Half.transpose] at b
  refine Nat.le_trans (Nat.pow_le_pow_left b 2) (product_cauchy ?_)
  intro t _
  have x : sum E (fun e => c e t) ≤ loadAt E O p t := by
    refine Half.mono ?_
    intro e _
    by_cases h : t ∈ O e <;> simp [c,h] <;> omega
  have y : sum E (fun e => c e t) ≤ s t * loadAt E O (fun _ => 1) t := by
    rw [loadAt,← Half.mul]
    refine Half.mono ?_
    intro e _
    by_cases h : t ∈ O e <;> simp [c,h] <;> omega
  rw [Nat.pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul y x

/-- A line lists the four owners in cube-equation order. Different
lines may use different steps at a shared owner. -/
structure Line where
  owners : List Nat
  step : Nat → Nat

def Line.realized (L : Line) (S : List Nat) :=
  L.owners ⊆ S ∧ (∀ t ∈ L.owners, 0 < L.step t) ∧
  ∃ V, L.owners.map (fun t => t * L.step t) ∈ rows V

def Line.blocked (L : Line) (N : Nat) (B : Nat → List Nat) :=
  ∀ i, (∀ t ∈ L.owners, i ∈ traceAt (N/t) (B t) (L.step t)) → False

theorem Line.blocked_of_sidon {L : Line} {S A : List Nat} (real : L.realized S)
    (sid : IsCubeSidon A) (N : Nat) : L.blocked N (traceAt N A) := by
  obtain ⟨_,pos,V,row⟩ := real
  intro i hi
  have b : ∀ v ∈ L.owners.map (fun t => t * L.step t), i ∈ traceAt N A v := by
    intro v hv
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hv
    rw [← trace_mul N A t (pos t mt)]
    exact hi t mt
  obtain ⟨a,ma,b',mb,c,mc,d,md,r,e⟩ := mem_rows.mp row
  rw [e] at b row
  exact incompatible sid row i (b _ (by simp)) (b _ (by simp))
    (b _ (by simp)) (b _ (by simp))

/-- The four child lengths and the four projection steps can all
differ. A price must work for every choice on the whole children. -/
def MixedPays (N : Nat) (L : List Nat) (q : Nat → Nat) (price : Nat) :=
  ∀ A : Nat → List Nat, (∀ t ∈ L, feasible (N/t) (A t)) →
    (∀ i, (∀ t ∈ L, i ∈ traceAt (N/t) (A t) (q t)) → False) →
    price ≤ sum L (fun t => best (N/t) - (A t).length)

theorem mixed_pay {N : Nat} {L V : List Nat} {q : Nat → Nat} {p : Nat}
    (own : L ⊆ children N) (pos : ∀ t ∈ L, 0 < q t)
    (row : L.map (fun t => t*q t) ∈ rows V) (pay : MixedPays N L q p)
    {A : List Nat} (sid : IsCubeSidon A) :
    p ≤ sum L (shortfall A N) := by
  refine pay (traceAt N A) (fun t ht =>
    section_ok sid (mem_children.mp (own ht)).1.pos (N/t)) ?_
  exact Line.blocked_of_sidon (L := ⟨L,q⟩) (S := children N) ⟨own,pos,V,row⟩ sid N

/-- Charge unequal-length projection constraints directly to root loss.
There is no bound on the number of times a child or label occurs. -/
theorem mixed_root {α : Type} {N : Nat} {E : List α} {O : α → List Nat}
    {q : α → Nat → Nat} {V : List Nat} {p : α → Nat}
    (valid : ∀ e ∈ E, (O e).Nodup ∧ O e ⊆ children N)
    (pos : ∀ e ∈ E, ∀ t ∈ O e, 0 < q e t)
    (row : ∀ e ∈ E, (O e).map (fun t => t*q e t) ∈ rows V)
    (pay : ∀ e ∈ E, MixedPays N (O e) (q e) (p e)) :
    (sum E p)^2 ≤ loss best N * mixedMoment (children N) E O p := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  exact Nat.le_trans (weighted_charge (Density.nodup _ _) valid (fun e he =>
    mixed_pay (valid e he).2 (pos e he) (row e he) (pay e he) sid))
    (Nat.mul_le_mul_right _ (total_shortfall N))

/-! ### R124 · Load splitting for one dilation family

A single cube row on the labels `v₁,…,v₄` forbids *every* common column of
the four label traces at once, i.e. it forbids the whole dilation family.
The four slots jointly omit every positive `j ≤ J`. This alone forces a
positive shortfall if their combined allowances are less than J.
The allowances in `slot_budget` must hold even for suboptimal choices.
The shortfalls here refer to label prefixes, which need not be children. -/

/-- The columns `j ≤ J` whose multiple `v*j` is absent from `A`. -/
def missingAt (A : List Nat) (v J : Nat) :=
  (List.range' 1 J).filter fun j => !decide (v*j ∈ A)

/-- Four omission lists covering a whole range. -/
private theorem four_cover {α : Type} (p₁ p₂ p₃ p₄ : α → Bool) : ∀ L : List α,
    (∀ x ∈ L, p₁ x ∨ p₂ x ∨ p₃ x ∨ p₄ x) →
      L.length ≤ (L.filter p₁).length + (L.filter p₂).length +
        (L.filter p₃).length + (L.filter p₄).length
  | [], _ => by simp
  | x :: L, h => by
    have ih := four_cover p₁ p₂ p₃ p₄ L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    cases h₁ : p₁ x <;> cases h₂ : p₂ x <;> cases h₃ : p₃ x <;> cases h₄ : p₄ x <;>
      simp only [List.filter_cons,h₁,h₂,h₃,h₄,Bool.false_eq_true,ite_true,ite_false,
        List.length_cons] <;>
      simp only [h₁,h₂,h₃,h₄,Bool.false_eq_true,or_self] at hx <;> omega

/-- The dilation family of one row forces the four label traces to be missing
`J` columns in total: every `j ≤ J` is omitted by at least one slot. -/
theorem dilate_cover {N : Nat} {A V : List Nat} (sid : IsCubeSidon A)
    {a b c d : Nat} (edge : [a,b,c,d] ∈ rows V) {J : Nat}
    (la : J ≤ N/a) (lb : J ≤ N/b) (lc : J ≤ N/c) (ld : J ≤ N/d) :
    J ≤ (missingAt A a J).length + (missingAt A b J).length +
      (missingAt A c J).length + (missingAt A d J).length := by
  have key : ∀ j ∈ List.range' 1 J, !decide (a*j ∈ A) ∨ !decide (b*j ∈ A) ∨
      !decide (c*j ∈ A) ∨ !decide (d*j ∈ A) := by
    intro j hj
    obtain ⟨pj,hjJ⟩ := List.mem_range'_1.mp hj
    have mem {v : Nat} (lv : J ≤ N/v) (hv : v*j ∈ A) : j ∈ traceAt N A v :=
      List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨pj,by omega⟩,decide_eq_true hv⟩
    by_cases ha : a*j ∈ A
    · by_cases hb : b*j ∈ A
      · by_cases hc : c*j ∈ A
        · by_cases hd : d*j ∈ A
          · exact (incompatible sid edge j (mem la ha) (mem lb hb) (mem lc hc)
              (mem ld hd)).elim
          · exact Or.inr (Or.inr (Or.inr (by simp [hd])))
        · exact Or.inr (Or.inr (Or.inl (by simp [hc])))
      · exact Or.inr (Or.inl (by simp [hb]))
    · exact Or.inl (by simp [ha])
  have h4 := four_cover (fun j => !decide (a*j ∈ A)) (fun j => !decide (b*j ∈ A))
    (fun j => !decide (c*j ∈ A)) (fun j => !decide (d*j ∈ A)) (List.range' 1 J) key
  rw [List.length_range'] at h4
  exact h4

/-- One slot's omissions are paid for by its own deficiency, its shortfall and
its overhang: `missing ≤ (J - best J) + shortfall + overhang`. -/
theorem missing_le (A : List Nat) {N v J : Nat} (lo : J ≤ N/v) :
    (missingAt A v J).length + best J ≤
      J + (shortfall A N v + overhang J (N/v)) := by
  have split := MinimalCover.filter_split (fun j => decide (v*j ∈ A)) (List.range' 1 J)
  have cost := truncate_cost A (t := v) (h := J) lo
  simp only [List.length_range'] at split
  change (sectionAt A v J).length + (missingAt A v J).length = J at split
  omega

/-- Load splitting. If omissions beyond `z v` are paid for one for one by
each slot's shortfall, then a single row charges `J - Σ z` in total. -/
theorem slot_budget {N : Nat} {A V : List Nat} (sid : IsCubeSidon A)
    {e : List Nat} (edge : e ∈ rows V) {J : Nat} (lo : ∀ v ∈ e, J ≤ N/v)
    {z : Nat → Nat}
    (bud : ∀ v ∈ e, (missingAt A v J).length ≤ z v + shortfall A N v) :
    J ≤ sum e z + sum e (shortfall A N) := by
  obtain ⟨x,_,y,_,w,_,u,_,_,rfl⟩ := mem_rows.mp edge
  have c := dilate_cover sid edge (lo x (by simp)) (lo y (by simp))
    (lo w (by simp)) (lo u (by simp))
  have bx := bud x (by simp)
  have by' := bud y (by simp)
  have bw := bud w (by simp)
  have bu := bud u (by simp)
  simp only [sum,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  omega

/-- Unconditional form: the four label prefixes together lose `J - 4τ(J)`,
with `τ(J) = J - best J`, up to the four overhangs. The lower bound on
the sum of shortfalls is positive if `4 * best J > 3 * J + Σ overhang`. -/
theorem dilate_pay {N : Nat} {A V : List Nat} (sid : IsCubeSidon A)
    {e : List Nat} (edge : e ∈ rows V) {J : Nat} (lo : ∀ v ∈ e, J ≤ N/v) :
    J + 4 * best J ≤ 4 * J + (sum e (shortfall A N) +
      sum e (fun v => overhang J (N/v))) := by
  obtain ⟨x,_,y,_,w,_,u,_,_,rfl⟩ := mem_rows.mp edge
  have c := dilate_cover sid edge (lo x (by simp)) (lo y (by simp))
    (lo w (by simp)) (lo u (by simp))
  have mx := missing_le A (v := x) (lo x (by simp))
  have my := missing_le A (v := y) (lo y (by simp))
  have mw := missing_le A (v := w) (lo w (by simp))
  have mu := missing_le A (v := u) (lo u (by simp))
  simp only [sum,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  omega

/-! ### R125. Exact allowances and joint tests on several axes -/

/-- The sharp unit-rate allowance is determined by the optimum after
removing the *whole* progression. Looking only at optimal lists in the
original prefix can underestimate this allowance. -/
theorem allowance_iff (m q J z : Nat) :
    (∀ B, feasible m B → (missingAt B q J).length ≤ z + (best m - B.length)) ↔
    J + opt (LayerCheck.remove (List.range' 1 m) ((List.range' 1 J).map (q*·))) ≤
      z + best m := by
  let V := (List.range' 1 J).map (q*·)
  let W := LayerCheck.remove (List.range' 1 m) V
  have inside : W ⊆ List.range' 1 m := List.filter_sublist.subset
  have cap (B) (f : feasible m B) : B.length ≤ best m :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 B f.1 f.2.1 f.2.2
  constructor
  · intro h
    obtain ⟨B,nd,s,sid,maximal⟩ := cubeSidon_maximum W
    have fb : feasible m B := ⟨nd,List.Subset.trans s inside,sid⟩
    have e : missingAt B q J = List.range' 1 J := by
      apply List.filter_eq_self.mpr
      intro i hi
      have n : q*i ∉ B := by
        intro u
        have k : q*i ∈ V := List.mem_map.mpr ⟨i,hi,rfl⟩
        have := (List.mem_filter.mp (s u)).2
        simp [k] at this
      simp [n]
    have a := h B fb
    rw [e,List.length_range'] at a
    have b : opt W ≤ B.length := by
      have u := Classical.choose_spec (cubeSidon_maximum W)
      exact maximal _ u.1 u.2.1 u.2.2.1
    change J + opt W ≤ _
    have := cap B fb
    omega
  · intro h B fb
    let U := B.filter fun x => decide (x ∈ V)
    let R := LayerCheck.remove B V
    have size : R.length ≤ opt W := by
      refine (Classical.choose_spec (cubeSidon_maximum W)).2.2.2 R
        (fb.1.sublist List.filter_sublist) ?_ (fb.2.2.subset List.filter_sublist.subset)
      intro x hx
      have y := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨fb.2.1 y.1,y.2⟩
    have use : U.length ≤ (sectionAt B q J).length := by
      have nu : U.Nodup := fb.1.sublist List.filter_sublist
      have sub : U ⊆ (sectionAt B q J).map (q*·) := by
        intro x hx
        have y := List.mem_filter.mp hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (show x ∈ V from of_decide_eq_true y.2)
        exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,decide_eq_true y.1⟩,rfl⟩
      simpa using nu.length_le_of_subset sub
    have u : U.length + R.length = B.length :=
      MinimalCover.filter_split (fun x => decide (x ∈ V)) B
    have v := MinimalCover.filter_split (fun i => decide (q*i ∈ B)) (List.range' 1 J)
    rw [List.length_range'] at v
    change (sectionAt B q J).length + (missingAt B q J).length = J at v
    change J + opt W ≤ _ at h
    omega

def JointPays (N : Nat) (S : List Nat) (F : List Line) (price : Nat) :=
  ∀ B : Nat → List Nat, (∀ t ∈ S, feasible (N/t) (B t)) →
    (∀ L ∈ F, L.blocked N B) → price ≤ sum S (fun t => best (N/t) - (B t).length)

theorem joint_pay {N : Nat} {S A : List Nat} {F : List Line} {p : Nat}
    (own : S ⊆ children N) (real : ∀ L ∈ F, L.realized S)
    (pay : JointPays N S F p) (sid : IsCubeSidon A) :
    p ≤ sum S (shortfall A N) :=
  pay (traceAt N A) (fun t ht =>
    section_ok sid (mem_children.mp (own ht)).1.pos (N/t))
    (fun L hL => Line.blocked_of_sidon (real L hL) sid N)

/-- The price of a group is paid once per distinct owner, even on a
cycle of lines. Across groups the mixed moment controls overlaps. -/
theorem joint_moment {α : Type} {N : Nat} {E : List α}
    {O : α → List Nat} {F : α → List Line} {p : α → Nat}
    (valid : ∀ e ∈ E, (O e).Nodup ∧ O e ⊆ children N)
    (real : ∀ e ∈ E, ∀ L ∈ F e, L.realized (O e))
    (pay : ∀ e ∈ E, JointPays N (O e) (F e) (p e)) :
    (sum E p)^2 ≤ loss best N * mixedMoment (children N) E O p := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  exact Nat.le_trans (weighted_charge (Density.nodup _ _) valid (fun e he =>
    joint_pay (valid e he).2 (real e he) (pay e he) sid))
    (Nat.mul_le_mul_right _ (total_shortfall N))

theorem joint_pack {α : Type} {N : Nat} {E : List α}
    {O : α → List Nat} {F : α → List Line} {p : α → Nat}
    (nd : (E.map O).flatten.Nodup) (sub : (E.map O).flatten ⊆ children N)
    (real : ∀ e ∈ E, ∀ L ∈ F e, L.realized (O e))
    (pay : ∀ e ∈ E, JointPays N (O e) (F e) (p e)) :
    sum E p ≤ loss best N := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  let s := shortfall (bestSet N) N
  have u : sum E p ≤ sum E (fun e => sum (O e) s) :=
    Half.mono (fun e he => joint_pay (fun t ht => sub (List.mem_flatten.mpr
      ⟨O e,List.mem_map.mpr ⟨e,he,rfl⟩,ht⟩)) (real e he) (pay e he) sid)
  have f := sum_flat_any (E.map O) s
  rw [show sum (E.map O) (fun l => sum l s) = sum E (fun e => sum (O e) s)
      by simp [sum,Function.comp_def]] at f
  rw [f] at u
  exact Nat.le_trans u (Nat.le_trans (sum_subset nd (Density.nodup _ _) sub s)
    (total_shortfall N))

/-! ### R126 · The generic ceiling on a price

`slot_budget` and `dilate_pay` lower-bound a price by `J - Σ z`, the columns
beyond the owners' combined allowances. The results below are the converse
direction, valid for *any* family of lines and any set of owners: a single
simultaneously feasible, blocking choice of lists caps the price by its own
total shortfall. With explicit deletion lists and a cover certificate per
owner the hypotheses are decidable, so a family can be certified free. -/

/-- Any simultaneously feasible blocking choice `A` caps the price:
the shortfall of `A` is an upper bound for every provable price. -/
theorem price_le {N : Nat} {S : List Nat} {F : List Line} {p : Nat}
    {A : Nat → List Nat} {top c : Nat → Nat}
    (ok : ∀ t ∈ S, feasible (N/t) (A t))
    (hi : ∀ t ∈ S, best (N/t) ≤ top t)
    (room : ∀ t ∈ S, top t ≤ (A t).length + c t)
    (blk : ∀ L ∈ F, L.blocked N A)
    (pay : JointPays N S F p) : p ≤ sum S c :=
  Nat.le_trans (pay A ok blk) (Half.mono fun t ht => by
    have := hi t ht
    have := room t ht
    omega)

/-- Lists that stay optimal at every owner and still block the family
prove that the family is free. -/
theorem price_zero {N : Nat} {S : List Nat} {F : List Line}
    {A : Nat → List Nat}
    (ok : ∀ t ∈ S, feasible (N/t) (A t))
    (full : ∀ t ∈ S, best (N/t) ≤ (A t).length)
    (blk : ∀ L ∈ F, L.blocked N A) : ¬ JointPays N S F 1 := by
  intro pay
  have h := price_le (top := fun t => (A t).length) (c := fun _ => 0)
    ok full (fun _ _ => Nat.le_refl _) blk pay
  rw [Half.const] at h
  omega

/-- Decidable version. `D t` lists the points deleted at owner `t`, the
`LayerCheck` test certifies that the remaining list is cube-Sidon and `k t`
is any verified lower bound for the internal cover number, so that at most
`k t` deletions keep the list optimal. -/
theorem free_of_check {N : Nat} {S : List Nat} {F : List Line}
    {D : Nat → List Nat} {k : Nat → Nat}
    (test : ∀ t ∈ S, LayerCheck.test (LayerCheck.remove (List.range' 1 (N/t)) (D t)) = true)
    (cert : ∀ t ∈ S, k t ≤ tau (rows (List.range' 1 (N/t))))
    (room : ∀ t ∈ S, N/t ≤ (LayerCheck.remove (List.range' 1 (N/t)) (D t)).length + k t)
    (blk : ∀ L ∈ F, L.blocked N (fun t => LayerCheck.remove (List.range' 1 (N/t)) (D t))) :
    ¬ JointPays N S F 1 := by
  refine price_zero (A := fun t => LayerCheck.remove (List.range' 1 (N/t)) (D t))
    (fun t ht => ?_) (fun t ht => ?_) blk
  · have h := Bool.and_eq_true _ _ |>.mp (test t ht)
    exact ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',List.filter_sublist.subset,
      SortCheck.sidon_of_check 20 h.1 h.2⟩
  · have eq := opt_add_tau (V := List.range' 1 (N/t)) List.nodup_range'
    rw [List.length_range'] at eq
    have := cert t ht
    have := room t ht
    unfold best
    omega

namespace TwoAxes

/-- A witness on the whole prefix and a cover lower bound off the
specified marks certify that every optimum meets the marks. -/
theorem pinned {m k : Nat} {J D : List Nat} {tree : Branch.Tree}
    (w : LayerCheck.test (LayerCheck.remove (List.range' 1 m) D) = true)
    (check : Branch.check (LayerCheck.inside
      (LayerCheck.remove (List.range' 1 m) J) []) (fun _ => false) tree [] [] k = true)
    (size : (LayerCheck.remove (List.range' 1 m) J).length <
      (LayerCheck.remove (List.range' 1 m) D).length + k)
    {A : List Nat} (f : feasible m A) (full : best m ≤ A.length) :
    ∃ x ∈ J, x ∈ A := by
  let V := LayerCheck.remove (List.range' 1 m) J
  let W := LayerCheck.remove (List.range' 1 m) D
  have up : k ≤ tau (rows V) := by
    simpa [internal] using Verified.lower_internal check
  have cap := opt_add_tau (V := V) (List.Nodup.sublist List.filter_sublist List.nodup_range')
  have sw : IsCubeSidon W :=
    SortCheck.sidon_of_check 20 (Bool.and_eq_true _ _ |>.mp w).1 (Bool.and_eq_true _ _ |>.mp w).2
  have lo : W.length ≤ best m := (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 W
    (List.Nodup.sublist List.filter_sublist List.nodup_range') List.filter_sublist.subset sw
  apply Classical.byContradiction
  intro no
  have sub : A ⊆ V := by
    intro x hx
    have d : x ∉ J := fun hj => no ⟨x,hj,hx⟩
    exact List.mem_filter.mpr ⟨f.2.1 hx,by simp [d]⟩
  have high : A.length ≤ opt V :=
    (Classical.choose_spec (cubeSidon_maximum V)).2.2.2 A f.1 sub f.2.2
  change V.length < W.length + k at size
  omega

private def cuts40 : Branch.Tree := .leaf 1 [([[4,32,18,30]],1),([[10,27,19,24]],1),([[17,39,26,36]],1),
      ([[2,16,9,15],[2,34,15,33],[9,34,16,33]],1)]

private def cuts61 : Branch.Tree := .leaf 4 [([[3,60,22,59]],2),([[4,32,18,30]],3),([[6,48,27,45]],1),
      ([[8,53,29,50]],2),([[12,51,38,43]],3),([[17,39,26,36]],1),([[20,54,38,48]],1),
      ([[1,12,9,10],[9,34,16,33],[12,40,31,33]],1),
      ([[2,16,9,15],[2,34,15,33],[9,34,16,33]],3),
      ([[2,24,18,20],[6,48,27,45],[10,27,19,24]],1),
      ([[3,60,22,59],[5,60,45,50],[8,53,29,50]],2),
      ([[4,48,36,40],[17,55,24,54],[17,39,26,36]],1),
      ([[10,27,19,24],[17,55,24,54],[17,39,26,36]],2)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem center {A : List Nat} (f : feasible 34 A) (full : best 34 ≤ A.length) :
    33 ∈ A ∨ 34 ∈ A := by
  have h := pinned (J := [33,34]) (D := [9,10,18,33]) (k := 3)
    (tree := .leaf 1 [([[4,32,18,30]],1),([[1,12,9,10],[2,16,9,15],[10,27,19,24]],1)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) f full
  simpa using h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem mark40 {A : List Nat} (f : feasible 40 A) (full : best 40 ≤ A.length) :
    38 ∈ A := by
  have h := pinned (J := [38]) (D := [9,18,19,33,36]) (k := 5)
    (tree := cuts40)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) f full
  simpa using h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem mark61 {A : List Nat} (f : feasible 61 A) (full : best 61 ≤ A.length) :
    57 ∈ A := by
  have h := pinned (J := [57]) (D := [3,9,17,18,19,33,38,48,50]) (k := 9)
    (tree := cuts61)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) f full
  simpa using h

private theorem tiny {m x : Nat} (sm : m ≤ 7) (p : 0 < x) (le : x ≤ m)
    {A : List Nat} (f : feasible m A) (full : best m ≤ A.length) : x ∈ A := by
  have hw : ∀ e ∈ rows (List.range' 1 m), x ∉ e := by
    intro e he
    have sub : List.range' 1 m ⊆ List.range' 1 7 := by
      intro i hi
      have := List.mem_range'_1.mp hi
      exact List.mem_range'_1.mpr (by omega)
    obtain ⟨a,ma,b,mb,c,mc,d,md,r,rfl⟩ := mem_rows.mp he
    have u : [a,b,c,d] ∈ rows (List.range' 1 7) :=
      mem_rows.mpr ⟨a,sub ma,b,sub mb,c,sub mc,d,sub md,r,rfl⟩
    rw [show rows (List.range' 1 7) = [] by decide +kernel] at u
    contradiction
  have cost := Free.pay (W := [x]) f (by simp) (by simpa using hw)
    (fun y hy => by
      have : y = x := by simpa using hy
      exact List.mem_range'_1.mpr (by omega))
  by_cases b : x ∈ A
  · exact b
  · simp [b] at cost
    omega

def N := 71886541097680
def a := 9019028309293
def b := 12490530746149
def c := 1175658655811
def d := 17151408526303
def e := 23632462370849
def f := 1761238803859
def g := 2101945646131
def sites := [a,b,c,d,e,f,g]
def first : Line := ⟨[a,g,b,c],fun t => if t = g then 11 else if t = c then 19 else 1⟩
def second : Line := ⟨[d,g,e,f],fun t => if t = g then 17 else if t = f then 19 else 1⟩

theorem realized : ∀ L ∈ [first,second], L.realized sites := by
  intro L h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> refine ⟨by decide,by decide,_,Verified.row (by decide)
    (List.Subset.refl _)⟩

private theorem trace_mem {m q j : Nat} {B : List Nat} (lo : 1 ≤ j) (hi : j ≤ m/q)
    (mem : q*j ∈ B) : j ∈ traceAt m B q :=
  List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,by omega⟩,decide_eq_true mem⟩

/-- The two last columns force incompatible omissions at a common
child. This charges one after all seven lists have been reoptimized. -/
theorem joint : JointPays N sites [first,second] 1 := by
  intro B ok block
  apply Nat.le_of_not_gt
  intro low
  have all (t) (ht : t ∈ sites) : best (N/t) ≤ (B t).length := by
    have l := le_sum ht (fun x => best (N/x) - (B x).length)
    omega
  have pair : 33 ∈ B g ∨ 34 ∈ B g :=
    center (ok g (by decide)) (all g (by decide))
  rcases pair with h|h
  · apply block first (by simp) 3
    intro t ht
    change t ∈ [a,g,b,c] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> apply trace_mem (by decide) (by decide)
    · exact tiny (by decide) (by decide) (by decide) (ok a (by decide)) (all a (by decide))
    · exact h
    · exact tiny (by decide) (by decide) (by decide) (ok b (by decide)) (all b (by decide))
    · exact mark61 (ok c (by decide)) (all c (by decide))
  · apply block second (by simp) 2
    intro t ht
    change t ∈ [d,g,e,f] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> apply trace_mem (by decide) (by decide)
    · exact tiny (by decide) (by decide) (by decide) (ok d (by decide)) (all d (by decide))
    · exact h
    · exact tiny (by decide) (by decide) (by decide) (ok e (by decide)) (all e (by decide))
    · exact mark40 (ok f (by decide)) (all f (by decide))

/-- The large-scale closure checks are separate from the local proof. -/
theorem root (sub : sites ⊆ children N) : 1 ≤ loss best N := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  exact Nat.le_trans (joint_pay sub realized joint sid)
    (Nat.le_trans (sum_subset (by decide) (Density.nodup _ _) sub _) (total_shortfall N))

private def top (t : Nat) :=
  if t = c then 52 else if t = f then 35 else if t = g then 30 else N/t

private theorem top_checked {m k : Nat} {tree : Branch.Tree}
    (check : Branch.check (LayerCheck.inside (List.range' 1 m) []) (fun _ => false)
      tree [] [] k = true) : best m + k ≤ m := by
  have h : k ≤ tau (rows (List.range' 1 m)) := by
    simpa [internal] using Verified.lower_internal check
  have eq := opt_add_tau (V := List.range' 1 m) List.nodup_range'
  rw [List.length_range'] at eq
  unfold best
  omega

set_option maxHeartbeats 4000000 in
private theorem top_bound (t) : best (N/t) ≤ top t := by
  unfold top
  split
  · subst t
    change best 61 ≤ 52
    have := top_checked (m := 61) (k := 9) (tree := cuts61) (by decide +kernel)
    omega
  split
  · subst t
    change best 40 ≤ 35
    have := top_checked (m := 40) (k := 5) (tree := cuts40) (by decide +kernel)
    omega
  split
  · subst t
    change best 34 ≤ 30
    have := top_checked (m := 34) (k := 4) (tree := .leaf 1 [([[4,32,18,30]],1),
      ([[10,27,19,24]],1),([[2,16,9,15],[2,34,15,33],[9,34,16,33]],1)])
      (by decide +kernel)
    omega
  · have eq := opt_add_tau (V := List.range' 1 (N/t)) List.nodup_range'
    rw [List.length_range'] at eq
    unfold best
    omega

private def choice (Z : List Nat) (t : Nat) :=
  LayerCheck.remove (List.range' 1 (N/t)) (if t = c then [3,9,17,18,19,33,38,48,50]
    else if t = f then [9,18,19,33,36] else if t = g then [9,10,18] ++ Z else [])

private theorem witness {Z : List Nat} {F : List Line} {k : Nat}
    (valid : ∀ t ∈ sites, LayerCheck.test (choice Z t) = true)
    (low : sum sites (fun t => top t - (choice Z t).length) < k)
    (empty : ∀ L ∈ F, g ∈ L.owners ∧ ∀ j ∈ traceAt (N/g) (choice Z g) (L.step g),
      ¬∀ t ∈ L.owners, j ∈ traceAt (N/t) (choice Z t) (L.step t)) :
    ¬JointPays N sites F k := by
  intro pay
  have ok : ∀ t ∈ sites, feasible (N/t) (choice Z t) := by
    intro t ht
    have h := Bool.and_eq_true _ _ |>.mp (valid t ht)
    exact ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',List.filter_sublist.subset,
      SortCheck.sidon_of_check 20 h.1 h.2⟩
  have hit := pay (choice Z) ok (fun L hl j all =>
    (empty L hl).2 j (all g (empty L hl).1) all)
  exact Nat.not_lt_of_ge (Nat.le_trans hit (Half.mono
    (fun t _ => Nat.sub_le_sub_right (top_bound t) _))) low

/- Neither whole line forces any loss separately. Their joint price
is exactly one, already when only their last columns are used for the
lower bound. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem separation :
    (¬JointPays N sites [first] 1) ∧ (¬JointPays N sites [second] 1) ∧
    JointPays N sites [first,second] 1 ∧ ¬JointPays N sites [first,second] 2 := by
  refine ⟨witness (Z := [33]) ?_ ?_ ?_,witness (Z := [34]) ?_ ?_ ?_,joint,
    witness (Z := [33,34]) ?_ ?_ ?_⟩
  all_goals decide +kernel

end TwoAxes

/-! ### R127. Charging the cost of restoring exact child optima

A test is one specified column of one line. Keep multiplicities.
Measure distance only on the tests for which an omission is lost.
An optimal replacement of a child list can depend on that list. -/
namespace Restore
open Classical

def full (m : Nat) (A : List Nat) := feasible m A ∧ best m ≤ A.length

/-- Count occurrences, including several columns at the same mark. -/
def again (M F O : List Nat) :=
  sum M (fun x => if x ∈ F ∧ x ∈ O then 1 else 0)

def Can (m : Nat) (M : List Nat) (k a : Nat) :=
  ∀ B, feasible m B → ∃ O, full m O ∧
    again M (LayerCheck.remove M B) O ≤ a + k * (best m - B.length)

/-- Exact test using only subsets of the marked coordinates, including
the empty mask. The optimal lists O need not omit the whole mask. -/
theorem can_iff (m : Nat) (M : List Nat) (k a : Nat) :
    Can m M k a ↔ ∀ F : List Nat, F ⊆ M → ∃ O, full m O ∧
      again M F O ≤ a + k * (best m -
        opt (LayerCheck.remove (List.range' 1 m) F)) := by
  constructor
  · intro restore F sub
    let V := LayerCheck.remove (List.range' 1 m) F
    let B := Classical.choose (cubeSidon_maximum V)
    have h := Classical.choose_spec (cubeSidon_maximum V)
    have b : B ⊆ V := h.2.1
    obtain ⟨O,u,c⟩ := restore B ⟨h.1,List.Subset.trans b List.filter_sublist.subset,h.2.2.1⟩
    refine ⟨O,u,Nat.le_trans (Half.mono ?_) c⟩
    intro x hx
    by_cases v : x ∈ F ∧ x ∈ O
    · have nb : x ∉ B := by
        intro z
        have := (List.mem_filter.mp (b z)).2
        simp [v.1] at this
      have mem : x ∈ LayerCheck.remove M B := List.mem_filter.mpr ⟨sub v.1,by simp [nb]⟩
      simp [v,mem]
    · simp [v]
  · intro test B ok
    let F := LayerCheck.remove M B
    obtain ⟨O,u,c⟩ := test F List.filter_sublist.subset
    refine ⟨O,u,Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left k
      (Nat.sub_le_sub_left ?_ _)) _)⟩
    refine (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 B ok.1 ?_ ok.2.2
    intro x hx
    have nf : x ∉ F := by simp [F,LayerCheck.remove,hx]
    exact List.mem_filter.mpr ⟨ok.2.1 hx,by simp [nf]⟩

structure Test where
  line : Line
  col : Nat

def marksAt (C : List Test) (t : Nat) :=
  (C.filter fun c => decide (t ∈ c.line.owners)).map (fun c => c.line.step t * c.col)

def live (O : Nat → List Nat) (c : Test) :=
  ∀ t ∈ c.line.owners, c.line.step t * c.col ∈ O t

def exposed (C : List Test) (O : Nat → List Nat) :=
  sum C (fun c => if live O c then 1 else 0)

def reopened (c : Test) (t : Nat) (B O : List Nat) :=
  if t ∈ c.line.owners ∧ c.line.step t * c.col ∉ B ∧ c.line.step t * c.col ∈ O
  then 1 else 0

theorem count (C : List Test) (t : Nat) (B O : List Nat) :
    sum C (fun c => reopened c t B O) =
      again (marksAt C t) (LayerCheck.remove (marksAt C t) B) O := by
  let M := marksAt C t
  have eq : again M (LayerCheck.remove M B) O =
      sum M (fun x => if x ∉ B ∧ x ∈ O then 1 else 0) := by
    refine Half.congr_sum ?_
    intro x hx
    simp [LayerCheck.remove,hx]
  rw [eq]
  unfold M marksAt
  simp only [sum,List.map_map,Function.comp_def]
  rw [← sum,← sum,Half.filter_sum]
  apply Half.congr_sum
  intro c _
  by_cases h : t ∈ c.line.owners <;> simp [reopened,h]

private theorem at_le {S : List Nat} {t : Nat} (h : t ∈ S) (f : Nat → Nat) :
    f t ≤ sum S f := by
  obtain ⟨X,Y,rfl⟩ := List.append_of_mem h
  simp only [sum,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

/-- Restoring a feasible blocking tuple reopens each live column at
least once. There is no disjointness assumption, even within a line. -/
theorem total {C : List Test} {S : List Nat} {B : Nat → List Nat}
    (own : ∀ c ∈ C, c.line.owners ⊆ S)
    (hit : ∀ c ∈ C, ¬live B c) (O : Nat → List Nat) :
    exposed C O ≤ sum S (fun t =>
      again (marksAt C t) (LayerCheck.remove (marksAt C t) (B t)) (O t)) := by
  simp only [← count]
  rw [Half.transpose]
  apply Half.mono
  intro c hc
  by_cases h : live O c
  · obtain ⟨t,ht,out⟩ : ∃ t ∈ c.line.owners, c.line.step t * c.col ∉ B t := by
      apply Classical.byContradiction
      intro no
      exact hit c hc (fun t ht => Classical.byContradiction (fun n => no ⟨t,ht,n⟩))
    apply Nat.le_trans _ (at_le (own c hc ht) _)
    simp [reopened,h,ht,out,h t ht]
  · simp [h]

theorem charge {C : List Test} {S : List Nat} {B : Nat → List Nat}
    {N k z : Nat} {a : Nat → Nat}
    (own : ∀ c ∈ C, c.line.owners ⊆ S)
    (hit : ∀ c ∈ C, ¬live B c)
    (ok : ∀ t ∈ S, feasible (N/t) (B t))
    (restore : ∀ t ∈ S, Can (N/t) (marksAt C t) k (a t))
    (floorZ : ∀ O, (∀ t ∈ S, full (N/t) (O t)) → z ≤ exposed C O) :
    z ≤ sum S a + k * sum S (fun t => best (N/t) - (B t).length) := by
  have all : ∀ t, ∃ U, t ∈ S → full (N/t) U ∧
      again (marksAt C t) (LayerCheck.remove (marksAt C t) (B t)) U ≤
        a t + k * (best (N/t) - (B t).length) := by
    intro t
    by_cases ht : t ∈ S
    · obtain ⟨U,h⟩ := restore t ht _ (ok t ht)
      exact ⟨U,fun _ => h⟩
    · exact ⟨[],fun m => (ht m).elim⟩
  obtain ⟨O,r⟩ := Classical.axiomOfChoice all
  have b := Half.mono (L := S) (fun t ht => (r t ht).2)
  rw [Half.add,Half.mul] at b
  exact Nat.le_trans (floorZ O (fun t ht => (r t ht).1)) (Nat.le_trans (total own hit O) b)

/-- A loss certificate on any collection of columns, for the line
family containing them. Only exact optima enter the global test. -/
theorem pays {C : List Test} {S : List Nat} {F : List Line}
    {N k z p : Nat} {a : Nat → Nat}
    (valid : ∀ c ∈ C, c.line ∈ F ∧ c.line.owners ⊆ S ∧ 0 < c.col ∧
      ∀ t ∈ c.line.owners, c.col ≤ (N/t)/c.line.step t)
    (restore : ∀ t ∈ S, Can (N/t) (marksAt C t) k (a t))
    (floorZ : ∀ O, (∀ t ∈ S, full (N/t) (O t)) → z ≤ exposed C O)
    (threshold : sum S a + k * (p-1) < z) :
    JointPays N S F p := by
  intro B ok blk
  have hit : ∀ c ∈ C, ¬live B c := by
    intro c hc h
    obtain ⟨mem,_,lo,hi⟩ := valid c hc
    apply blk c.line mem c.col
    intro t ht
    have l := hi t ht
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,by omega⟩,decide_eq_true (h t ht)⟩
  have b := charge (fun c hc => (valid c hc).2.1) hit ok restore floorZ
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans b (Nat.add_le_add_left
    (Nat.mul_le_mul_left k (by omega)) _)) threshold

/-- For the actual root one can take S to be the entire child list.
The range tests allow arbitrary common columns. -/
theorem root {C : List Test} {N k z : Nat} {a : Nat → Nat}
    (valid : ∀ c ∈ C, c.line.realized (children N) ∧ 0 < c.col ∧
      ∀ t ∈ c.line.owners, c.col ≤ (N/t)/c.line.step t)
    (restore : ∀ t ∈ children N, Can (N/t) (marksAt C t) k (a t))
    (floorZ : ∀ O, (∀ t ∈ children N, full (N/t) (O t)) → z ≤ exposed C O) :
    z ≤ sum (children N) a + k * loss best N := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  let B := traceAt N (bestSet N)
  have ok : ∀ t ∈ children N, feasible (N/t) (B t) :=
    fun t ht => section_ok sid (mem_children.mp ht).1.pos (N/t)
  have hit : ∀ c ∈ C, ¬live B c := by
    intro c hc h
    obtain ⟨r,lo,hi⟩ := valid c hc
    apply Line.blocked_of_sidon r sid N c.col
    intro t ht
    have l := hi t ht
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,by omega⟩,decide_eq_true (h t ht)⟩
  exact Nat.le_trans (charge (fun c hc => (valid c hc).1.1) hit ok restore floorZ)
    (Nat.add_le_add_left (Nat.mul_le_mul_left k (total_shortfall N)) _)

/- Even without repeated marks, the factor one is false. At 16
each optimum keeps both 10 and 15, but losing just one point allows
both omissions. Both marks are on the same step-five progression. -/
set_option maxHeartbeats 1500000 in
theorem double : ¬Can 16 [10,15] 1 0 := by
  intro r
  let B := LayerCheck.remove (List.range' 1 16) [10,15]
  have ok : feasible 16 B := by
    have test : LayerCheck.test B = true := by decide +kernel
    have h := Bool.and_eq_true _ _ |>.mp test
    exact ⟨List.Nodup.sublist List.filter_sublist List.nodup_range',List.filter_sublist.subset,
      SortCheck.sidon_of_check 20 h.1 h.2⟩
  obtain ⟨O,⟨f,u⟩,bound⟩ := r B ok
  have ten : 10 ∈ O := by
    have h := TwoAxes.pinned (J := [10]) (D := [9]) (k := 1)
      (tree := .leaf 1 [([[2,16,9,15]],1)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) f u
    simpa using h
  have fifteen : 15 ∈ O := by
    have h := TwoAxes.pinned (J := [15]) (D := [9]) (k := 1)
      (tree := .leaf 1 [([[1,12,9,10]],1)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) f u
    simpa using h
  have low : 1 ≤ tau (rows (List.range' 1 16)) := by
    have check : Branch.check (LayerCheck.inside (List.range' 1 16) []) (fun _ => false)
        (.leaf 1 [([[1,12,9,10]],1)]) [] [] 1 = true := by decide +kernel
    simpa [internal] using Verified.lower_internal check
  have eq := opt_add_tau (V := List.range' 1 16) List.nodup_range'
  rw [List.length_range'] at eq
  rw [show LayerCheck.remove [10,15] B = [10,15] by decide +kernel,
      show B.length = 14 by decide +kernel] at bound
  simp [again,sum,ten,fifteen,best] at bound
  omega


/-! ### R128. Generic refutations and the trivial allowance

`double` was a hand certificate for one mask. The next lemma turns any
feasible witness whose missing marks are all forced into every optimum
into a lower bound for the allowance, with multiplicity. -/

/-- Marks of `M` missed by `B`, counted once per tested column. -/
def missed (M B : List Nat) := (LayerCheck.remove M B).length

private theorem missed_sum (M B : List Nat) :
    missed M B = sum M (fun x => if x ∉ B then 1 else 0) := by
  induction M with
  | nil => rfl
  | cons x M ih => by_cases h : x ∈ B <;> simp_all [missed,LayerCheck.remove,sum] <;> omega

/-- Any feasible `B` of shortfall at most `c` whose missing marks are pinned
in every optimum forces the allowance up to the number of missed marks. -/
theorem not_can_of_pinned {m k a c : Nat} {M B : List Nat}
    (hB : feasible m B) (short : best m - B.length ≤ c)
    (pin : ∀ O, full m O → ∀ x ∈ M, x ∉ B → x ∈ O)
    (big : a + k * c < missed M B) : ¬ Can m M k a := by
  intro r
  obtain ⟨O,hO,bound⟩ := r B hB
  have eq : again M (LayerCheck.remove M B) O = missed M B := by
    rw [missed_sum]
    refine Half.congr_sum ?_
    intro x hx
    by_cases h : x ∈ B
    · simp [h,LayerCheck.remove]
    · have mem : x ∈ LayerCheck.remove M B := List.mem_filter.mpr ⟨hx,by simp [h]⟩
      simp [h,mem,pin O hO x hx h]
  rw [eq] at bound
  have := Nat.le_trans bound (Nat.add_le_add_left (Nat.mul_le_mul_left k short) _)
  omega

/-- The allowance only ever has to be weakened. -/
theorem can_mono {m k k' a a' : Nat} {M : List Nat} (hk : k ≤ k') (ha : a ≤ a')
    (h : Can m M k a) : Can m M k' a' := by
  intro B ok
  obtain ⟨O,hO,b⟩ := h B ok
  exact ⟨O,hO,Nat.le_trans b (Nat.add_le_add ha (Nat.mul_le_mul_right _ hk))⟩

/-- Every mask admits the trivial allowance: one per tested column.
So `a_t(k)` is always finite and at most the number of marks. -/
theorem can_trivial (m : Nat) (M : List Nat) (k : Nat) : Can m M k M.length := by
  intro B _
  obtain ⟨nd,sub,sid,_⟩ := Classical.choose_spec (cubeSidon_maximum (List.range' 1 m))
  refine ⟨Classical.choose (cubeSidon_maximum (List.range' 1 m)),
    ⟨⟨nd,sub,sid⟩,Nat.le_refl _⟩,?_⟩
  have h1 : again M (LayerCheck.remove M B)
      (Classical.choose (cubeSidon_maximum (List.range' 1 m))) ≤ M.length := by
    unfold again
    have h := Half.mono (L := M)
      (f := fun x => if x ∈ LayerCheck.remove M B ∧
        x ∈ Classical.choose (cubeSidon_maximum (List.range' 1 m)) then 1 else 0)
      (g := fun _ => 1) (fun x _ => by split <;> simp)
    simpa [Half.const] using h
  exact Nat.le_trans h1 (Nat.le_add_right _ _)

/-- The immediate bound for one mark at any slope. See `can_single`
below for the sharp zero allowance at slope one. -/
theorem can_one (m : Nat) (x : Nat) (k : Nat) : Can m [x] k 1 :=
  can_trivial m [x] k
end Restore

/-! ### R129. Restoration at positive slope and column assignments -/

namespace Restore

/-- At zero shortfall use the list itself. Otherwise even the trivial
distance has already been paid for up to k. Multiplicities are allowed. -/
theorem can_length (m : Nat) (M : List Nat) (k : Nat) :
    Can m M k (M.length - k) := by
  intro B ok
  by_cases opt : best m ≤ B.length
  · refine ⟨B,⟨ok,opt⟩,?_⟩
    have e : again M (LayerCheck.remove M B) B = sum M (fun _ => 0) := by
      refine Half.congr_sum ?_
      intro x _
      by_cases h : x ∈ B <;> simp [h,LayerCheck.remove]
    rw [e,Half.const,Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨O,u,c⟩ := can_trivial m M 0 B ok
  refine ⟨O,u,?_⟩
  have := Nat.le_mul_of_pos_right k (by omega : 0 < best m - B.length)
  omega

theorem can_single (m x : Nat) : Can m [x] 1 0 :=
  can_length m [x] 1

end Restore

namespace Assignment
open Classical Restore

/-- Columns are indexed by natural numbers. The list of indices may be
sorted in any order. Each column is paid by a single incident owner. -/
def assigned (J : List Nat) (p : Nat → Nat) (t : Nat) :=
  J.filter fun j => decide (p j = t)

def Pays (S J : List Nat) (A : Nat → List Nat) (g : Nat → List Nat → Nat) (d : Nat) :=
  ∀ p : Nat → Nat, (∀ j ∈ J, p j ∈ A j) →
    d ≤ sum S (fun t => g t (assigned J p t))

def site (c : Test) (t : Nat) := c.line.step t * c.col

def remaining (N : Nat) (C : Nat → Test) (t : Nat) (L : List Nat) :=
  LayerCheck.remove (List.range' 1 (N/t)) (L.map (fun j => site (C j) t))

def cost (N : Nat) (C : Nat → Test) (t : Nat) (L : List Nat) :=
  best (N/t) - opt (remaining N C t L)

def Blocks (N : Nat) (S J : List Nat) (C : Nat → Test) (d : Nat) :=
  ∀ B : Nat → List Nat, (∀ t ∈ S, feasible (N/t) (B t)) →
    (∀ j ∈ J, ¬live B (C j)) →
    d ≤ sum S (fun t => best (N/t) - (B t).length)

variable {S J : List Nat} {N d : Nat} {C : Nat → Test}

/-- Exact even with overlapping columns. A blocking tuple chooses an
absent site in each column. Conversely optimize each remaining prefix
separately after assigning the columns. -/
theorem exact_cost :
    Blocks N S J C d ↔ Pays S J (fun j => (C j).line.owners) (cost N C) d := by
  constructor
  · intro blk p valid
    let V := fun t => remaining N C t (assigned J p t)
    let B := fun t => Classical.choose (cubeSidon_maximum (V t))
    have h := fun t => Classical.choose_spec (cubeSidon_maximum (V t))
    have inside (t) : B t ⊆ V t := (h t).2.1
    have ok : ∀ t ∈ S, feasible (N/t) (B t) := fun t _ =>
      ⟨(h t).1,List.Subset.trans (inside t) List.filter_sublist.subset,(h t).2.2.1⟩
    apply blk B ok
    intro j hj all
    have hit := (List.mem_filter.mp (inside (p j) (all _ (valid j hj)))).2
    have m : site (C j) (p j) ∈ (assigned J p (p j)).map (fun i => site (C i) (p j)) :=
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,by simp⟩,rfl⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hit
    exact hit m
  · intro pay B ok hit
    have ex : ∀ j, ∃ t, j ∈ J → t ∈ (C j).line.owners ∧ site (C j) t ∉ B t := by
      intro j
      by_cases hj : j ∈ J
      · apply Classical.byContradiction
        intro no
        exact hit j hj (fun t ht => Classical.byContradiction (fun h => no ⟨t,fun _ => ⟨ht,h⟩⟩))
      exact ⟨0,fun h => (hj h).elim⟩
    obtain ⟨p,hp⟩ := Classical.axiomOfChoice ex
    refine Nat.le_trans (pay p (fun j hj => (hp j hj).1)) (Half.mono ?_)
    intro t ht
    apply Nat.sub_le_sub_left
    have b := ok t ht
    apply (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 (B t) b.1 _ b.2.2
    intro x hx
    refine List.mem_filter.mpr ⟨b.2.1 hx,?_⟩
    have h : x ∉ (assigned J p t).map (fun j => site (C j) t) := by
      intro h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      obtain ⟨m,e⟩ := List.mem_filter.mp hj
      obtain rfl : p j = t := of_decide_eq_true e
      exact (hp j m).2 hx
    simp [h]

/-- A lower certificate on the assignment problem pays directly into Δ. -/
theorem root (valid : ∀ j ∈ J, (C j).line.realized (children N) ∧ 0 < (C j).col ∧
      ∀ t ∈ (C j).line.owners, (C j).col ≤ (N/t)/(C j).line.step t)
    (pay : Pays (children N) J (fun j => (C j).line.owners) (cost N C) d) :
    d ≤ loss best N := by
  have sid : IsCubeSidon (bestSet N) :=
    (Classical.choose_spec (cubeSidon_maximum _)).2.2.1
  let B := traceAt N (bestSet N)
  have ok : ∀ t ∈ children N, feasible (N/t) (B t) :=
    fun t ht => section_ok sid (mem_children.mp ht).1.pos (N/t)
  refine Nat.le_trans (exact_cost.mpr pay B ok ?_)
    (total_shortfall N)
  intro j hj h
  obtain ⟨r,lo,hi⟩ := valid j hj
  apply Line.blocked_of_sidon r sid N (C j).col
  intro t ht
  have l := hi t ht
  exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨lo,by omega⟩,decide_eq_true (h t ht)⟩

/-- Conditioning a cost on assigning column i to u. Leave the constant
term inside the new cost so that repeated reductions compose literally. -/
def force (g : Nat → List Nat → Nat) (i u t : Nat) (L : List Nat) :=
  if u = t then g t (i::L) else g t L

variable {A : Nat → List Nat} {g : Nat → List Nat → Nat} {i u : Nat}

theorem branch (fresh : i ∉ J) :
    Pays S (i::J) A g d ↔ ∀ u ∈ A i, Pays S J A (force g i u) d := by
  constructor
  · intro pay u hu p hp
    let q := fun j => if i = j then u else p j
    have eq (j) (hj : j ∈ J) : q j = p j :=
      ite_eq_right (by rintro rfl; contradiction)
    have valid : ∀ j ∈ i::J, q j ∈ A j := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · simpa [q]
      rw [eq j hj]
      exact hp j hj
    refine Nat.le_trans (pay q valid) (Nat.le_of_eq (Half.congr_sum ?_))
    intro t _
    have same : assigned J q t = assigned J p t :=
      List.filter_congr fun j hj => by rw [eq j hj]
    by_cases h : u = t <;> simp [assigned,q,force,h] at same ⊢ <;> rw [same]
  · intro all p hp
    have b := all (p i) (hp i (.head _)) p (fun j hj => hp j (.tail _ hj))
    refine Nat.le_trans b (Nat.le_of_eq (Half.congr_sum ?_))
    intro t _
    by_cases h : p i = t <;> simp [force,assigned,h]

private theorem single (nd : S.Nodup) (hu : u ∈ S) (z : Nat) :
    sum S (fun t => if u = t then z else 0) = z := by
  have eq : (S.filter fun t => decide (u = t)).Perm [u] := by
    refine (List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) (by simp)).mpr ?_
    intro x
    simp [eq_comm]
    grind
  rw [← Half.filter_sum S (fun t => u = t) (fun _ => z)]
  simp [sum,(eq.map (fun _ => z)).sum_nat]

/-- Only consider sublists of incident columns when comparing marginal costs. -/
def Local (J : List Nat) (A : Nat → List Nat) (t : Nat) (L : List Nat) :=
  L.Sublist J ∧ ∀ j ∈ L, t ∈ A j

private theorem valid_local {p : Nat → Nat} (hp : ∀ j ∈ J, p j ∈ A j) (t : Nat) :
    Local J A t (assigned J p t) := by
  refine ⟨List.filter_sublist,?_⟩
  intro j hj
  obtain ⟨m,e⟩ := List.mem_filter.mp hj
  exact of_decide_eq_true e ▸ hp j m

/-- Compare two options against every possible assignment of the other
columns. The common threshold z can be zero or one for actual costs. -/
theorem prefer {v z : Nat} (nd : S.Nodup) (hu : u ∈ S) (hv : v ∈ S)
    (cheap : ∀ L, Local J A u L → g u (i::L) ≤ g u L + z)
    (expensive : ∀ L, Local J A v L → g v L + z ≤ g v (i::L))
    (pay : Pays S J A (force g i u) d) : Pays S J A (force g i v) d := by
  intro p hp
  let f := fun t => g t (assigned J p t)
  have hi : d ≤ sum S (fun t => f t + (if u = t then z else 0)) := by
    refine Nat.le_trans (pay p hp) (Half.mono ?_)
    intro t _
    by_cases h : u = t
    · subst t
      simpa [f,force] using cheap _ (valid_local hp u)
    simp [f,force,h]
  rw [Half.add,single nd hu,← single nd hv z,← Half.add] at hi
  refine Nat.le_trans hi (Half.mono ?_)
  intro t _
  by_cases h : v = t
  · subst t
    simpa [f,force] using expensive _ (valid_local hp v)
  simp [f,force,h]

/-- If assigning a column to u always costs at most z, and any other
choice always costs at least z, the other branches are unnecessary.
The test may be repeated after any previous forced assignments. -/
theorem peel {z : Nat} (fresh : i ∉ J) (nd : S.Nodup) (own : A i ⊆ S) (hu : u ∈ A i)
    (cheap : ∀ L, Local J A u L → g u (i::L) ≤ g u L + z)
    (other : ∀ v ∈ A i, v ≠ u → ∀ L, Local J A v L → g v L + z ≤ g v (i::L)) :
    Pays S (i::J) A g d ↔ Pays S J A (force g i u) d := by
  rw [branch fresh]
  refine ⟨fun all => all u hu,?_⟩
  intro pay v hv
  by_cases e : v = u
  · subst v
    exact pay
  exact prefer nd (own hu) (own hv) cheap (other v hv e) pay

/-- Deleting a dominated option leaves the exact price unchanged even
when several other options are still active. -/
theorem prune {v z : Nat} (fresh : i ∉ J) (nd : S.Nodup) (own : A i ⊆ S)
    (hu : u ∈ A i) (ne : u ≠ v)
    (cheap : ∀ L, Local J A u L → g u (i::L) ≤ g u L + z)
    (expensive : ∀ L, Local J A v L → g v L + z ≤ g v (i::L)) :
    Pays S (i::J) A g d ↔ ∀ t ∈ A i, t ≠ v → Pays S J A (force g i t) d := by
  rw [branch fresh]
  refine ⟨fun all t ht _ => all t ht,?_⟩
  intro kept t ht
  by_cases e : t = v
  · subst t
    exact prefer nd (own hu) (own ht) cheap expensive (kept u hu ne)
  exact kept t ht e

/-- Prices with a common denominator. Each offset is checked on one
owner at a time, including on the empty assignment. -/
theorem dual {w a : Nat → Nat} {k : Nat}
    (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S)
    (check : ∀ t ∈ S, ∀ L, Local J A t L → sum L w ≤ a t + k * g t L)
    (bound : sum S a + k * (d-1) < sum J w) :
    Pays S J A g d := by
  intro p hp
  have eq : sum S (fun t => sum (assigned J p t) w) = sum J w := by
    simp only [assigned,Half.filter_sum]
    rw [Half.transpose]
    exact Half.congr_sum fun j hj => single nd (own j hj (hp j hj)) (w j)
  have b := Half.mono (L := S) fun t ht => check t ht _ (valid_local hp t)
  rw [eq,Half.add,Half.mul] at b
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans b (Nat.add_le_add_left
    (Nat.mul_le_mul_left k (by omega)) _)) bound

/-- Forcing one additional mark loses either zero or one, even after
any list of previous assignments. The mark need not be new. -/
theorem marginal (N : Nat) (C : Nat → Test) (t i : Nat) (L : List Nat) :
    cost N C t L ≤ cost N C t (i::L) ∧ cost N C t (i::L) ≤ cost N C t L + 1 := by
  let V := remaining N C t L
  let W := remaining N C t (i::L)
  let x := site (C i) t
  have mem (y : Nat) : y ∈ W ↔ y ∈ V ∧ y ≠ x := by
    simp [V,W,x,remaining,LayerCheck.remove,and_assoc,and_comm,and_left_comm]
  have sub : W ⊆ V := fun y hy => ((mem y).mp hy).1
  have u := Classical.choose_spec (cubeSidon_maximum V)
  have w := Classical.choose_spec (cubeSidon_maximum W)
  have down : opt W ≤ opt V := u.2.2.2 _ w.1 (List.Subset.trans w.2.1 sub) w.2.2.1
  let B := Classical.choose (cubeSidon_maximum V)
  let A := B.filter fun y => decide (y ≠ x)
  have a : A ⊆ W := by
    intro y hy
    obtain ⟨m,e⟩ := List.mem_filter.mp hy
    exact (mem y).mpr ⟨u.2.1 m,of_decide_eq_true e⟩
  have lo : A.length ≤ opt W := w.2.2.2 A (u.1.sublist List.filter_sublist)
    a (u.2.2.1.subset List.filter_sublist.subset)
  have cover : B ⊆ x::A := by
    intro y hy
    by_cases h : y = x <;> simp [h,A,hy]
  have hi : opt V ≤ A.length+1 := u.1.length_le_of_subset cover
  change best _ - opt V ≤ best _ - opt W ∧ best _ - opt W ≤ best _ - opt V + 1
  omega

/-! ### Round 130 (Claude). The subset objective `K` as a lower bound for `D`.

`Astra_65_notes` (478) defines, besides the exact assignment price `D`, the
subset objective `K = max_J (|J| - Σ_t h_t(J ∩ I_t))` with `h_t(S) = |S| - g_t(S)`,
and proves `K ≤ D` on paper. The results below put that implication in Lean:
`subset_price` turns one subset `J'` of columns, together with the local
slacks of the incident sets, into a certificate for `Pays`, hence (via `root`)
into a lower bound for the loss. All hypotheses are local statements about one
owner's cost function: a vanishing empty cost and marginals in `{0,1}` for the
insertion of one column anywhere in the list, both verified for `cost` below. -/

/-- The columns of `J` that own a mark at `t`, i.e. `J ∩ I_t`. -/
def incident (J : List Nat) (A : Nat → List Nat) (t : Nat) :=
  J.filter fun j => decide (t ∈ A j)

/-- `h_t(L) = |L| - g_t(L)`, the number of columns assigned to `t` that are
not actually paid for. -/
def slack (g : Nat → List Nat → Nat) (t : Nat) (L : List Nat) := L.length - g t L

/-- The residual list only depends on which sites are removed. -/
theorem remaining_congr {L M : List Nat} (t : Nat)
    (h : ∀ x, x ∈ L.map (fun j => site (C j) t) ↔ x ∈ M.map (fun j => site (C j) t)) :
    remaining N C t L = remaining N C t M := by
  simp only [remaining,LayerCheck.remove]
  exact List.filter_congr fun x _ => by simp [h x]

/-- Inserting a column anywhere is the same cost as inserting it in front. -/
theorem cost_rotate (t i : Nat) (P L : List Nat) :
    cost N C t (P ++ i :: L) = cost N C t (i :: (P ++ L)) := by
  rw [cost,cost,remaining_congr (C := C) t]
  intro x
  simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons]
  grind

/-- The marginal of one column at one owner is `0` or `1`, wherever the column
is inserted into the list of previous obligations. -/
theorem cost_insert (t i : Nat) (P L : List Nat) :
    cost N C t (P ++ L) ≤ cost N C t (P ++ i :: L) ∧
      cost N C t (P ++ i :: L) ≤ cost N C t (P ++ L) + 1 := by
  rw [cost_rotate (C := C)]
  exact marginal N C t i (P ++ L)

/-- No obligations, no cost. -/
theorem cost_empty (t : Nat) : cost N C t [] = 0 := by
  have e : remaining N C t [] = List.range' 1 (N/t) := by
    simp [remaining,LayerCheck.remove]
  rw [cost,e]
  simp [best]

/-- Monotonicity along sublists, from insertion at one position. -/
theorem sublist_mono (up : ∀ t i P L, g t (P ++ L) ≤ g t (P ++ i :: L))
    (t : Nat) {L M : List Nat} (h : L.Sublist M) (P : List Nat) :
    g t (P ++ L) ≤ g t (P ++ M) := by
  induction h generalizing P with
  | slnil => exact Nat.le_refl _
  | cons a h ih => exact Nat.le_trans (ih P) (up t a P _)
  | cons_cons a h ih =>
      have b := ih (P ++ [a])
      simpa using b

/-- The slack `|L| - g(L)` is monotone along sublists, from unit marginals. -/
theorem sublist_slack (down : ∀ t i P L, g t (P ++ i :: L) ≤ g t (P ++ L) + 1)
    (t : Nat) {L M : List Nat} (h : L.Sublist M) (P : List Nat) :
    g t (P ++ M) + L.length ≤ g t (P ++ L) + M.length := by
  induction h generalizing P with
  | slnil => exact Nat.le_refl _
  | cons a h ih =>
      rename_i L' M'
      have b := down t a P M'
      have c := ih P
      simp only [List.length_cons]
      omega
  | cons_cons a h ih =>
      have b := ih (P ++ [a])
      simp only [List.append_assoc,List.singleton_append] at b
      simp only [List.length_cons]
      omega

/-- A cost with unit marginals never exceeds the number of obligations. -/
theorem cost_le_length (zero : ∀ t, g t [] = 0)
    (down : ∀ t i P L, g t (P ++ i :: L) ≤ g t (P ++ L) + 1) (t : Nat) (L : List Nat) :
    g t L ≤ L.length := by
  induction L with
  | nil => simp [zero]
  | cons a L ih =>
      have b := down t a [] L
      simp only [List.nil_append] at b
      simp only [List.length_cons]
      omega

private theorem filter_le {l : List Nat} {p q : Nat → Bool}
    (h : ∀ a ∈ l, p a = true → q a = true) : (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hh : ∀ b ∈ l, p b = true → q b = true :=
        fun b hb => h b (List.mem_cons_of_mem _ hb)
      by_cases hp : p a = true
      · have hq : q a = true := h a (List.mem_cons_self ..) hp
        simp only [List.filter_cons,hp,hq]
        exact (ih hh).cons_cons a
      · simp only [List.filter_cons,hp,Bool.not_eq_true] at *
        by_cases hq : q a = true
        · simp only [hq]
          exact (ih hh).cons a
        · simp only [hq]
          exact ih hh

/-- **(478), `K ≤ D`.** One subset `J'` of the selected columns certifies the
price `|J'| - Σ_t h_t(J' ∩ I_t)` for the whole system, under full
reoptimization and with the columns of `J \ J'` free of charge. Only the local
costs of the incident sets enter; no assignment is chosen. -/
theorem subset_price {J' : List Nat} (nd : S.Nodup) (sub : J'.Sublist J)
    (own : ∀ j ∈ J', A j ⊆ S)
    (zero : ∀ t, g t [] = 0)
    (up : ∀ t i P L, g t (P ++ L) ≤ g t (P ++ i :: L))
    (down : ∀ t i P L, g t (P ++ i :: L) ≤ g t (P ++ L) + 1)
    (bound : d + sum S (fun t => slack g t (incident J' A t)) ≤ J'.length) :
    Pays S J A g d := by
  intro p hp
  have mem : ∀ j ∈ J', p j ∈ A j := fun j hj => hp j (sub.subset hj)
  have key : ∀ t ∈ S, (assigned J' p t).length ≤
      g t (assigned J p t) + slack g t (incident J' A t) := by
    intro t _
    have s1 : (assigned J' p t).Sublist (assigned J p t) := sub.filter _
    have s2 : (assigned J' p t).Sublist (incident J' A t) := by
      refine filter_le ?_
      intro j hj e
      exact decide_eq_true (of_decide_eq_true e ▸ mem j hj)
    have m1 := sublist_mono up t s1 []
    have m2 := sublist_slack down t s2 []
    have m3 := cost_le_length zero down t (incident J' A t)
    simp only [List.nil_append] at m1 m2
    simp only [slack]
    omega
  have tot : sum S (fun t => sum (assigned J' p t) (fun _ => 1)) = J'.length := by
    simp only [assigned,Half.filter_sum]
    rw [Half.transpose]
    rw [Half.congr_sum (g := fun _ => 1) fun j hj => single nd (own j hj (mem j hj)) 1]
    simpa using Half.const J' 1
  have b := Half.mono key
  rw [Half.add] at b
  simp only [Half.const,Nat.mul_one] at tot
  omega

/-- The same certificate written for the actual blocking costs: the
hypotheses of `subset_price` hold for `cost`. -/
theorem cost_subset_price {J' : List Nat} (nd : S.Nodup) (sub : J'.Sublist J)
    (own : ∀ j ∈ J', (C j).line.owners ⊆ S)
    (bound : d + sum S (fun t =>
        slack (cost N C) t (incident J' (fun j => (C j).line.owners) t)) ≤ J'.length) :
    Pays S J (fun j => (C j).line.owners) (cost N C) d :=
  subset_price nd sub own (fun t => cost_empty t)
    (fun t i P L => (cost_insert (C := C) t i P L).1)
    (fun t i P L => (cost_insert (C := C) t i P L).2) bound

/-- Dropping columns can only lower the price, so a certificate for a subsystem
is a certificate for the whole selection. -/
theorem price_mono {J' : List Nat} (sub : J'.Sublist J)
    (up : ∀ t i P L, g t (P ++ L) ≤ g t (P ++ i :: L))
    (pay : Pays S J' A g d) : Pays S J A g d := by
  intro p hp
  refine Nat.le_trans (pay p fun j hj => hp j (sub.subset hj)) (Half.mono ?_)
  intro t _
  simpa [assigned] using sublist_mono up t (sub.filter (fun j => decide (p j = t))) []

/-! ### Residues in the assignment problem

A price linear in the columns cannot distinguish an integral assignment
from a distribution at each owner with the correct column marginals.
A residue test keeps track of which columns were assigned *together*.
The offsets can be different at each owner. -/

theorem assigned_sum {p : Nat → Nat} (nd : S.Nodup) (inS : ∀ j ∈ J, p j ∈ S)
    (w : Nat → Nat) : sum S (fun t => sum (assigned J p t) w) = sum J w := by
  simp only [assigned,Half.filter_sum]
  rw [Half.transpose]
  exact Half.congr_sum fun j hj => single nd (inS j hj) (w j)

/-- The remainder of the total never exceeds the sum of remainders. -/
theorem sum_mod_le (S : List Nat) (f : Nat → Nat) (m : Nat) :
    sum S f % m ≤ sum S (fun t => f t % m) := by
  induction S with
  | nil => simp [sum]
  | cons a S ih =>
    simp only [sum,List.map_cons,List.sum_cons] at *
    rw [Nat.add_mod]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left ih _)

structure Residue where
  modulus : Nat
  rate : Nat
  weight : Nat → Nat
  shift : Nat → Nat

def Residue.demand (c : Residue) (S J : List Nat) :=
  c.rate * ((sum S c.shift + sum J c.weight) % c.modulus)

def Residue.charge (c : Residue) (t : Nat) (L : List Nat) :=
  c.rate * ((c.shift t + sum L c.weight) % c.modulus)

/-- For instance, an odd global parity forces a disagreement at some
owner, even if each owner can attain its preferred parity in isolation. -/
theorem Residue.cover {p : Nat → Nat} (c : Residue)
    (nd : S.Nodup) (inS : ∀ j ∈ J, p j ∈ S) :
    c.demand S J ≤ sum S (fun t => c.charge t (assigned J p t)) := by
  unfold demand charge
  rw [Half.mul,← assigned_sum nd inS c.weight,← Half.add]
  exact Nat.mul_le_mul_left _ (sum_mod_le _ _ _)

/-- The column price is the difference of two natural numbers. Check
all the overlapping tests jointly, one owner at a time. -/
def Bill (w : Nat → Nat) (R : List Residue) (t : Nat) (L : List Nat) :=
  sum L w + sum R (fun c => c.charge t L)

theorem bill_cover {p : Nat → Nat} (nd : S.Nodup) (inS : ∀ j ∈ J, p j ∈ S)
    (w : Nat → Nat) (R : List Residue) :
    sum J w + sum R (fun c => c.demand S J) ≤
      sum S (fun t => Bill w R t (assigned J p t)) := by
  unfold Bill
  rw [Half.add,assigned_sum nd inS,Half.transpose]
  exact Nat.add_le_add_left (Half.mono fun c _ => c.cover nd inS) _

/-- An integral lower certificate for the exact price. No bound on
the number of tests meeting an owner, or on its load, is needed. -/
theorem residue_price {k : Nat} {w v a : Nat → Nat} {R : List Residue}
    (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S)
    (check : ∀ t ∈ S, ∀ L, Local J A t L →
      Bill w R t L ≤ a t + sum L v + k * g t L)
    (bound : sum S a + sum J v + k * (d-1) < sum J w + sum R (fun c => c.demand S J)) :
    Pays S J A g d := by
  intro p hp
  have inside : ∀ j ∈ J, p j ∈ S := fun j hj => own j hj (hp j hj)
  have pay := Nat.le_trans (bill_cover nd inside w R)
    (Half.mono (fun t ht => check t ht _ (valid_local hp t)))
  rw [Half.add,Half.add,assigned_sum nd inside,Half.mul] at pay
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans pay (Nat.add_le_add_left
    (Nat.mul_le_mul_left k (by omega)) _)) bound

/-- Specialize to the actual Sidon loss on the closed tree. -/
theorem residue_root {k : Nat} {w v a : Nat → Nat} {R : List Residue}
    (valid : ∀ j ∈ J, (C j).line.realized (children N) ∧ 0 < (C j).col ∧
      ∀ t ∈ (C j).line.owners, (C j).col ≤ (N/t)/(C j).line.step t)
    (check : ∀ t ∈ children N, ∀ L, Local J (fun j => (C j).line.owners) t L →
      Bill w R t L ≤ a t + sum L v + k * cost N C t L)
    (bound : sum (children N) a + sum J v + k * (d-1) <
      sum J w + sum R (fun c => c.demand (children N) J)) :
    d ≤ loss best N :=
  root valid (residue_price (Density.nodup (Child N) N)
    (fun j hj => (valid j hj).1.1) check bound)

/-- Count a group of column obligations in whole units, after a free
allowance at each owner. Groups can intersect and use different units. -/
structure QuotaGroup where
  weight : Nat → Nat
  free : Nat → Nat
  unit : Nat
  pos : 0 < unit

def QuotaGroup.units (q : QuotaGroup) (s b : Nat) :=
  (s - b + (q.unit - 1)) / q.unit

theorem QuotaGroup.units_le (q : QuotaGroup) {s b z : Nat} :
    q.units s b ≤ z ↔ s ≤ b + q.unit * z := by
  rw [units,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul q.pos,Nat.succ_mul,Nat.mul_comm z]
  have := q.pos
  omega

def QuotaGroup.due (q : QuotaGroup) (S J : List Nat) :=
  q.units (sum J q.weight) (sum S q.free)

def QuotaGroup.localDue (q : QuotaGroup) (t : Nat) (L : List Nat) :=
  q.units (sum L q.weight) (q.free t)

theorem QuotaGroup.cover {p : Nat → Nat} (q : QuotaGroup)
    (nd : S.Nodup) (inS : ∀ j ∈ J, p j ∈ S) :
    q.due S J ≤ sum S (fun t => q.localDue t (assigned J p t)) := by
  apply q.units_le.mpr
  rw [← assigned_sum nd inS q.weight,← Half.mul,← Half.add]
  exact Half.mono fun t _ => q.units_le.mp (Nat.le_refl _)

/-- Rounding independently per group remains sound with shared
owners when the sum of the local charges is checked on each mask. -/
theorem quota_price {k : Nat} {a : Nat → Nat} {G : List QuotaGroup}
    (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S)
    (check : ∀ t ∈ S, ∀ L, Local J A t L →
      sum G (fun q => q.localDue t L) ≤ a t + k * g t L)
    (bound : sum S a + k * (d-1) < sum G (fun q => q.due S J)) :
    Pays S J A g d := by
  intro p hp
  have inside : ∀ j ∈ J, p j ∈ S := fun j hj => own j hj (hp j hj)
  have pay := Half.mono (L := G) (fun q _ => q.cover nd inside)
  rw [Half.transpose] at pay
  have b := Nat.le_trans pay (Half.mono (fun t ht => check t ht _ (valid_local hp t)))
  rw [Half.add,Half.mul] at b
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans b (Nat.add_le_add_left
    (Nat.mul_le_mul_left k (by omega)) _)) bound

/-! ### Round 132 (Claude). A single ledger for all three families. -/

structure Ledger where
  weight : Nat → Nat
  allow : Nat → Nat
  tests : List Residue
  groups : List QuotaGroup

def Ledger.demand (l : Ledger) (S J : List Nat) :=
  sum J l.weight + sum l.tests (fun c => c.demand S J)
    + sum l.groups (fun q => q.due S J)

def Ledger.charge (l : Ledger) (t : Nat) (L : List Nat) :=
  sum L l.weight + sum l.tests (fun c => c.charge t L)
    + sum l.groups (fun q => q.localDue t L)

theorem Ledger.cover {p : Nat → Nat} (l : Ledger) (nd : S.Nodup)
    (inS : ∀ j ∈ J, p j ∈ S) :
    l.demand S J ≤ sum S (fun t => l.charge t (assigned J p t)) := by
  have e : sum S (fun t => l.charge t (assigned J p t))
      = sum S (fun t => sum (assigned J p t) l.weight)
        + sum S (fun t => sum l.tests (fun c => c.charge t (assigned J p t)))
        + sum S (fun t => sum l.groups (fun q => q.localDue t (assigned J p t))) := by
    simp only [Ledger.charge, ← Half.add]
  rw [e, assigned_sum nd inS, Half.transpose S l.tests, Half.transpose S l.groups]
  exact Nat.add_le_add (Nat.add_le_add_left (Half.mono fun c _ => c.cover nd inS) _)
    (Half.mono fun q _ => q.cover nd inS)

/-- **One integral certificate for (485) and (486) together.** Column prices,
weighted residue tests and independently rounded quota groups are all checked
on the same local masks, so overlapping columns, owners and tests are allowed.
`k` scales the local costs, `allow` is a per-column rebate and `a` a per-owner
allowance. -/
theorem ledger_price {k : Nat} {a : Nat → Nat} (l : Ledger)
    (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S)
    (check : ∀ t ∈ S, ∀ L, Local J A t L →
      l.charge t L ≤ a t + sum L l.allow + k * g t L)
    (bound : sum S a + sum J l.allow + k * (d-1) < l.demand S J) :
    Pays S J A g d := by
  intro p hp
  have inside : ∀ j ∈ J, p j ∈ S := fun j hj => own j hj (hp j hj)
  have pay := Nat.le_trans (l.cover nd inside)
    (Half.mono (fun t ht => check t ht _ (valid_local hp t)))
  rw [Half.add, Half.add, assigned_sum nd inside, Half.mul] at pay
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans pay (Nat.add_le_add_left
    (Nat.mul_le_mul_left k (by omega)) _)) bound

/-- The same certificate against the actual Sidon loss on the closed tree. -/
theorem ledger_root {k : Nat} {a : Nat → Nat} (l : Ledger)
    (valid : ∀ j ∈ J, (C j).line.realized (children N) ∧ 0 < (C j).col ∧
      ∀ t ∈ (C j).line.owners, (C j).col ≤ (N/t)/(C j).line.step t)
    (check : ∀ t ∈ children N, ∀ L, Local J (fun j => (C j).line.owners) t L →
      l.charge t L ≤ a t + sum L l.allow + k * cost N C t L)
    (bound : sum (children N) a + sum J l.allow + k * (d-1) < l.demand (children N) J) :
    d ≤ loss best N :=
  root valid (ledger_price l (Density.nodup (Child N) N)
    (fun j hj => (valid j hj).1.1) check bound)

/-- No loss of generality: (485) is the ledger with no quota groups. -/
theorem residue_price' {k : Nat} {w v a : Nat → Nat} {R : List Residue}
    (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S)
    (check : ∀ t ∈ S, ∀ L, Local J A t L →
      Bill w R t L ≤ a t + sum L v + k * g t L)
    (bound : sum S a + sum J v + k * (d-1) < sum J w + sum R (fun c => c.demand S J)) :
    Pays S J A g d := by
  refine ledger_price (k := k) (a := a) ⟨w, v, R, []⟩ nd own (fun t ht L hL => ?_) ?_
  · simpa [Ledger.charge, Bill, sum] using check t ht L hL
  · simpa [Ledger.demand, sum] using bound

private theorem sum_zero' (L : List Nat) : sum L (fun _ => 0) = 0 := by
  induction L <;> simp_all [sum]

/-- And (486) is the ledger with no prices and no residue tests. -/
theorem quota_price' {k : Nat} {a : Nat → Nat} {G : List QuotaGroup}
    (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S)
    (check : ∀ t ∈ S, ∀ L, Local J A t L →
      sum G (fun q => q.localDue t L) ≤ a t + k * g t L)
    (bound : sum S a + k * (d-1) < sum G (fun q => q.due S J)) :
    Pays S J A g d := by
  refine ledger_price (k := k) (a := a) ⟨fun _ => 0, fun _ => 0, [], G⟩ nd own (fun t ht L hL => ?_) ?_
  · have e : Ledger.charge ⟨fun _ => 0, fun _ => 0, [], G⟩ t L
        = sum G (fun q => q.localDue t L) := by
      simp only [Ledger.charge, sum_zero' L]
      simp [sum]
    rw [e, sum_zero' L, Nat.add_zero]
    exact check t ht L hL
  · have e : Ledger.demand ⟨fun _ => 0, fun _ => 0, [], G⟩ S J
        = sum G (fun q => q.due S J) := by
      simp only [Ledger.demand, sum_zero' J]
      simp [sum]
    rw [e, sum_zero' J, Nat.add_zero]
    exact bound

/-! ### The prime line of §4 as a Lean statement

The four cost tables of `Astra_66_notes` §4 (verified numerically by
`r131_line.py` and re-derived by `r132_line_check.py`) force price two on the
four columns, although every column is individually free, `K = 0` and the
fractional optimum is one. The tables enter as a hypothesis, so this is a
machine-checked version of the combinatorial half of (490). -/

def lineTab : List (List Nat) :=
  [[0,0,0,1,1,1,1,2,1,1,1,2,1,2,2,2],
   [0,1,1,1,1,2,2,2,1,2,2,2,2,3,2,3],
   [0,1,1,2,0,1,1,2,0,1,1,2,1,2,2,3],
   [0,1,1,2,1,2,2,3,1,2,2,3,1,2,2,3]]

def colMask (L : List Nat) : Nat := L.foldr (fun j m => m ||| 1 <<< j) 0

/-- The price of one owner at one assigned set, read off the published table. -/
def lineCost (t : Nat) (L : List Nat) : Nat :=
  ((lineTab.getD t []).getD (colMask L) 0)

theorem line_price : Pays [0,1,2,3] [0,1,2,3] (fun _ => [0,1,2,3]) lineCost 2 := by
  intro p hp
  have g : ∀ j, j ∈ [0,1,2,3] → p j = 0 ∨ p j = 1 ∨ p j = 2 ∨ p j = 3 := by
    intro j hj
    have := hp j hj
    simpa using this
  have h0 := g 0 (by simp)
  have h1 := g 1 (by simp)
  have h2 := g 2 (by simp)
  have h3 := g 3 (by simp)
  rcases h0 with e0|e0|e0|e0 <;> rcases h1 with e1|e1|e1|e1 <;>
    rcases h2 with e2|e2|e2|e2 <;> rcases h3 with e3|e3|e3|e3 <;>
      simp only [sum, assigned, List.filter, e0, e1, e2, e3, lineCost, colMask,
        lineTab, List.map, List.sum] <;> decide

/-- The bound of `line_price` is attained: send every column to owner `0`.
So the exact price of the published tables is `2`, while each column alone is
free and the fractional optimum is `1`. -/
theorem line_exact :
    sum [0,1,2,3] (fun t => lineCost t (assigned [0,1,2,3] (fun _ => 0) t)) = 2 := by
  decide

/-- Every column is free somewhere. -/
theorem line_free : ∀ j ∈ [0,1,2,3], ∃ t ∈ [0,1,2,3], lineCost t [j] = 0 := by
  decide

/-- Every sublist is enumerated by `Partition.sets`, so a universally
quantified local check over `Local J A t` is a decidable finite check. -/
theorem mem_sets_of_sublist {α : Type} {V L : List α} (h : L.Sublist V) :
    L ∈ Partition.sets V := by
  induction h with
  | slnil => simp [Partition.sets]
  | cons a _ ih => exact List.mem_append_left _ ih
  | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

/-- The two pair quotas of (486) on the prime line: unit two on `{0,1}` with a
free count at owner `0`, unit two on `{2,3}` with a free count at owner `2`. -/
def linePairs : List QuotaGroup :=
  [{ weight := fun j => if j = 0 ∨ j = 1 then 1 else 0,
     free := fun t => if t = 0 then 1 else 0, unit := 2, pos := by decide },
   { weight := fun j => if j = 2 ∨ j = 3 then 1 else 0,
     free := fun t => if t = 2 then 1 else 0, unit := 2, pos := by decide }]

/-- **(490) through the general machinery.** `quota_price` applied to
`linePairs` reproves `line_price`: all local checks are decided on the sixteen
masks and the two rounded demands add up to two. -/
theorem line_price_quota :
    Pays [0,1,2,3] [0,1,2,3] (fun _ => [0,1,2,3]) lineCost 2 := by
  refine quota_price (k := 1) (a := fun _ => 0) (G := linePairs) (by decide) (by simp) ?_ (by decide)
  intro t ht
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
  have key : ∀ L ∈ Partition.sets [0,1,2,3],
      sum linePairs (fun q => q.localDue t L) ≤ (fun _ : Nat => 0) t + 1 * lineCost t L := by
    rcases ht' with rfl|rfl|rfl|rfl <;> decide
  exact fun L hL => key L (mem_sets_of_sublist hL.1)

/-! ### R133. Seat matchings and repeated rounding of local charges -/

namespace Seats

abbrev Pairs := List (Nat × Nat)

/-- Column, seat. Seats may have different neighborhoods, including
different neighborhoods for seats at the same owner. -/
structure Fits (J : List Nat) (adj : Nat → Nat → Prop) (M : Pairs) : Prop where
  cols : (M.map Prod.fst).Nodup
  seats : (M.map Prod.snd).Nodup
  ok : ∀ e ∈ M, e.1 ∈ J ∧ adj e.1 e.2

structure Largest (J : List Nat) (adj : Nat → Nat → Prop) (M : Pairs)
    : Prop extends Fits J adj M where
  bound : ∀ L, Fits J adj L → L.length ≤ M.length

variable {adj : Nat → Nat → Prop} {M L : Pairs}

private theorem attain {α : Type} (P : α → Prop) (f : α → Nat)
    (someP : ∃ a, P a) {b : Nat} (cap : ∀ a, P a → f a ≤ b) :
    ∃ a, P a ∧ ∀ z, P z → f z ≤ f a := by
  induction b with
  | zero =>
    obtain ⟨a,h⟩ := someP
    exact ⟨a,h,fun z hz => Nat.le_trans (cap z hz) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases h : ∃ a, P a ∧ f a = b+1
    · obtain ⟨a,ha,e⟩ := h
      exact ⟨a,ha,fun z hz => e.symm ▸ cap z hz⟩
    exact ih fun a ha => by
      have := cap a ha
      have : f a ≠ b+1 := fun e => h ⟨a,ha,e⟩
      omega

theorem largest_exists (J : List Nat) (adj : Nat → Nat → Prop) :
    ∃ M, Largest J adj M := by
  have cap (M : Pairs) (fit : Fits J adj M) : M.length ≤ J.length := by
    rw [← List.length_map (f := Prod.fst)]
    apply fit.cols.length_le_of_subset
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact (fit.ok e he).1
  obtain ⟨M,h,b⟩ := attain _ List.length ⟨[],by constructor <;> simp⟩ cap
  exact ⟨M,h,b⟩

private def overlap (M L : Pairs) := (L.filter fun e => decide (e ∈ M)).length

private theorem overlap_perm (M : Pairs) (p : L.Perm L') :
    overlap M L = overlap M L' := (p.filter _).length_eq

/-- Among maximum matchings maximize the number of edges in common
with M. If an M-column is uncovered, its seat must be occupied, and
swapping the occupant increases this tie breaker. -/
theorem extend (h : Fits J adj M) :
    ∃ L, Largest J adj L ∧ M.map Prod.fst ⊆ L.map Prod.fst := by
  have cap (L : Pairs) (l : Largest J adj L) : overlap M L ≤ J.length := by
    have le : L.map Prod.fst ⊆ J := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact (l.ok e he).1
    exact Nat.le_trans (List.length_filter_le _ L) (by simpa using l.cols.length_le_of_subset le)
  obtain ⟨L,l,opt⟩ := attain _ _ (largest_exists J adj) cap
  refine ⟨L,l,?_⟩
  intro j hj
  obtain ⟨⟨x,s⟩,hm,rfl⟩ := List.mem_map.mp hj
  change x ∈ L.map Prod.fst
  apply Classical.byContradiction
  intro out
  have used : s ∈ L.map Prod.snd := by
    apply Classical.byContradiction
    intro free
    have f : Fits J adj ((x,s)::L) := by
      refine ⟨List.nodup_cons.mpr ⟨out,l.cols⟩,List.nodup_cons.mpr ⟨free,l.seats⟩,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact h.ok _ hm
      exact l.ok e he
    exact Nat.not_succ_le_self _ (l.bound _ f)
  obtain ⟨⟨y,z⟩,hy,e⟩ := List.mem_map.mp used
  change z = s at e
  subst z
  obtain ⟨U,V,eq⟩ := List.append_of_mem hy
  let R := U ++ V
  have perm : L.Perm ((y,s)::R) := eq ▸ List.perm_middle
  have ss := List.nodup_cons.mp ((perm.map Prod.snd).nodup l.seats)
  have cc := List.nodup_cons.mp ((perm.map Prod.fst).nodup l.cols)
  have sub : R ⊆ L := List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _))
    perm.symm.subset
  have diff : (y,s) ∉ M := by
    intro bad
    obtain ⟨A,B,e⟩ := List.append_of_mem hm
    have q : M.Perm ((x,s)::(A ++ B)) := e ▸ List.perm_middle
    rcases List.mem_cons.mp (q.subset bad) with z|z
    · exact out (List.mem_map.mpr ⟨_,hy,congrArg Prod.fst z⟩)
    exact (List.nodup_cons.mp ((q.map Prod.snd).nodup h.seats)).1
      (List.mem_map.mpr ⟨_,z,rfl⟩)
  have fresh : x ∉ R.map Prod.fst := fun hx => out (List.map_subset _ sub hx)
  have good : Largest J adj ((x,s)::R) := by
    refine ⟨⟨List.nodup_cons.mpr ⟨fresh,cc.2⟩,List.nodup_cons.mpr ss,?_⟩,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h.ok _ hm
      exact l.ok a (sub ha)
    · intro D hd
      exact Nat.le_trans (l.bound D hd) (Nat.le_of_eq perm.length_eq)
  have b := opt _ good
  rw [overlap_perm M perm] at b
  simp [overlap,diff,hm] at b
  omega

/-- The assigned columns are disjoint, and seats of different owners
are disjoint even if their neighborhoods intersect. -/
theorem combine {p owner : Nat → Nat} {B : Nat → Pairs} (nd : S.Nodup)
    (loc : ∀ t ∈ S, Fits (assigned J p t) adj (B t))
    (seat : ∀ t ∈ S, ∀ e ∈ B t, owner e.2 = t) :
    Fits J adj (S.flatMap B) := by
  have col (t) (ht : t ∈ S) (e) (he : e ∈ B t) : e.1 ∈ J ∧ p e.1 = t :=
    let z := List.mem_filter.mp ((loc t ht).ok e he).1
    ⟨z.1,of_decide_eq_true z.2⟩
  have unique (f : Nat × Nat → Nat) (k : Nat → Nat)
      (each : ∀ t ∈ S, ((B t).map f).Nodup)
      (eq : ∀ t ∈ S, ∀ e ∈ B t, k (f e) = t) :
      ((S.flatMap B).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map,List.pairwise_flatMap]
    refine ⟨fun t ht => List.pairwise_map.mp (each t ht),?_⟩
    refine List.Pairwise.imp_of_mem ?_ nd
    intro t u ht hu ne e he e' he' same
    exact ne ((eq t ht e he).symm.trans ((congrArg k same).trans (eq u hu e' he')))
  refine ⟨unique Prod.fst p (fun t ht => (loc t ht).cols)
    (fun t ht e he => (col t ht e he).2),
    unique Prod.snd owner (fun t ht => (loc t ht).seats) seat,?_⟩
  intro e he
  obtain ⟨t,ht,m⟩ := List.mem_flatMap.mp he
  exact ⟨(col t ht e m).1,((loc t ht).ok e m).2⟩

def missed (F : List Nat) (M : Pairs) :=
  F.filter fun j => decide (j ∉ M.map Prod.fst)

def Avoids (J : List Nat) (adj : Nat → Nat → Prop) (F : List Nat) :=
  ∃ L, Largest J adj L ∧ ∀ j ∈ F, j ∉ L.map Prod.fst

/-- Only subsets simultaneously avoidable by a maximum matching need
to be priced. The local witness can be any matching at this owner. -/
def LocalCap (J : List Nat) (adj : Nat → Nat → Prop) (owner : Nat → Nat)
    (w : List Nat → Nat) (u : Nat → List Nat → Nat) (t : Nat) (F : List Nat) :=
  ∃ M, Fits F adj M ∧ (∀ e ∈ M, owner e.2 = t) ∧
    ∀ X, X.Sublist (missed F M) → Avoids J adj X → w X ≤ u t F

private theorem union_le {w : List Nat → Nat} (zero : w [] = 0)
    (join : ∀ X Y Z : List Nat, X ⊆ Y ++ Z → w X ≤ w Y + w Z)
    {F : Nat → List Nat} (T X : List Nat) (h : X ⊆ T.flatMap F) :
    w X ≤ sum T (fun t => w (F t)) := by
  induction T generalizing X with
  | nil =>
    have l := join X [] [] h
    simpa [sum,zero] using l
  | cons a T ih =>
    rw [List.flatMap_cons] at h
    simpa only [sum,List.map_cons,List.sum_cons] using
      Nat.le_trans (join X _ _ h) (Nat.add_le_add_left (ih _ (List.Subset.refl _)) _)

theorem cover {p owner : Nat → Nat} {w : List Nat → Nat} {u : Nat → List Nat → Nat}
    (nd : S.Nodup) (inS : ∀ j ∈ J, p j ∈ S)
    (zero : w [] = 0)
    (join : ∀ X Y Z : List Nat, X ⊆ Y ++ Z → w X ≤ w Y + w Z)
    (floor : ∀ L, Largest J adj L → d ≤ w (missed J L))
    (localBound : ∀ t ∈ S, LocalCap J adj owner w u t (assigned J p t)) :
    d ≤ sum S (fun t => u t (assigned J p t)) := by
  have someB (t : Nat) : ∃ M, t ∈ S →
      Fits (assigned J p t) adj M ∧ (∀ e ∈ M, owner e.2 = t) ∧
      ∀ X, X.Sublist (missed (assigned J p t) M) → Avoids J adj X →
        w X ≤ u t (assigned J p t) := by
    by_cases h : t ∈ S
    · obtain ⟨M,ok⟩ := localBound t h
      exact ⟨M,fun _ => ok⟩
    exact ⟨[],fun ht => (h ht).elim⟩
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice someB
  have fits := combine (B := B) (owner := owner) nd (fun t ht => (hB t ht).1)
    (fun t ht => (hB t ht).2.1)
  obtain ⟨L,hL,keep⟩ := extend fits
  let F := fun t => missed (assigned J p t) L
  have sub : missed J L ⊆ S.flatMap F := by
    intro j hj
    obtain ⟨m,e⟩ := List.mem_filter.mp hj
    exact List.mem_flatMap.mpr ⟨p j,inS j m,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨m,by simp⟩,e⟩⟩
  refine Nat.le_trans (floor _ hL) (Nat.le_trans (union_le zero join S _ sub) (Half.mono ?_))
  intro t ht
  apply (hB t ht).2.2 (F t)
  · apply filter_le
    intro j _ hj
    apply decide_eq_true
    intro covered
    exact (of_decide_eq_true hj) (keep (List.map_subset _
      (show B t ⊆ S.flatMap B from fun _ he => List.mem_flatMap.mpr ⟨t,ht,he⟩) covered))
  exact ⟨L,hL,fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2⟩

end Seats

/-- A local charge with its global guarantee. Different rounds can use
the same columns and owners. -/
structure Charge (S J : List Nat) (A : Nat → List Nat) where
  due : Nat
  fee : Nat → List Nat → Nat
  covers : ∀ p : Nat → Nat, (∀ j ∈ J, p j ∈ A j) →
    due ≤ sum S (fun t => fee t (assigned J p t))

namespace Charge

def ledger (l : Ledger) (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S) : Charge S J A :=
  ⟨l.demand S J,l.charge,fun _ hp => l.cover nd (fun j hj => own j hj (hp j hj))⟩

/-- Subadditive weighted version of the seat bound (488). -/
def seats {adj : Nat → Nat → Prop} {owner : Nat → Nat}
    {w : List Nat → Nat} {u : Nat → List Nat → Nat}
    (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S) (zero : w [] = 0)
    (join : ∀ X Y Z : List Nat, X ⊆ Y ++ Z → w X ≤ w Y + w Z)
    (floor : ∀ L, Seats.Largest J adj L → d ≤ w (Seats.missed J L))
    (caps : ∀ t ∈ S, ∀ F, Local J A t F → Seats.LocalCap J adj owner w u t F) :
    Charge S J A :=
  ⟨d,u,fun p hp => Seats.cover (p := p) nd (fun j hj => own j hj (hp j hj))
    zero join floor (fun t ht => caps t ht _ (valid_local hp t))⟩

def combine (T : List (Charge S J A)) : Charge S J A where
  due := sum T Charge.due
  fee t F := sum T (fun c => c.fee t F)
  covers p hp := by
    rw [Half.transpose S T]
    exact Half.mono fun c _ => c.covers p hp

/-- Further rounding, including group-specific offsets, on arbitrary
previous charges. In particular one may sum triangle quotas, divide by
three, round up, then sum across overlapping systems. -/
def rounded (c : Charge S J A) (q : QuotaGroup) : Charge S J A where
  due := q.units c.due (sum S q.free)
  fee t F := q.units (c.fee t F) (q.free t)
  covers p hp := by
    apply q.units_le.mpr
    rw [← Half.mul,← Half.add]
    exact Nat.le_trans (c.covers p hp)
      (Half.mono fun _ _ => q.units_le.mp (Nat.le_refl _))

/-- Check only the final charges against the actual omission costs.
The same owner may be used in several matchings or rounding groups. -/
theorem price {k : Nat} {a v : Nat → Nat} (c : Charge S J A)
    (nd : S.Nodup) (own : ∀ j ∈ J, A j ⊆ S)
    (check : ∀ t ∈ S, ∀ L, Local J A t L →
      c.fee t L ≤ a t + sum L v + k * g t L)
    (bound : sum S a + sum J v + k * (d-1) < c.due) : Pays S J A g d := by
  intro p hp
  have inside : ∀ j ∈ J, p j ∈ S := fun j hj => own j hj (hp j hj)
  have pay := Nat.le_trans (c.covers p hp)
    (Half.mono (fun t ht => check t ht _ (valid_local hp t)))
  rw [Half.add,Half.add,assigned_sum nd inside,Half.mul] at pay
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge (Nat.le_trans pay (Nat.add_le_add_left
    (Nat.mul_le_mul_left k (by omega)) _)) bound

theorem loss_bound {k : Nat} {a v : Nat → Nat}
    (c : Charge (children N) J (fun j => (C j).line.owners))
    (valid : ∀ j ∈ J, (C j).line.realized (children N) ∧ 0 < (C j).col ∧
      ∀ t ∈ (C j).line.owners, (C j).col ≤ (N/t)/(C j).line.step t)
    (check : ∀ t ∈ children N, ∀ L, Local J (fun j => (C j).line.owners) t L →
      c.fee t L ≤ a t + sum L v + k * cost N C t L)
    (bound : sum (children N) a + sum J v + k * (d-1) < c.due) :
    d ≤ loss best N :=
  root valid (c.price (Density.nodup (Child N) N) (fun j hj => (valid j hj).1.1) check bound)

end Charge

/-! ### Round 134 (Claude). How much one ledger can possibly certify

`ledger_price` turns local checks into a lower bound `d` for the assignment
problem; nothing so far bounds `d` from above, i.e. states that a given system
is out of reach of the whole family. A **witness family** is a list `H` of
local masks in which every owner of `S` and every column of `J` occurs exactly
`c` times. Masks may repeat and need not come from assignments, so `H` is not
covered by `Ledger.cover`. Summing the local checks along `H` caps the demand,
hence the certified price, by the average cost along `H`.

This is the abstract form of the R133 §2 obstruction: there `c = 5`, the total
cost along `H` is `70`, so no single ledger certifies more than `14`, while the
exact optimum of the system is `15`. -/

namespace Cap

variable {S J : List Nat} {A : Nat → List Nat} {g : Nat → List Nat → Nat}
variable {a : Nat → Nat} {k c d : Nat} {H : List (Nat × List Nat)}

/-- The counting data of a witness family, stated against an arbitrary weight
so that no multiset bookkeeping is needed: both equalities are finite checks
on any concrete family. -/
structure Witness (S J : List Nat) (H : List (Nat × List Nat)) (c : Nat) : Prop where
  owners : ∀ f : Nat → Nat, sum H (fun z => f z.1) = c * sum S f
  cols : ∀ f : Nat → Nat, sum H (fun z => sum z.2 f) = c * sum J f

/-- `H` is one half of `rows`: every owner-mask multiplicity of `rows` is even
and `H` halves it. -/
structure Double (H rows : List (Nat × List Nat)) : Prop where
  half : ∀ f : Nat → List Nat → Nat,
    2 * sum H (fun z => f z.1 z.2) = sum rows (fun z => f z.1 z.2)

private theorem sum_append (B C : List (Nat × List Nat)) (f : Nat × List Nat → Nat) :
    sum (B ++ C) f = sum B f + sum C f := by
  simp [sum]

private theorem sum_map_pairs (L : List Nat) (h : Nat → Nat × List Nat)
    (f : Nat × List Nat → Nat) : sum (L.map h) f = sum L (fun t => f (h t)) := by
  simp [sum,List.map_map,Function.comp_def]

private theorem sum_flatMap (L : List (Nat → Nat)) (h : (Nat → Nat) → List (Nat × List Nat))
    (f : Nat × List Nat → Nat) :
    sum (L.flatMap h) f = sum L (fun p => sum (h p) f) := by
  induction L with
  | nil => simp [sum]
  | cons p L ih => rw [List.flatMap_cons,sum_append,ih]; simp [sum]

/-- Any quantity with the `cover` property of a residue test or a quota group
is charged at least once per assignment along `rows`, hence at least
`ps.length / 2` times along its half. -/
theorem split_low {F : Nat → List Nat → Nat} {D : Nat} {ps : List (Nat → Nat)}
    {extra rows : List (Nat × List Nat)}
    (cover : ∀ p : Nat → Nat, (∀ j ∈ J, p j ∈ S) → D ≤ sum S (fun t => F t (assigned J p t)))
    (valid : ∀ p ∈ ps, ∀ j ∈ J, p j ∈ S)
    (rows_eq : rows = (ps.flatMap fun p => S.map (fun t => (t, assigned J p t))) ++ extra)
    (dbl : Double H rows) :
    ps.length * D ≤ 2 * sum H (fun z => F z.1 z.2) := by
  rw [dbl.half F, rows_eq, sum_append, sum_flatMap]
  have e : ps.length * D = sum ps (fun _ => D) := (Half.const ps D).symm
  have m : sum ps (fun _ => D) ≤
      sum ps (fun p => sum (S.map (fun t => (t, assigned J p t))) (fun z => F z.1 z.2)) := by
    refine Half.mono (fun p hp => ?_)
    rw [sum_map_pairs]
    exact cover p (valid p hp)
  rw [e]
  exact Nat.le_trans m (Nat.le_add_right _ _)

/-- Modular rounding cannot be beaten inside its own congruence class: a value
in the class of `c*x` which is at least `c*x - x` is at least `c*x`, provided
`x` is a genuine remainder. This upgrades the `(c-1)`-fold bound that the
assignments give to the full `c`-fold bound. -/
theorem mod_cap {m x R : Nat} (hx : x < m) (cong : R % m = (c * x) % m)
    (low : c * x - x ≤ R) : c * x ≤ R := by
  apply Nat.le_of_not_gt
  intro h
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
  have d1 : m * (R / m) + R % m = R := Nat.div_add_mod R m
  have d2 : m * (c * x / m) + c * x % m = c * x := Nat.div_add_mod (c*x) m
  have lt : m * (R / m) < m * (c * x / m) := by omega
  have q : R / m + 1 ≤ c * x / m := Nat.lt_of_mul_lt_mul_left lt
  have step : m * (R / m) + m ≤ m * (c * x / m) := by
    have := Nat.mul_le_mul_left m q
    omega
  omega

/-- Summing residues of a list commutes with the ambient residue. -/
theorem sum_mod (L : List (Nat × List Nat)) (f : Nat × List Nat → Nat) (m : Nat) :
    sum L (fun z => f z % m) % m = sum L f % m := by
  induction L with
  | nil => simp [sum]
  | cons z L ih =>
    simp only [sum,List.map_cons,List.sum_cons] at *
    rw [Nat.add_mod (f z % m) _ m,Nat.mod_mod_of_dvd _ (Nat.dvd_refl m),ih,← Nat.add_mod]

/-- A residue test is charged at least `c` times its demand along a witness
family as soon as it is charged `c-1` times, which `split_low` provides. -/
theorem residue_cap (r : Residue) (hm : 0 < r.modulus) (w : Witness S J H c)
    (low : (c-1) * r.demand S J ≤ sum H (fun z => r.charge z.1 z.2)) :
    c * r.demand S J ≤ sum H (fun z => r.charge z.1 z.2) := by
  have hx : (sum S r.shift + sum J r.weight) % r.modulus < r.modulus := Nat.mod_lt _ hm
  have split : sum H (fun z => r.charge z.1 z.2)
      = r.rate * sum H (fun z => (r.shift z.1 + sum z.2 r.weight) % r.modulus) := by
    rw [← Half.mul]; rfl
  have total : sum H (fun z => r.shift z.1 + sum z.2 r.weight)
      = c * (sum S r.shift + sum J r.weight) := by
    rw [Half.add,w.owners r.shift,w.cols r.weight,Nat.mul_add]
  have cong : sum H (fun z => (r.shift z.1 + sum z.2 r.weight) % r.modulus) % r.modulus
      = (c * ((sum S r.shift + sum J r.weight) % r.modulus)) % r.modulus := by
    rw [sum_mod,total,Nat.mul_mod c ((sum S r.shift + sum J r.weight) % r.modulus),
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl r.modulus),← Nat.mul_mod]
  rcases Nat.eq_zero_or_pos r.rate with hz|hz
  · simp [Residue.demand,hz]
  have dem : r.demand S J = r.rate * ((sum S r.shift + sum J r.weight) % r.modulus) := rfl
  have lowR : c * ((sum S r.shift + sum J r.weight) % r.modulus)
      - ((sum S r.shift + sum J r.weight) % r.modulus)
      ≤ sum H (fun z => (r.shift z.1 + sum z.2 r.weight) % r.modulus) := by
    rw [dem,split] at low
    have e : (c-1) * (r.rate * ((sum S r.shift + sum J r.weight) % r.modulus))
        = r.rate * ((c-1) * ((sum S r.shift + sum J r.weight) % r.modulus)) := by
      rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm (c-1) r.rate]
    rw [e] at low
    have h2 := Nat.le_of_mul_le_mul_left low hz
    have e2 : (c-1) * ((sum S r.shift + sum J r.weight) % r.modulus)
        = c * ((sum S r.shift + sum J r.weight) % r.modulus)
          - ((sum S r.shift + sum J r.weight) % r.modulus) := by
      cases c with
      | zero => simp
      | succ n => simp [Nat.succ_mul]
    omega
  have key := mod_cap (c := c) hx cong lowR
  rw [dem,split,← Nat.mul_assoc,Nat.mul_comm c r.rate,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ key

/-- Halving an even total: a group charged at least `2z - 1` over a doubled
family is charged at least `z` over its half. -/
theorem half_cap {X Y z : Nat} (double : 2 * X = Y) (low : 2 * z ≤ Y + 1) : z ≤ X := by
  omega

/-- **The cap.** Summing the local checks of a ledger along a witness family
bounds its demand by the average cost along the family. -/
theorem demand_le (l : Ledger) (w : Witness S J H c)
    (res : ∀ r ∈ l.tests, c * r.demand S J ≤ sum H (fun z => r.charge z.1 z.2))
    (quo : ∀ q ∈ l.groups, c * q.due S J ≤ sum H (fun z => q.localDue z.1 z.2))
    (check : ∀ z ∈ H, l.charge z.1 z.2 ≤ a z.1 + sum z.2 l.allow + k * g z.1 z.2) :
    c * l.demand S J ≤ c * (sum S a + sum J l.allow) + k * sum H (fun z => g z.1 z.2) := by
  have lower : c * l.demand S J ≤ sum H (fun z => l.charge z.1 z.2) := by
    have e : sum H (fun z => l.charge z.1 z.2)
        = sum H (fun z => sum z.2 l.weight)
          + sum l.tests (fun r => sum H (fun z => r.charge z.1 z.2))
          + sum l.groups (fun q => sum H (fun z => q.localDue z.1 z.2)) := by
      simp only [Ledger.charge,Half.add]
      rw [Half.transpose H l.tests (fun z r => r.charge z.1 z.2),
        Half.transpose H l.groups (fun z q => q.localDue z.1 z.2)]
    have t1 : c * sum l.tests (fun r => r.demand S J)
        = sum l.tests (fun r => c * r.demand S J) := (Half.mul _ _ _).symm
    have t2 : c * sum l.groups (fun q => q.due S J)
        = sum l.groups (fun q => c * q.due S J) := (Half.mul _ _ _).symm
    rw [e,Ledger.demand,Nat.mul_add,Nat.mul_add,w.cols l.weight,t1,t2]
    exact Nat.add_le_add (Nat.add_le_add_left (Half.mono res) _) (Half.mono quo)
  refine Nat.le_trans lower (Nat.le_trans (Half.mono check) (Nat.le_of_eq ?_))
  rw [Half.add,Half.add,w.owners a,w.cols l.allow,Half.mul,Nat.mul_add]

/-- Consequently no ledger beats the average cost of a witness family. -/
theorem cert_cap (l : Ledger) (w : Witness S J H c) (pc : 0 < c) (_pk : 0 < k)
    (res : ∀ r ∈ l.tests, c * r.demand S J ≤ sum H (fun z => r.charge z.1 z.2))
    (quo : ∀ q ∈ l.groups, c * q.due S J ≤ sum H (fun z => q.localDue z.1 z.2))
    (check : ∀ z ∈ H, l.charge z.1 z.2 ≤ a z.1 + sum z.2 l.allow + k * g z.1 z.2)
    (bound : sum S a + sum J l.allow + k * (d-1) < l.demand S J) :
    c * (d-1) < sum H (fun z => g z.1 z.2) := by
  have b2 : c * (sum S a + sum J l.allow + k * (d-1) + 1) ≤ c * l.demand S J :=
    Nat.mul_le_mul_left c bound
  have e : c * (sum S a + sum J l.allow + k * (d-1) + 1)
      = c * (sum S a + sum J l.allow) + (k * (c * (d-1)) + c) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm c k (d-1),Nat.add_assoc]
  rw [e] at b2
  have h2 := demand_le (a := a) (g := g) (k := k) l w res quo check
  have h3 : k * (c * (d-1)) + c ≤ k * sum H (fun z => g z.1 z.2) :=
    Nat.le_of_add_le_add_left (Nat.le_trans b2 h2)
  have h4 : k * (c * (d-1)) < k * sum H (fun z => g z.1 z.2) := by omega
  exact Nat.lt_of_mul_lt_mul_left h4

/-- **The R133 §2 instance.** Five `K₄` blocks joined in a tree: 68 columns,
190 owners, 272 sites at `N = 500000`, exact optimum `D = 15` and fractional
optimum `10`, with a witness family of multiplicity `5` and total cost `70`
(`scripts/r134_blocks_check.py` recomputes the rows, the hitting numbers, all
190 cost tables, `D`, the LP value and the family from scratch). Any single
ledger stops at `14`, so iterated rounding is strictly stronger than the
(479)/(485)/(486) hierarchy of R131–R132. -/
theorem blocks_cap (l : Ledger) (w : Witness S J H 5) (pk : 0 < k)
    (res : ∀ r ∈ l.tests, 5 * r.demand S J ≤ sum H (fun z => r.charge z.1 z.2))
    (quo : ∀ q ∈ l.groups, 5 * q.due S J ≤ sum H (fun z => q.localDue z.1 z.2))
    (check : ∀ z ∈ H, l.charge z.1 z.2 ≤ a z.1 + sum z.2 l.allow + k * g z.1 z.2)
    (cost : sum H (fun z => g z.1 z.2) = 70)
    (bound : sum S a + sum J l.allow + k * (d-1) < l.demand S J) :
    d ≤ 14 := by
  have h := cert_cap (a := a) (g := g) l w (by decide) pk res quo check bound
  rw [cost] at h
  omega

end Cap


end Assignment

end Tracks

end
end PrefixTree.FourColumns

end Erdos1206
