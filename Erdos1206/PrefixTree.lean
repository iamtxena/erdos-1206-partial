import Erdos1206.ThinCopies
import Erdos1206.Half

/-!
A family of nested copies of complete prefixes. A scale t divides every
entry of any row it meets twice. The roughness condition ensures that
overlapping copies are nested. The full tree below t is that of [1,N/t].
-/
namespace Erdos1206.PrefixTree
open Collisions RowExcess ThinCopies
variable {N t d u : Nat}

def Sealed (N t : Nat) :=
  ∀ q, Good N q → ∀ x ∈ support q, ∀ y ∈ support q, x ≠ y →
    t ∣ x → t ∣ y → ∀ z ∈ support q, t ∣ z

structure Node (N t : Nat) : Prop where
  pos : 0 < t
  bound : t ≤ N
  rough : ∀ i, 0 < i → i ≤ N/t → Nat.Coprime t i
  closedRows : Sealed N t

theorem root (p : 0 < N) : Node N 1 :=
  ⟨by omega,by omega,fun _ _ _ => by simp,fun _ _ _ _ _ _ _ _ _ z _ => Nat.one_dvd z⟩

theorem Node.window (a : Node N t) : Window (N/t) N t := by
  constructor
  · exact Nat.mul_div_le _ _
  rw [Nat.mul_comm]
  exact Nat.lt_mul_div_succ N a.pos

theorem of_free (p : 0 < t) (b : t ≤ N)
    (r : ∀ i, 0 < i → i ≤ N/t → Nat.Coprime t i)
    (f : Density.Free (Bad (N/t)) t) : Node N t := by
  refine ⟨p,b,r,?_⟩
  intro q g x hx y hy n dx dy
  exact closed (h := N/t) (by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ N p)
    f g hx hy n dx dy

theorem Node.laminar (a : Node N t) (le : t ≤ u)
    {x : Nat} (p : 0 < x) (q : x ≤ N) (tx : t ∣ x) (ux : u ∣ x) : t ∣ u := by
  obtain ⟨i,rfl⟩ := ux
  have sm : i ≤ N/t := (Nat.le_div_iff_mul_le a.pos).mpr (by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) q)
  exact (a.rough i (Nat.pos_of_mul_pos_left p) sm).dvd_of_dvd_mul_right tx

theorem Node.small (a : Node N t) (proper : 1 < t) : (N/t)^2 < N := by
  have p := Nat.div_pos a.bound a.pos
  have h : N/t < t := by
    apply Nat.lt_of_not_ge
    intro le
    have := a.rough t a.pos le
    unfold Nat.Coprime at this
    rw [Nat.gcd_self] at this
    omega
  rw [Nat.pow_two]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h p) (Nat.div_mul_le_self _ _)

private theorem dil_good (p : 0 < t) {q : Quad} (g : Good (N/t) q) :
    Good N (Narrow.dil t q) := by
  obtain ⟨ha,hc,hd,hb,le,e⟩ := g
  exact ⟨Nat.mul_pos p ha,Nat.mul_lt_mul_of_pos_left hc p,Nat.mul_le_mul_left _ hd,
    Nat.mul_lt_mul_of_pos_left hb p,by
      change t*q.b ≤ N
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le p).mp le,by simp [Narrow.dil,Nat.mul_pow,← Nat.mul_add,e]⟩

private theorem scale_mem {q : Quad} {x : Nat} (m : x ∈ support q) :
    t*x ∈ support (Narrow.dil t q) :=
  (List.mem_map (f := (t*·)) (l := support q)).mpr ⟨x,m,rfl⟩

theorem Node.seal_iff (a : Node N t) :
    Sealed N (t*d) ↔ Sealed (N/t) d := by
  constructor
  · intro h q g x hx y hy n dx dy z hz
    exact (Nat.mul_dvd_mul_iff_left a.pos).mp
      (h _ (dil_good a.pos g) _ (scale_mem hx) _ (scale_mem hy)
        (fun e => n (Nat.eq_of_mul_eq_mul_left a.pos e))
        (Nat.mul_dvd_mul (Nat.dvd_refl t) dx) (Nat.mul_dvd_mul (Nat.dvd_refl t) dy) _ (scale_mem hz))
  · intro h q g x hx y hy n dx dy z hz
    have m := a.closedRows q g x hx y hy n (Nat.dvd_trans (Nat.dvd_mul_right _ _) dx)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) dy)
    obtain ⟨r,k,e⟩ := descend a.window g m
    rw [e] at hx hy hz
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hy
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hz
    exact (Nat.mul_dvd_mul_iff_left a.pos).mpr (h r k _ hX _ hY
      (fun e => n (congrArg (t*·) e)) (Nat.mul_dvd_mul_iff_left a.pos |>.mp dx)
      (Nat.mul_dvd_mul_iff_left a.pos |>.mp dy) _ hZ)

/-- All descendants and their lengths are determined by the length
of the parent. There is no information about higher ancestors to carry. -/
theorem Node.nested (a : Node N t) : Node N (t*d) ↔ Node (N/t) d := by
  constructor
  · intro b
    refine ⟨Nat.pos_of_mul_pos_left b.pos, (Nat.le_div_iff_mul_le a.pos).mpr
      (by rw [Nat.mul_comm]; exact b.bound),?_,a.seal_iff.mp b.closedRows⟩
    intro i p q
    rw [Nat.div_div_eq_div_mul] at q
    exact (Nat.coprime_mul_iff_left.mp (b.rough i p q)).2
  · intro b
    refine ⟨Nat.mul_pos a.pos b.pos,by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le a.pos).mp b.bound,?_,a.seal_iff.mpr b.closedRows⟩
    intro i p q
    rw [← Nat.div_div_eq_div_mul] at q
    exact Nat.coprime_mul_iff_left.mpr
      ⟨a.rough i p (Nat.le_trans q (Nat.div_le_self _ _)),b.rough i p q⟩

/-- External rows cannot require two coordinates of the block. -/
theorem Node.external (a : Node N t) {q : Quad} (g : Good N q)
    {z : Nat} (hz : z ∈ support q) (out : ¬t ∣ z)
    {x y : Nat} (hx : x ∈ support q) (hy : y ∈ support q) (dx : t ∣ x) (dy : t ∣ y) :
    x = y := Classical.byContradiction fun n => out (a.closedRows q g x hx y hy n dx dy z hz)

noncomputable section
open Classical Half

def Child (N t : Nat) :=
  Node N t ∧ 1 < t ∧ ∀ u, Node N u → 1 < u → u ∣ t → t ≤ u

def scales (N : Nat) := Density.points (Node N) N
def children (N : Nat) := Density.points (Child N) N

theorem mem_scales : t ∈ scales N ↔ Node N t :=
  ⟨fun h => (Density.mem.mp h).2.2,fun b => Density.mem.mpr ⟨b.pos,b.bound,b⟩⟩

theorem mem_children : t ∈ children N ↔ Child N t :=
  ⟨fun h => (Density.mem.mp h).2.2,fun b => Density.mem.mpr ⟨b.1.pos,b.1.bound,b⟩⟩

theorem Child.unique (a : Child N t) (b : Child N u) {x : Nat} (p : 0 < x)
    (q : x ≤ N) (t' : t ∣ x) (u' : u ∣ x) : t = u := by
  rcases Nat.le_total t u with h|h
  · exact Nat.le_antisymm h (b.2.2 t a.1 a.2.1 (a.1.laminar h p q t' u'))
  · exact Nat.le_antisymm (a.2.2 u b.1 b.2.1 (b.1.laminar h p q u' t')) h

theorem Node.parent_child (a : Node N t) (p : 1 < t) : ∃ d, Child N d ∧ d ∣ t := by
  obtain ⟨d,⟨b,q,div⟩,m⟩ := Divisors.least
    (P := fun d => Node N d ∧ 1 < d ∧ d ∣ t) ⟨t,a,p,Nat.dvd_refl _⟩
  exact ⟨d,⟨b,q,fun u c r e => m u ⟨c,r,Nat.dvd_trans e div⟩⟩,div⟩

private def layer (N : Nat) (L : Nat → List Nat) (d : Nat) :=
  (L (N/d)).map (d*·)

private theorem flat_nd (N : Nat) (L : Nat → List Nat) (nd : ∀ n, (L n).Nodup)
    (sub : ∀ n, L n ⊆ List.range' 1 n) : ((children N).flatMap (layer N L)).Nodup := by
  have ran (d : Nat) (hd : Child N d) {x : Nat} (hx : x ∈ layer N L d) :
      0 < x ∧ x ≤ N ∧ d ∣ x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have ⟨a,b⟩ := List.mem_range'_1.mp (sub _ hi)
    exact ⟨Nat.mul_pos hd.1.pos a,Nat.le_trans (Nat.mul_le_mul_left d (by omega : i ≤ N/d))
      (Nat.mul_div_le _ _),Nat.dvd_mul_right _ _⟩
  rw [List.Nodup,List.pairwise_flatMap]
  constructor
  · intro d hd
    rw [layer,List.pairwise_map]
    exact List.Pairwise.imp (fun ne e => ne (Nat.eq_of_mul_eq_mul_left
      (mem_children.mp hd).1.pos e)) (nd _)
  · refine List.Pairwise.imp_of_mem ?_ (Density.nodup (Child N) N)
    rintro a b ha hb ne x hx _ hy rfl
    have u := mem_children.mp ha
    have v := mem_children.mp hb
    have ⟨p,q,d⟩ := ran a u hx
    exact ne (u.unique v p q d (ran b v hy).2.2)

/-- One chosen subset per child block, written in ambient coordinates. -/
def pick (N : Nat) (L : Nat → List Nat) := (children N).flatMap (layer N L)

theorem pick_nodup (N : Nat) (L : Nat → List Nat) (nd : ∀ n, (L n).Nodup)
    (sub : ∀ n, L n ⊆ List.range' 1 n) : (pick N L).Nodup := flat_nd N L nd sub

theorem pick_len (N : Nat) (L : Nat → List Nat) :
    (pick N L).length = sum (children N) (fun d => (L (N/d)).length) := by
  simp only [pick, List.length_flatMap, layer, List.length_map, sum]

/-- Total number of vertices accounted for by the proper children. -/
def volume (N : Nat) := sum (children N) (fun d => N/d)

def block (N d : Nat) := (List.range' 1 (N/d)).map (d*·)
def blocks (N : Nat) := (children N).map (block N)

theorem union_spec (N : Nat) :
    (blocks N).flatten.Nodup ∧ (blocks N).flatten ⊆ List.range' 1 N ∧
    (blocks N).flatten.length = volume N := by
  let V := fun n => List.range' 1 n
  have nd := flat_nd N V (fun _ => List.nodup_range') (fun n => List.Subset.refl _)
  have sub : (children N).flatMap (layer N V) ⊆ V N := by
    intro x hx
    obtain ⟨d,hd,m⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b⟩ := List.mem_range'_1.mp hi
    have l := Nat.le_trans (Nat.mul_le_mul_left d (by omega : i ≤ N/d)) (Nat.mul_div_le _ _)
    exact List.mem_range'_1.mpr ⟨Nat.mul_pos (mem_children.mp hd).1.pos a,by omega⟩
  change ((children N).flatMap (layer N V)).Nodup ∧
    (children N).flatMap (layer N V) ⊆ V N ∧
    ((children N).flatMap (layer N V)).length = volume N
  refine ⟨nd,sub,?_⟩
  simp only [List.length_flatMap,layer,V,List.length_map,List.length_range',volume,sum]

theorem pick_sub_union (N : Nat) (L : Nat → List Nat)
    (sub : ∀ n, L n ⊆ List.range' 1 n) : pick N L ⊆ (blocks N).flatten := by
  intro x hx
  obtain ⟨d,hd,m⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  exact List.mem_flatten.mpr ⟨block N d,List.mem_map.mpr ⟨d,hd,rfl⟩,
    List.mem_map.mpr ⟨i,sub _ hi,rfl⟩⟩

theorem volume_le (N : Nat) : volume N ≤ N := by
  obtain ⟨nd,sub,len⟩ := union_spec N
  simpa only [len,List.length_range'] using nd.length_le_of_subset sub

theorem decompose (p : 0 < N) : (scales N).Perm
    (1 :: (children N).flatMap (layer N scales)) := by
  have nd := flat_nd N scales (fun _ => Density.nodup _ _) (fun _ => List.filter_sublist.subset)
  have mem (x) : x ∈ (children N).flatMap (layer N scales) ↔ Node N x ∧ 1 < x := by
    constructor
    · intro m
      obtain ⟨d,hd,u⟩ := List.mem_flatMap.mp m
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp u
      have a := mem_children.mp hd
      have b := mem_scales.mp hi
      exact ⟨a.1.nested.mpr b,Nat.lt_of_lt_of_le a.2.1 (Nat.le_mul_of_pos_right _ b.pos)⟩
    · rintro ⟨m,l⟩
      obtain ⟨d,hd,i,rfl⟩ := m.parent_child l
      exact List.mem_flatMap.mpr ⟨d,mem_children.mpr hd,List.mem_map.mpr
        ⟨i,mem_scales.mpr (hd.1.nested.mp m),rfl⟩⟩
  refine (List.perm_ext_iff_of_nodup (Density.nodup _ _) (List.nodup_cons.mpr
    ⟨fun h => Nat.lt_irrefl _ ((mem 1).mp h).2,nd⟩)).mpr ?_
  intro x
  change x ∈ scales N ↔ _
  rw [List.mem_cons,mem,mem_scales]
  constructor
  · intro h
    have := h.pos
    by_cases e : x = 1
    · exact Or.inl e
    exact Or.inr ⟨h,by omega⟩
  · rintro (rfl|u)
    · exact root p
    exact u.1

def total (w : Nat → Nat) (N : Nat) := sum (scales N) fun t => w (N/t)
def subtotal (w : Nat → Nat) (N : Nat) := sum (children N) fun t => w (N/t)

theorem split (w : Nat → Nat) (p : 0 < N) :
    total w N = w N + subtotal (total w) N := by
  have add (l : List Nat) :
      ((l.flatMap (layer N scales)).map (fun d => w (N/d))).sum =
        (l.map (fun d => total w (N/d))).sum := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
      simp only [layer,total,sum,List.map_map,Function.comp_def,Nat.div_div_eq_div_mul,
        List.map_cons,List.sum_cons]
  unfold total
  rw [sum,((decompose p).map (fun d => w (N/d))).sum_nat,List.map_cons,List.sum_cons,
    Nat.div_one,add]
  rfl

/-- Every uncovered vertex is a singleton with capacity one. -/
def separate (f : Nat → Nat) (N : Nat) := N - volume N + subtotal f N

def loss (f : Nat → Nat) (N : Nat) := separate f N - f N

/-- Every missing point is charged to a single level. -/
theorem telescope (f : Nat → Nat) (cap : ∀ n, 0 < n → f n ≤ separate f n)
    (p : 0 < N) : f N + total (loss f) N = N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have u : subtotal f N + subtotal (total (loss f)) N = volume N := by
      unfold subtotal volume
      rw [← Half.add]
      apply Half.congr_sum
      intro d hd
      have a := mem_children.mp hd
      exact ih _ (Nat.div_lt_self p a.2.1) (Nat.div_pos a.1.bound a.1.pos)
    rw [split _ p]
    have c := cap N p
    have := volume_le N
    rw [loss,separate]
    unfold separate at c
    omega

theorem path_step {n D K v w a b : Nat} (pos : 0 < a) (le : a ≤ b)
    (base : D*n ≤ D*K*b+v) (cost : D*n*(b-a) ≤ b*w) :
    D*n ≤ D*K*a+(w+v) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.lt_of_lt_of_le pos le)
  have x := Nat.mul_le_mul_left a base
  have y := Nat.mul_le_mul_right v le
  have e := congrArg (D*n * ·) (Nat.sub_add_cancel le)
  rw [Nat.mul_add] at e
  calc
    b*(D*n) = D*n*(b-a) + a*(D*n) := by rw [Nat.mul_comm b,← e,Nat.mul_comm a]
    _ ≤ b*w + a*(D*K*b+v) := Nat.add_le_add cost x
    _ = b*w + b*(D*K*a) + a*v := by rw [Nat.mul_add]; ac_rfl
    _ ≤ b*w + b*(D*K*a) + b*v := Nat.add_le_add_left y _
    _ = b*(D*K*a+(w+v)) := by rw [Nat.mul_add,Nat.mul_add]; ac_rfl

/-- Truncated path bound. D clears the denominators of the charges
n * (separate f n - f n) / separate f n at sizes n ≥ K. -/
theorem path (f w : Nat → Nat) {K D : Nat} (pk : 0 < K)
    (cap : ∀ n, 0 < n → 0 < f n ∧ f n ≤ separate f n)
    (pay : ∀ n, K ≤ n → n ≤ N → D*n*loss f n ≤ separate f n*w n)
    (p : 0 < N) : D*N ≤ D*K*f N + total w N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    obtain ⟨pos,le⟩ := cap N p
    by_cases large : K ≤ N
    · have u : D * volume N ≤ D*K*subtotal f N + subtotal (total w) N := by
        unfold volume subtotal
        rw [← Half.mul,← Half.mul,← Half.add]
        apply Half.mono
        intro d hd
        have a := mem_children.mp hd
        exact ih _ (Nat.div_lt_self p a.2.1) (fun n g h =>
          pay n g (Nat.le_trans h (Nat.div_le_self _ _))) (Nat.div_pos a.1.bound a.1.pos)
      have l := Nat.mul_le_mul_right (N-volume N) (Nat.le_mul_of_pos_right D pk)
      have eq := congrArg (D*·) (Nat.sub_add_cancel (volume_le N))
      rw [Nat.mul_add] at eq
      have base : D*N ≤ D*K*separate f N + subtotal (total w) N := by
        rw [separate,Nat.mul_add]
        omega
      rw [split _ p]
      exact path_step pos le base (pay N large (Nat.le_refl _))
    · have a := Nat.mul_le_mul_left D (Nat.le_trans (by omega : N ≤ K)
        (Nat.le_mul_of_pos_right K pos))
      rw [← Nat.mul_assoc] at a
      exact Nat.le_trans a (Nat.le_add_right _ _)

private theorem double_step {n a b u w k : Nat} (p : 0 < a) (l : a ≤ b)
    (low : k*n ≤ 2^k*a + 2*(w+u)) (high : (k+1)*n ≤ 2^(k+1)*b + 2*u)
    (pay : n*(b-a) ≤ a*w) :
    (k+1)*n ≤ 2^(k+1)*a + 2*(w+u) := by
  by_cases large : n ≤ 2^k*a
  · rw [Nat.pow_succ,Nat.mul_right_comm,Nat.succ_mul]
    omega
  have t := Nat.le_trans (Nat.mul_le_mul_right (b-a) (Nat.le_of_not_ge large)) pay
  rw [Nat.mul_comm _ a,Nat.mul_assoc] at t
  have d := Nat.le_of_mul_le_mul_left t p
  have e := congrArg (2^(k+1)*·) (Nat.sub_add_cancel l)
  rw [Nat.mul_add,Nat.pow_succ,Nat.mul_right_comm (2^k) 2 (b-a)] at e
  rw [Nat.pow_succ] at high ⊢
  omega

/-- At each level pay the loss relative to the retained optimum.
This dyadic bound converts a bounded average cost into a uniform
lower bound on the density, without any real analysis. -/
theorem dyadic (f w : Nat → Nat)
    (cap : ∀ n, 0 < n → 0 < f n ∧ f n ≤ separate f n)
    (pay : ∀ n, 0 < n → n ≤ N → n*loss f n ≤ f n*w n)
    (k : Nat) (p : 0 < N) : k*N ≤ 2^k*f N + 2*total w N := by
  induction k generalizing N with
  | zero => simp
  | succ k prev =>
    induction N using Nat.strongRecOn with
    | ind N ih =>
      have u : (k+1)*volume N ≤ 2^(k+1)*subtotal f N + 2*subtotal (total w) N := by
        unfold volume subtotal
        rw [← Half.mul,← Half.mul,← Half.mul,← Half.add]
        apply Half.mono
        intro d hd
        have a := mem_children.mp hd
        exact ih _ (Nat.div_lt_self p a.2.1) (fun n g h =>
          pay n g (Nat.le_trans h (Nat.div_le_self _ _))) (Nat.div_pos a.1.bound a.1.pos)
      have l := Nat.mul_le_mul_right (N-volume N) (Nat.le_of_lt (Nat.lt_two_pow_self (n := k+1)))
      have eq := congrArg ((k+1)*·) (Nat.sub_add_cancel (volume_le N))
      rw [Nat.mul_add] at eq
      have base : (k+1)*N ≤ 2^(k+1)*separate f N + 2*subtotal (total w) N := by
        rw [separate,Nat.mul_add]
        omega
      have h := prev pay p
      rw [split _ p] at h ⊢
      exact double_step (cap N p).1 (cap N p).2 h base (pay N p (Nat.le_refl _))

end
end Erdos1206.PrefixTree
