import Erdos1206
import Erdos1206.RootSeeds
import Erdos1206.SmoothDensity
import Erdos1206.Representative

/-!
A dense multiplier d with all prime factors above Y takes Y-smooth
vertices of [1,N/d] to a union of whole parts of the closed tree at N.
The new parts can split an old part, but cannot merge different ones.
No assumption on closure of the multiplier or of any lifted scale.
-/
namespace Erdos1206.PrefixTree.SmoothTransfer
open LogTickets Collisions RowExcess

variable {N d t K Y x u : Nat}

/-- Only the downward direction of nesting is needed. It works even
when d itself fails both roughness and closure. -/
theorem descend (pd : 0 < d) (n : Node N (d*t)) : Node (N/d) t := by
  refine ⟨Nat.pos_of_mul_pos_left n.pos,(Nat.le_div_iff_mul_le pd).mpr
    (by rw [Nat.mul_comm]; exact n.bound),?_,?_⟩
  · intro i p q
    rw [Nat.div_div_eq_div_mul] at q
    exact (Nat.coprime_mul_iff_left.mp (n.rough i p q)).2
  intro q g a ha b hb ne da db c hc
  have lift : Good N (Narrow.dil d q) := by
    obtain ⟨h1,h2,h3,h4,le,e⟩ := g
    exact ⟨Nat.mul_pos pd h1,Nat.mul_lt_mul_of_pos_left h2 pd,Nat.mul_le_mul_left _ h3,
      Nat.mul_lt_mul_of_pos_left h4 pd,by
        change d*q.b ≤ N
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le pd).mp le,by simp [Narrow.dil,Nat.mul_pow,← Nat.mul_add,e]⟩
  have mem {z : Nat} (hz : z ∈ support q) : d*z ∈ support (Narrow.dil d q) :=
    (List.mem_map (f := (d*·)) (l := support q)).mpr ⟨z,hz,rfl⟩
  exact (Nat.mul_dvd_mul_iff_left pd).mp
    (n.closedRows _ lift _ (mem ha) _ (mem hb)
      (fun e => ne (Nat.eq_of_mul_eq_mul_left pd e))
      (Nat.mul_dvd_mul (Nat.dvd_refl d) da) (Nat.mul_dvd_mul (Nat.dvd_refl d) db) _ (mem hc))

structure Padding (N K Y d : Nat) : Prop where
  pos : 0 < d
  room : K*d ≤ N
  dense : DenseDivisors K d
  rough : ∀ q, 1 < q → q ∣ d → Y < q

/-- A proper node meeting the image descends to a proper node. In
particular an uncovered singleton stays uncovered. -/
theorem factor (pad : Padding N K Y d) (px : 0 < x) (bx : x ≤ N/d)
    (smooth : SmallFactors Y x) (n : Node N u) (big : 1 < u) (dv : u ∣ d*x) :
    ∃ t, u = d*t ∧ t ∣ x ∧ 1 < t ∧ Node (N/d) t ∧ N/u < Y := by
  obtain ⟨a,t,ad,tx,rfl⟩ := Nat.dvd_mul.mp dv
  have pt := Nat.pos_of_dvd_of_pos tx px
  have gt : 1 < t := by
    apply Nat.lt_of_not_ge
    intro le
    rw [show t = 1 by omega,Nat.mul_one] at big n
    exact pad.dense a big ad fun i pi hi => n.rough i pi
      ((Nat.le_div_iff_mul_le n.pos).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans hi pad.room))
  obtain ⟨p,hp,div⟩ := Representative.factor gt
  have small := smooth p hp (Nat.dvd_trans div tx)
  have short : N/(a*t) < Y := by
    apply Nat.lt_of_not_ge
    intro le
    have := (n.rough p (Nat.zero_lt_of_lt hp.1) (Nat.le_trans small le)).symm.eq_one_of_dvd
      (Nat.dvd_trans div (Nat.dvd_mul_left t a))
    have := hp.1
    omega
  obtain ⟨v,hv⟩ := ad
  have len : v ≤ N/(a*t) := by
    apply (Nat.le_div_iff_mul_le n.pos).mpr
    have b := Nat.le_trans (Nat.le_of_dvd px tx) bx
    rw [← Nat.mul_assoc,Nat.mul_comm v,← hv,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le pad.pos).mp b
  have pv := Nat.pos_of_mul_pos_left (hv ▸ pad.pos : 0 < a*v)
  have one : v = 1 := by
    by_cases h : 1 < v
    · have := pad.rough v h ⟨a,by rw [Nat.mul_comm]; exact hv⟩
      omega
    omega
  rw [one,Nat.mul_one] at hv
  subst a
  exact ⟨t,rfl,tx,gt,descend pad.pos n,short⟩

/-- The part above d*x is contained in the dilation of a single old
part. All its coordinates after removing d remain Y-smooth. -/
theorem refine_child (pad : Padding N K Y d) (px : 0 < x) (bx : x ≤ N/d)
    (smooth : SmallFactors Y x) (c : Child N u) (dv : u ∣ d*x) :
    ∃ v, Child (N/d) v ∧ v ∣ x ∧ ∀ z, 0 < z → z ≤ N → u ∣ z →
      ∃ y, z = d*y ∧ v ∣ y ∧ y ≤ N/d ∧ SmallFactors Y y := by
  obtain ⟨t,rfl,tx,gt,n,short⟩ := factor pad px bx smooth c.1 c.2.1 dv
  obtain ⟨v,hv,vt⟩ := n.parent_child gt
  refine ⟨v,hv,Nat.dvd_trans vt tx,?_⟩
  rintro z pz bz ⟨j,rfl⟩
  have pj := Nat.pos_of_mul_pos_left pz
  have le : j ≤ N/(d*t) := (Nat.le_div_iff_mul_le c.1.pos).mpr (by rw [Nat.mul_comm]; exact bz)
  refine ⟨t*j,Nat.mul_assoc ..,Nat.dvd_trans vt (Nat.dvd_mul_right t j),
    (Nat.le_div_iff_mul_le pad.pos).mpr (by rw [Nat.mul_comm,← Nat.mul_assoc]; exact bz),?_⟩
  intro p hp h
  rcases hp.split h with ht|hj
  · exact smooth p hp (Nat.dvd_trans ht tx)
  exact Nat.le_trans (Nat.le_of_dvd pj hj) (by omega)

theorem Padding.coprime (pad : Padding N K Y d) (smooth : SmallFactors Y x) :
    Nat.Coprime d x := by
  apply Nat.gcd_eq_one_iff.mpr
  intro b hd hx
  have pos := Nat.pos_of_dvd_of_pos hd pad.pos
  by_cases h : 1 < b
  · obtain ⟨p,hp,pb⟩ := Representative.factor h
    exact False.elim (Nat.not_lt_of_ge (smooth p hp (Nat.dvd_trans pb hx))
      (pad.rough p hp.1 (Nat.dvd_trans pb hd)))
  omega

/-- Distinct multipliers at a common cutoff charge disjoint images,
including when they give different quotient heights. -/
theorem unique {e y H : Nat} (a : Padding N K Y d) (b : Padding N H Y e)
    (sx : SmallFactors Y x) (sy : SmallFactors Y y) (eq : d*x = e*y) :
    d = e ∧ x = y := by
  have de := (a.coprime sy).dvd_of_dvd_mul_right (show d ∣ e*y from ⟨x,eq.symm⟩)
  have ed := (b.coprime sx).dvd_of_dvd_mul_right (show e ∣ d*x from ⟨y,eq⟩)
  obtain rfl := Nat.dvd_antisymm de ed
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left a.pos eq⟩

/-- A direct realization when the lifted scale is itself a node.
Only descent needs to be checked for all competing ancestors. -/
theorem direct (pad : Padding N K Y d) (sm : SmallFactors Y t)
    (old : Child (N/d) t) (lift : Node N (d*t)) : Child N (d*t) := by
  refine ⟨lift,Nat.lt_of_lt_of_le old.2.1 (Nat.le_mul_of_pos_left _ pad.pos),?_⟩
  intro u n gt dv
  obtain ⟨v,rfl,vt,hv,c,_⟩ := factor pad old.1.pos old.1.bound sm n gt dv
  exact Nat.mul_le_mul_left _ (old.2.2 _ c hv vt)

open GlobalDensity.PrimeLayers Half Classical
noncomputable section

def smooth (h Y : Nat) := Density.points (SmallFactors Y) h

/-- A separated choice on the smooth part of the old prefix. -/
def Feasible (h Y : Nat) (L : List Nat) :=
  L.Nodup ∧ L ⊆ smooth h Y ∧
  ∀ v, Child h v → IsCubeSidon (L.filter fun x => decide (v ∣ x))

private theorem capacity {A : List Nat} (nd : A.Nodup) (sub : A ⊆ List.range' 1 N)
    (ok : ∀ u, Child N u → IsCubeSidon (A.filter fun x => decide (u ∣ x))) :
    A.length ≤ separate best N := by
  let R := (List.range' 1 N).filter fun x => decide (x ∉ (blocks N).flatten)
  let F := fun u => A.filter fun x => decide (u ∣ x)
  have incl : A ⊆ R ++ (children N).flatMap F := by
    intro x hx
    by_cases h : x ∈ (blocks N).flatten
    · obtain ⟨U,hu,m⟩ := List.mem_flatten.mp h
      obtain ⟨u,ht,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,ht,List.mem_filter.mpr
        ⟨hx,decide_eq_true (Nat.dvd_mul_right _ _)⟩⟩)
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨sub hx,decide_eq_true h⟩)
  have cap (u) (hu : u ∈ children N) : (F u).length ≤ best (N/u) := by
    have c := mem_children.mp hu
    rw [← block_opt c.1.pos]
    refine (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _
      (nd.sublist List.filter_sublist) ?_ (ok u c)
    intro x hx
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    obtain ⟨j,rfl⟩ := of_decide_eq_true b
    obtain ⟨p,l⟩ := List.mem_range'_1.mp (sub a)
    have z := (Nat.le_div_iff_mul_le c.1.pos).mpr (show j*u ≤ N by rw [Nat.mul_comm]; omega)
    exact List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨Nat.pos_of_mul_pos_left p,by omega⟩,rfl⟩
  have b := nd.length_le_of_subset incl
  rw [List.length_append,List.length_flatMap] at b
  rw [← parts_length,parts,List.length_append,pick_len]
  exact Nat.le_trans b (Nat.add_le_add_left (Half.mono cap) _)

variable {D : List Nat} {L : Nat → List Nat}

/-- A lower estimate on the actual root loss, simultaneously at all
quotient heights. The same smooth cutoff Y is used for every multiplier.
A choice L d can optimize independently in every old part. -/
theorem transfer (nd : D.Nodup) (pad : ∀ d ∈ D, Padding N K Y d)
    (ok : ∀ d ∈ D, Feasible (N/d) Y (L d)) :
    sum D (fun d => (L d).length) ≤
      loss best N + sum D (fun d => opt (smooth (N/d) Y)) := by
  let W := fun d => (smooth (N/d) Y).map (d*·)
  let V := fun d => (L d).map (d*·)
  let B := bestSet N
  let R := B.filter fun x => decide (x ∉ D.flatMap W)
  let A := R ++ D.flatMap V
  have b := Classical.choose_spec (cubeSidon_maximum (List.range' 1 N))
  have bn : B.Nodup := b.1
  have bs : IsCubeSidon B := b.2.2.1
  have bv : B ⊆ List.range' 1 N := b.2.1
  have inc (d) (hd : d ∈ D) : V d ⊆ W d := List.map_subset _ (ok d hd).2.1
  have sub : D.flatMap V ⊆ D.flatMap W := by
    intro z hz
    obtain ⟨d,hd,m⟩ := List.mem_flatMap.mp hz
    exact List.mem_flatMap.mpr ⟨d,hd,inc d hd m⟩
  have dis {d e z} (hd : d ∈ D) (he : e ∈ D) (m : z ∈ W d) (r : z ∈ W e) : d = e := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp r
    exact (unique (pad d hd) (pad e he) (Density.mem.mp hx).2.2
      (Density.mem.mp hy).2.2 eq.symm).1
  have an : A.Nodup := by
    refine List.nodup_append.mpr ⟨bn.sublist List.filter_sublist,?_,?_⟩
    · rw [List.Nodup,List.pairwise_flatMap]
      refine ⟨fun d hd => List.pairwise_map.mpr (List.Pairwise.imp
        (fun ne eq => ne (Nat.eq_of_mul_eq_mul_left (pad d hd).pos eq)) (ok d hd).1),
        List.Pairwise.imp_of_mem ?_ nd⟩
      rintro d e hd he ne z hz _ hy rfl
      exact ne (dis hd he (inc _ hd hz) (inc _ he hy))
    · rintro z hz _ hy rfl
      exact of_decide_eq_true (List.mem_filter.mp hz).2 (sub hy)
  have av : A ⊆ List.range' 1 N := by
    refine List.append_subset.mpr ⟨List.Subset.trans List.filter_sublist.subset bv,?_⟩
    intro z hz
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp (sub hz)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,l,_⟩ := Density.mem.mp hx
    have le := (Nat.le_div_iff_mul_le (pad d hd).pos).mp l
    exact List.mem_range'_1.mpr ⟨Nat.mul_pos (pad d hd).pos p,by rw [Nat.mul_comm]; omega⟩
  have localSidon (u) (c : Child N u) : IsCubeSidon (A.filter fun z => decide (u ∣ z)) := by
    by_cases hit : ∃ d ∈ D, ∃ z ∈ W d, u ∣ z
    · obtain ⟨d,hd,z,hz,dv⟩ := hit
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      obtain ⟨p,l,s⟩ := Density.mem.mp hx
      obtain ⟨v,hv,_,all⟩ := refine_child (pad d hd) p l s c dv
      apply (sidon_dilate (pad d hd).pos ((ok d hd).2.2 v hv)).subset
      intro z hz
      obtain ⟨m,e⟩ := List.mem_filter.mp hz
      obtain ⟨p',l'⟩ := List.mem_range'_1.mp (av m)
      obtain ⟨y,rfl,vy,ly,sy⟩ := all z p' (by omega) (of_decide_eq_true e)
      have py := Nat.pos_of_mul_pos_left p'
      have ym : d*y ∈ W d := List.mem_map.mpr ⟨y,Density.mem.mpr ⟨py,ly,sy⟩,rfl⟩
      rcases List.mem_append.mp m with a|a
      · exact False.elim (of_decide_eq_true (List.mem_filter.mp a).2
          (List.mem_flatMap.mpr ⟨d,hd,ym⟩))
      obtain ⟨e,he,r⟩ := List.mem_flatMap.mp a
      obtain rfl := dis hd he ym (inc _ he r)
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp r
      obtain rfl := Nat.eq_of_mul_eq_mul_left (pad d hd).pos eq
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hj,decide_eq_true vy⟩,rfl⟩
    apply bs.subset
    intro z hz
    obtain ⟨m,e⟩ := List.mem_filter.mp hz
    rcases List.mem_append.mp m with a|a
    · exact (List.mem_filter.mp a).1
    obtain ⟨d,hd,r⟩ := List.mem_flatMap.mp (sub a)
    exact False.elim (hit ⟨d,hd,z,r,of_decide_eq_true e⟩)
  have low := capacity an av localSidon
  have len : A.length = R.length + sum D (fun d => (L d).length) := by
    simp [A,V,List.length_flatMap,sum]
  rw [len] at low
  let T := fun d => B.filter fun z => decide (z ∈ W d)
  have cover : B ⊆ R ++ D.flatMap T := by
    intro z hz
    by_cases h : z ∈ D.flatMap W
    · obtain ⟨d,hd,m⟩ := List.mem_flatMap.mp h
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨d,hd,List.mem_filter.mpr ⟨hz,decide_eq_true m⟩⟩)
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨hz,decide_eq_true h⟩)
  have cap (d) (hd : d ∈ D) : (T d).length ≤ opt (smooth (N/d) Y) := by
    rw [← opt_dilate (pad d hd).pos]
    exact (Classical.choose_spec (cubeSidon_maximum _)).2.2.2 _
      (bn.sublist List.filter_sublist) (fun _ hz => of_decide_eq_true (List.mem_filter.mp hz).2)
      (bs.subset List.filter_sublist.subset)
  have high := bn.length_le_of_subset cover
  rw [List.length_append,List.length_flatMap] at high
  have optB : best N ≤ R.length + sum D (fun d => opt (smooth (N/d) Y)) :=
    Nat.le_trans high (Nat.add_le_add_left (Half.mono cap) _)
  unfold loss
  omega

end
end Erdos1206.PrefixTree.SmoothTransfer
