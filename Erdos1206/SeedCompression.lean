import Erdos1206.ColumnMass
import Erdos1206.RootSeeds

/-!
Count dilations of a primitive row of height k which are external to
all proper children. Replace the least prime of a child by a dense
integer, retaining its quotient. A second condition on the factors of
this integer makes the quotient recoverable throughout a length band.
-/

namespace Erdos1206.PrefixTree.Compression
open Half
noncomputable section

def Bare (n y : Nat) := ∀ t ∈ children n, ¬ t ∣ y

def copies (n k : Nat) := Density.points (Bare n) (n/k)

theorem twelve (n : Nat) : copies n 12 = seeds n := rfl

variable {n k H y z i j p : Nat}

theorem split_count (n : Nat) (_pk : 0 < k) :
    (copies n k).length + subtotal (fun h => h/k) n = n/k := by
  let L := fun m => List.range' 1 (m/k)
  have rg (x : Nat) : x ∈ L n ↔ 0 < x ∧ x ≤ n/k := by
    rw [show L n = List.range' 1 (n/k) from rfl,List.mem_range'_1]
    omega
  have sp (x : Nat) : x ∈ pick n L ↔ x ∈ L n ∧ ∃ t ∈ children n, t ∣ x := by
    rw [rg]
    constructor
    · intro m
      obtain ⟨t,mt,hm⟩ := List.mem_flatMap.mp m
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hm
      obtain ⟨b,h⟩ := List.mem_range'_1.mp ma
      have pt := (mem_children.mp mt).1.pos
      refine ⟨⟨Nat.mul_pos pt b,?_⟩,t,mt,Nat.dvd_mul_right _ _⟩
      have q : a ≤ n/k/t := by
        rw [Nat.div_div_eq_div_mul,Nat.mul_comm k,← Nat.div_div_eq_div_mul]
        omega
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le pt).mp q
    · rintro ⟨⟨b,h⟩,t,mt,a,rfl⟩
      have q := (Nat.le_div_iff_mul_le (mem_children.mp mt).1.pos).mpr
        (show a*t ≤ n/k by rwa [Nat.mul_comm])
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm k,← Nat.div_div_eq_div_mul] at q
      exact List.mem_flatMap.mpr ⟨t,mt,List.mem_map.mpr ⟨a,List.mem_range'_1.mpr
        ⟨Nat.pos_of_mul_pos_left b,by omega⟩,rfl⟩⟩
  have nd : (copies n k ++ pick n L).Nodup := by
    refine List.nodup_append.mpr ⟨Density.nodup _ _,pick_nodup n L
      (fun _ => List.nodup_range') ?_,?_⟩
    · intro m x hx
      have := List.mem_range'_1.mp hx
      have := Nat.div_le_self m k
      exact List.mem_range'_1.mpr (by omega)
    rintro x hx _ hy rfl
    obtain ⟨t,ht,dv⟩ := ((sp x).mp hy).2
    exact (Density.mem.mp hx).2.2 t ht dv
  have perm : (copies n k ++ pick n L).Perm (L n) := by
    apply (List.perm_ext_iff_of_nodup nd List.nodup_range').mpr
    intro x
    rw [List.mem_append,sp,rg,copies,Density.mem,Bare]
    by_cases h : ∃ t ∈ children n, t ∣ x
    · grind
    · grind
  have e := perm.length_eq
  rw [List.length_append,pick_len] at e
  simpa only [L,List.length_range',subtotal] using e

/-- The only rounding error at the root has the opposite sign
from each rounding error at a child. -/
theorem residues (n : Nat) (pk : 0 < k) :
    k*(copies n k).length + n%k =
      n - volume n + subtotal (fun h => h%k) n := by
  have t : k*subtotal (fun h => h/k) n + subtotal (fun h => h%k) n = volume n := by
    unfold subtotal volume
    rw [← Half.mul,← Half.add]
    exact Half.congr_sum fun _ _ => Nat.div_add_mod _ _
  have s := congrArg (k * ·) (split_count n pk)
  rw [Nat.mul_add] at s
  have := Nat.div_add_mod n k
  have := volume_le n
  omega

theorem copies_le (n : Nat) (pk : 0 < k) :
    k*(copies n k).length + n%k ≤ columnMass k n := by
  rw [residues n pk]
  apply Nat.add_le_add_left
  apply Half.mono
  intro t _
  exact Nat.le_min_of_le_of_le (Nat.le_of_lt (Nat.mod_lt _ pk)) (Nat.mod_le _ _)

theorem columns_le (n : Nat) (pk : 0 < k) :
    columnMass k n ≤ k*(copies n k).length + n%k +
      k*((children n).filter (fun t => k ≤ n/t)).length := by
  rw [residues n pk]
  have z : subtotal (min k) n ≤ subtotal (fun h => h%k) n +
      k*((children n).filter (fun t => k ≤ n/t)).length := by
    unfold subtotal
    generalize children n = L
    induction L with
    | nil => simp [sum]
    | cons t L ih =>
      by_cases h : k ≤ n/t
      · simp only [sum,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true h,
          ↓reduceIte,List.length_cons,Nat.mul_succ] at *
        omega
      · have a := Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)
        simp only [sum,List.map_cons,List.sum_cons,List.filter_cons,decide_eq_false h,
          Bool.false_eq_true,↓reduceIte,a] at *
        omega
  unfold columnMass separate
  omega

/-- Data carried by the suffix after the first prime of a child of
length in [H,2H) is removed. -/
structure Core (n H y : Nat) : Prop where
  pos : 0 < y
  bare : Bare n y
  gap : ∀ q, 1 < q → q ∣ y → H < q ∧ n < y*q*q ∧ n < y*q*(2*H)

theorem of_child (a : Child n (y*p)) (big : 1 < p)
    (least : ∀ q, 1 < q → q ∣ y → p ≤ q)
    (lo : H ≤ n/(y*p)) (hi : n/(y*p) < 2*H) : Core n H y := by
  have py := Nat.pos_of_mul_pos_right a.1.pos
  have lt : n/(y*p) < p := by
    apply Nat.lt_of_not_ge
    intro e
    have := (a.1.rough p (by omega) e).symm.eq_one_of_dvd (Nat.dvd_mul_left _ _)
    omega
  refine ⟨py,?_,?_⟩
  · intro t ht dv
    have v := mem_children.mp ht
    have le := a.2.2 t v.1 v.2.1 (Nat.dvd_trans dv (Nat.dvd_mul_right _ _))
    exact Nat.not_lt_of_ge (Nat.le_trans le (Nat.le_of_dvd py dv))
      (by simpa using Nat.mul_lt_mul_of_pos_left big py)
  intro q q1 qy
  have pq := least q q1 qy
  have bd (b : Nat) (hb : n/(y*p) < b) : n < y*q*b := by
    rw [Nat.mul_comm (y*q)]
    exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul a.1.pos).mp hb)
      (Nat.mul_le_mul_left b (Nat.mul_le_mul_left y pq))
  exact ⟨by omega,bd q (by omega),bd _ hi⟩

/-- If the least factor of b exceeds H, it has to fit below the
smaller threshold. This applies to every divisor b of i. -/
structure Replacement (n H k y i : Nat) : Prop where
  pos : 0 < i
  size : k*(y*i) ≤ n
  dense : DenseDivisors k i
  cut : ∀ b, 1 < b → b ∣ i → ∃ q, 1 < q ∧ q ∣ b ∧ (q ≤ H ∨ y*b*q*(2*H) ≤ n)

theorem replace (a : Core n H y) (r : Replacement n H k y i) (pk : 0 < k) :
    y*i ∈ copies n k := by
  refine Density.mem.mpr ⟨Nat.mul_pos a.pos r.pos,(Nat.le_div_iff_mul_le pk).mpr
    (by rw [Nat.mul_comm]; exact r.size),?_⟩
  intro t ht dv
  obtain ⟨u,v,uy,vi,rfl⟩ := Nat.dvd_mul.mp dv
  have c := mem_children.mp ht
  by_cases e : 1 < v
  · apply r.dense v e vi
    intro j pj bd
    apply (Nat.coprime_mul_iff_left.mp (c.1.rough j pj ?_)).2
    apply (Nat.le_div_iff_mul_le c.1.pos).mpr
    calc
      j*(u*v) = u*(v*j) := by ac_rfl
      _ ≤ y*(k*i) := Nat.mul_le_mul (Nat.le_of_dvd a.pos uy) bd
      _ = k*(y*i) := by ac_rfl
      _ ≤ n := r.size
  · have := Nat.pos_of_dvd_of_pos vi r.pos
    rw [show v = 1 by omega,Nat.mul_one] at ht
    exact a.bare u ht uy

private theorem left_dvd (a : Core n H y) (s : Replacement n H k z j)
    (le : y ≤ z) (eq : y*i = z*j) : y ∣ z := by
  have co : Nat.Coprime y j := by
    apply Nat.gcd_eq_one_iff.mpr
    intro b by' bj
    have pb := Nat.pos_of_dvd_of_pos bj s.pos
    apply Classical.byContradiction
    intro ne
    apply s.dense b (by omega) bj
    intro r pr br
    apply Nat.gcd_eq_one_iff.mpr
    intro q qb qr
    have pq := Nat.pos_of_dvd_of_pos qr pr
    apply Classical.byContradiction
    intro no
    apply Nat.not_lt_of_ge _ (a.gap q (by omega) (Nat.dvd_trans qb by')).2.1
    calc
      y*q*q ≤ z*b*r := Nat.mul_le_mul (Nat.mul_le_mul le (Nat.le_of_dvd pb qb)) (Nat.le_of_dvd pr qr)
      _ = z*(b*r) := Nat.mul_assoc ..
      _ ≤ z*(k*j) := Nat.mul_le_mul_left _ br
      _ = k*(z*j) := by ac_rfl
      _ ≤ n := s.size
  exact co.dvd_of_dvd_mul_right ⟨i,eq.symm⟩

private theorem ordered (a : Core n H y) (b : Core n H z)
    (r : Replacement n H k y i) (s : Replacement n H k z j)
    (le : y ≤ z) (eq : y*i = z*j) : y = z := by
  obtain ⟨d,rfl⟩ := left_dvd a s le eq
  have pd := Nat.pos_of_mul_pos_left b.pos
  by_cases sm : d = 1
  · simp [sm]
  have dv : d ∣ i := ⟨j,Nat.eq_of_mul_eq_mul_left a.pos
    (by rw [← Nat.mul_assoc]; exact eq)⟩
  obtain ⟨q,hq,qd,h⟩ := r.cut d (by omega) dv
  have g := b.gap q hq (Nat.dvd_trans qd (Nat.dvd_mul_left _ _))
  omega

theorem recover (a : Core n H y) (b : Core n H z)
    (r : Replacement n H k y i) (s : Replacement n H k z j)
    (eq : y*i = z*j) : y = z ∧ i = j := by
  have e : y = z := by
    rcases Nat.le_total y z with le|le
    · exact ordered a b r s le eq
    · exact (ordered b a s r le eq.symm).symm
  subst z
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left a.pos eq⟩

theorem pack {Y : List Nat} {I : Nat → List Nat} (pk : 0 < k) (nd : Y.Nodup)
    (cores : ∀ y ∈ Y, Core n H y) (distinct : ∀ y ∈ Y, (I y).Nodup)
    (ok : ∀ y ∈ Y, ∀ i ∈ I y, Replacement n H k y i) :
    Half.sum Y (fun y => (I y).length) ≤ (copies n k).length := by
  let F (y : Nat) := (I y).map (y * ·)
  have sub : Y.flatMap F ⊆ copies n k := by
    intro x hx
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact replace (cores y hy) (ok y hy i hi) pk
  have dn : (Y.flatMap F).Nodup := by
    rw [List.Nodup,List.pairwise_flatMap]
    constructor
    · intro y hy
      unfold F
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun ne e => ne (Nat.eq_of_mul_eq_mul_left
        (cores y hy).pos e)) (distinct y hy)
    · refine List.Pairwise.imp_of_mem ?_ nd
      rintro y z hy hz ne _ hx _ hu rfl
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,e⟩ := List.mem_map.mp hu
      exact ne (recover (cores y hy) (cores z hz) (ok y hy i hi) (ok z hz j hj) e.symm).1
  simpa only [List.length_flatMap,F,List.length_map,Half.sum] using dn.length_le_of_subset sub

end
end Erdos1206.PrefixTree.Compression
