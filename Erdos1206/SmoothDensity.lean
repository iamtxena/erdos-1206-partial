import Erdos1206.TicketMass

/-!
A uniform positive lower bound for integers with small prime factors.
For Z = 2^m and Y = Z^16, tickets d in (Z,Y] retain at least
m X incidences up to any X ≥ Y. Each such d lets us descend one
power of Z in counting the smooth cofactors. No prime estimates are needed.
-/
namespace Erdos1206.LogTickets
open DivisorSampling Density Sieve

def SmallFactors (Y x : Nat) := ∀ p, Prime p → p ∣ x → p ≤ Y

variable {N X Y Z m j d : Nat} {D : List Nat}

theorem weight_upper (hx : X ≤ N) (hm : X ≤ 2^m) :
    weight X (tickets 1 N N) ≤ X*(m*2) := by
  rw [← total X (pos _ _ _)]
  have hh (t) (ht : t ∈ List.range' 1 X) : hits (tickets 1 N N) t ≤ m*2 := by
    obtain ⟨hl,hu⟩ := List.mem_range'_1.mp ht
    exact upper hl (by omega) (by omega) (by omega)
  simpa only [List.length_range'] using mass_upper hh

private theorem half_lower (hm : 0 < m) (hy : Y = 2^(16*m)) (hn : Y ≤ N) :
    7*m*Y ≤ weight Y (tickets 1 N N) := by
  let z := 2^(16*m-1)
  have he : Y = z+z := by
    rw [hy,show 16*m = 16*m-1+1 by omega,Nat.pow_succ]
    unfold z
    omega
  have hh (x) (hx : x ∈ List.range' (1+1*z) z) :
      14*m ≤ hits (tickets 1 N N) x := by
    obtain ⟨h1,h2⟩ := List.mem_range'_1.mp hx
    have hu : 2^(14*m) ≤ x := Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (show 14*m ≤ 16*m-1 by omega)) (by change z ≤ x; omega)
    simpa using lower (B := 1) (L := N) (Y := N) (by omega : 0 < x) (by omega) (by omega) hu
  have h := mass_lower hh
  rw [List.length_range'] at h
  rw [← total _ (pos _ _ _),he,← List.range'_append]
  unfold mass at *
  rw [List.map_append,List.sum_append]
  rw [show 7*m*(z+z) = z*(14*m) by grind]
  omega

/-- Enough scaling factors of moderate size. Repeated tickets count with
multiplicity, on both sides of the subsequent double count. -/
theorem band (hm : 0 < m) (hz : Z = 2^m) (hy : Y = 2^(16*m))
    (hxy : Y ≤ X) (hn : X ≤ N) :
    ∃ D : List Nat, (∀ d ∈ D, Z < d ∧ d ≤ Y) ∧ m*X ≤ weight X D ∧
      ∀ x, 0 < x → x ≤ X → hits D x ≤ hits (tickets 1 N N) x := by
  let W := (tickets 1 N N).filter (fun d => decide (d ≤ Y))
  let D := W.filter (fun d => decide (Z < d))
  let U := W.filter (fun d => decide (d ≤ Z))
  have pz : 0 < Z := hz ▸ Nat.two_pow_pos _
  have py : 0 < Y := hy ▸ Nat.two_pow_pos _
  have zy : Z ≤ Y := by rw [hz,hy]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw (d) (hd : d ∈ W) : d ≤ Y := of_decide_eq_true (List.mem_filter.mp hd).2
  have hU (d) (hd : d ∈ U) : d ≤ Z := of_decide_eq_true (List.mem_filter.mp hd).2
  have le : weight Z U ≤ Z*(m*2) := by
    have eq : U = (tickets 1 N N).filter (fun d => decide (d ≤ Z)) := by
      unfold U W
      rw [List.filter_filter]
      congr 1
      funext d
      rw [Bool.eq_iff_iff,Bool.and_eq_true]
      simp only [decide_eq_true_eq]
      omega
    rw [eq,truncate_weight]
    exact weight_upper (by omega) (by omega)
  have sm : weight Y U ≤ 4*m*Y := by
    apply Nat.le_of_mul_le_mul_left _ pz
    refine Nat.le_trans (rescale hU Y) (Nat.le_trans (Nat.mul_le_mul_left _ le) ?_)
    exact Nat.le_of_eq (by grind)
  have big : 3*m*Y ≤ weight Y D := by
    have h : weight Y U + weight Y D = weight Y W := split_weight _ _ _
    have ht : weight Y W = weight Y (tickets 1 N N) := truncate_weight _ _
    have hl := half_lower hm hy (Nat.le_trans hxy hn)
    rw [Nat.mul_assoc] at sm hl ⊢
    omega
  have mx : m*X ≤ weight X D := by
    have hh := rescale (D := D) (Y := X)
      (fun d hd => Nat.le_trans (hw d (List.mem_filter.mp hd).1) hxy) Y
    have ll := Nat.le_trans (Nat.mul_le_mul_left X big) hh
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) py)
    refine Nat.le_trans ?_ ll
    rw [show 2*Y*(m*X) = 2*(X*(m*Y)) by grind, show X*(3*m*Y) = 3*(X*(m*Y)) by grind]
    omega
  refine ⟨D,fun d hd => ⟨of_decide_eq_true (List.mem_filter.mp hd).2,
    hw d (List.mem_filter.mp hd).1⟩,mx,fun x _ _ => ?_⟩
  have hs : D.Sublist (tickets 1 N N) := List.Sublist.trans List.filter_sublist List.filter_sublist
  exact (hs.filter _).length_le

theorem small_mul {x : Nat} (hd : 0 < d) (hle : d ≤ Y) (hx : SmallFactors Y x) :
    SmallFactors Y (d*x) := by
  intro p hp h
  exact (hp.split h).elim (fun h => Nat.le_trans (Nat.le_of_dvd hd h) hle) (hx p hp)

private theorem scale_small (X : Nat) (hd : 0 < d) (hle : d ≤ Y) :
    (points (SmallFactors Y) (X/d)).length ≤
      (DivisorSampling.multiples (points (SmallFactors Y) X) d).length := by
  let V := points (SmallFactors Y) (X/d)
  have nd : (V.map (d * ·)).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at he
    exact List.pairwise_iff_getElem.mp (Density.nodup _ _) i j hi hj hij
      (Nat.eq_of_mul_eq_mul_left hd he)
  have hs : V.map (d * ·) ⊆ DivisorSampling.multiples (points (SmallFactors Y) X) d := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1,h2,h3⟩ := Density.mem.mp hx
    have hu := (Nat.le_div_iff_mul_le hd).mp h2
    rw [Nat.mul_comm] at hu
    exact List.mem_filter.mpr ⟨Density.mem.mpr ⟨Nat.mul_pos hd h1,hu,small_mul hd hle h3⟩,
      decide_eq_true (Nat.dvd_mul_right _ _)⟩
  simpa only [List.length_map] using nd.length_le_of_subset hs

private theorem step {C : Nat} (h : ∀ d ∈ D, 0 < d ∧ d ≤ Y)
    (ih : ∀ d ∈ D, X/d ≤ C*(points (SmallFactors Y) (X/d)).length) :
    weight X D ≤ C*mass (points (SmallFactors Y) X) D := by
  induction D with
  | nil => exact Nat.zero_le _
  | cons d D ind =>
    obtain ⟨hd,hle⟩ := h d (.head _)
    have hh := Nat.le_trans (ih d (.head _)) (Nat.mul_le_mul_left _ (scale_small X hd hle))
    rw [cons_mass,Nat.mul_add]
    exact Nat.add_le_add hh (ind (fun t ht => h _ (List.mem_cons_of_mem _ ht))
      (fun t ht => ih _ (List.mem_cons_of_mem _ ht)))

theorem density (hm : 0 < m) (hz : Z = 2^m) (hy : Y = 2^(16*m))
    (hx : X ≤ Z^j) :
    X ≤ (2*j)^j * (points (SmallFactors Y) X).length := by
  induction j generalizing X with
  | zero =>
    rw [Nat.pow_zero] at hx
    have h : List.range' 1 X ⊆ points (SmallFactors Y) X := by
      intro x hx'
      obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hx'
      have py : 1 ≤ Y := hy ▸ Nat.one_le_two_pow
      exact Density.mem.mpr ⟨hl,by omega,fun _ _ hd => Nat.le_trans (Nat.le_of_dvd hl hd) (by omega)⟩
    simpa using List.Nodup.length_le_of_subset List.nodup_range' h
  | succ j ih =>
    by_cases h : X ≤ Y
    · have sub : List.range' 1 X ⊆ points (SmallFactors Y) X := by
        intro x hx'
        obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hx'
        exact Density.mem.mpr ⟨hl,by omega,fun _ _ hd => Nat.le_trans (Nat.le_of_dvd hl hd) (by omega)⟩
      have hh := List.Nodup.length_le_of_subset List.nodup_range' sub
      rw [List.length_range'] at hh
      exact Nat.le_trans hh (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    obtain ⟨D,hd,lo,hi⟩ := band (N := X) hm hz hy (Nat.le_of_not_ge h) (Nat.le_refl _)
    have hs (d) (hh : d ∈ D) : X/d ≤ (2*j)^j * (points (SmallFactors Y) (X/d)).length := by
      apply ih
      apply Nat.le_of_mul_le_mul_right _ (show 0 < d by have := (hd d hh).1; omega)
      rw [Nat.pow_succ] at hx
      exact Nat.le_trans (Nat.div_mul_le_self X d)
        (Nat.le_trans hx (Nat.mul_le_mul_left _ (Nat.le_of_lt (hd d hh).1)))
    have hh (x) (ht : x ∈ points (SmallFactors Y) X) : hits D x ≤ m*(j+1)*2 := by
      obtain ⟨hl,hu,_⟩ := Density.mem.mp ht
      refine Nat.le_trans (hi x hl hu) (upper hl hu hu ?_)
      rw [Nat.pow_mul,← hz]
      omega
    have bd := step (fun d hh => ⟨by have := (hd d hh).1; omega,(hd d hh).2⟩) hs
    have endbd := Nat.le_trans lo (Nat.le_trans bd
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2*j ≤ 2*(j+1)) j) (mass_upper hh)))
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [Nat.pow_succ]
    exact Nat.le_trans endbd (Nat.le_of_eq (by grind))

end Erdos1206.LogTickets

namespace Erdos1206.LogTickets
open Density

theorem size {r N : Nat} (hr : 0 < r) (hn : 2^(16*r) ≤ N) :
    N ≤ (2*(32*r))^(32*r) * (points (fun x => ∀ p, Sieve.Prime p → p ∣ x → p^r ≤ N) N).length := by
  let m := N.log2/(16*r)
  have hp : N ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn)
  have h : 16*r ≤ N.log2 := (Nat.le_log2 hp).mpr hn
  have hm : 0 < m := (Nat.le_div_iff_mul_le (by omega : 0 < 16*r)).mpr (by omega)
  have hl : 16*m*r ≤ N.log2 := by
    have hu : 16*r*m ≤ N.log2 := Nat.mul_div_le _ _
    rwa [show 16*m*r = 16*r*m by grind]
  have hu : N.log2+1 ≤ m*(32*r) := by
    have ht : N.log2 < 16*r*(m+1) := Nat.lt_mul_div_succ _ (by omega)
    have ht' := Nat.mul_le_mul_left (16*r) (show m+1 ≤ m+m by omega)
    rw [show m*(32*r) = 16*r*(m+m) by grind]
    omega
  have hx : N ≤ (2^m)^(32*r) := by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) hu)
  refine Nat.le_trans (density hm rfl rfl hx)
    (Nat.mul_le_mul_left _ ((Density.nodup _ _).length_le_of_subset ?_))
  intro x hx'
  obtain ⟨hlx,hux,hs⟩ := Density.mem.mp hx'
  refine Density.mem.mpr ⟨hlx,hux,fun p hpr hd => ?_⟩
  have hb := Nat.pow_le_pow_left (hs p hpr hd) r
  rw [← Nat.pow_mul] at hb
  exact Nat.le_trans hb (Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) (Nat.log2_self_le hp))

end Erdos1206.LogTickets
