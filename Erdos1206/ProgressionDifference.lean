import Erdos1206.ProgressionRays

/-!
For fixed n and a fixed rational (x−y)/m the possible J satisfy
one inhomogeneous Pell equation. This counts across all denominators m
including unreduced representations of that ratio.
-/
namespace Erdos1206.ProgressionDifference
open ProgressionRays

variable {N W n J e v L x y m K T : Nat}

def cost (n e v L : Nat) := (3*L)*n^4*(3*e^2+4*n^2*v^2)

/-- The signed quantity is 3(2n²vy/m − Je). -/
private theorem complete (hm : 0 < m) (hl : e^2 = L+4*n^2*v^2)
    (he : v*x = v*y+e*m)
    (hc : 3*J*x^2 = 3*(J+2*n^2)*y^2+(8*n^4+12*J*n^2+6*J^2)*m^2) :
    ∃ z, (3*L*(J+n^2))^2 = L*z^2 + cost n e v L ∧
      (6*n^2*v*y = 3*J*e*m+z*m ∨ 6*n^2*v*y+z*m = 3*J*e*m) := by
  obtain ⟨r,hr⟩ : ∃ r, 6*n^2*v*y = 3*J*e*m+r ∨ 6*n^2*v*y+r = 3*J*e*m := by
    rcases Nat.le_total (3*J*e*m) (6*n^2*v*y) with h|h
    · exact ⟨_,Or.inl (Nat.add_sub_cancel' h).symm⟩
    · exact ⟨_,Or.inr (Nat.add_sub_cancel' h)⟩
  have hsq : r^2+2*(6*n^2*v*y)*(3*J*e*m) = (6*n^2*v*y)^2+(3*J*e*m)^2 := by
    rcases hr with h|h
    · rw [h]; grind
    · rw [← h]; grind
  have h2 : 3*J*(v*y+e*m)^2 = v^2*(3*(J+2*n^2)*y^2+(8*n^4+12*J*n^2+6*J^2)*m^2) := by
    rw [← he,← hc,Nat.mul_pow]
    clear he hc hr hsq hl hm
    grind
  have h3 : 6*n^2*v^2*y^2+(8*n^4+12*J*n^2+6*J^2)*m^2*v^2 =
      6*J*v*y*e*m+3*J*e^2*m^2 := by
    clear he hc hr hsq hl hm
    grind
  have h4 : r^2+3*n^4*(3*e^2+4*n^2*v^2)*m^2 = 9*L*(J+n^2)^2*m^2 := by
    have ht := congrArg (6*n^2 * ·) h3
    have hu := congrArg (3*(J+n^2)^2*m^2 * ·) hl
    clear he hc hr hm h2 h3
    grind
  have hd : m^2 ∣ r^2 := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left (m^2) (3*n^4*(3*e^2+4*n^2*v^2)))).mpr
    rw [h4]
    exact Nat.dvd_mul_left _ _
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  refine ⟨z,?_,by rw [Nat.mul_comm z,← hz]; exact hr⟩
  have : z^2+3*n^4*(3*e^2+4*n^2*v^2) = 9*L*(J+n^2)^2 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := 2) hm)
    rw [hz] at h4
    clear he hc hr hm h2 h3 hl hsq hz hd
    grind
  have hs := congrArg (3*L * ·) this
  clear he hc hr hm h2 h3 hl hsq hz hd h4 this
  unfold cost
  grind

/-- All entries yielding one sign of the recovered Pell coordinate
are on a single ray. -/
private theorem signs {z : Nat} (hn : 0 < n) (hv : 0 < v) (hj : 0 < J) :
    Count (fun i => On N W n J i ∧
      (6*n^2*v*(coord i).y = 3*J*e*i.1+z*i.1 ∨
       6*n^2*v*(coord i).y+z*i.1 = 3*J*e*i.1)) 2 := by
  have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) (Nat.pow_pos (n := 2) hn)) hv
  have a : Count (fun i => On N W n J i ∧
      6*n^2*v*(coord i).y = 3*J*e*i.1+z*i.1) 1 := by
    apply Count.single
    intro i hi j hj'
    apply hi.1.ray_unique hj'.1 hn hj
    change (coord i).y*j.1 = (coord j).y*i.1
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← Nat.mul_assoc,← Nat.mul_assoc,hi.2,hj'.2]
    grind
  have b : Count (fun i => On N W n J i ∧
      6*n^2*v*(coord i).y+z*i.1 = 3*J*e*i.1) 1 := by
    apply Count.single
    intro i hi j hj'
    apply hi.1.ray_unique hj'.1 hn hj
    change (coord i).y*j.1 = (coord j).y*i.1
    apply Nat.eq_of_mul_eq_mul_left hp
    have := congrArg (· * j.1) hi.2
    have := congrArg (· * i.1) hj'.2
    grind
  exact (a.union b).mono fun _ h => h.2.imp (fun t => ⟨h.1,t⟩) (fun t => ⟨h.1,t⟩)

/-- One Pell bound for the entire rational direction e/v. The ratio
need not be in lowest terms. Only the upper bound K for J enters. -/
theorem count (hn : 0 < n) (hv : 0 < v) (hp : 0 < L)
    (hl : e^2 = L+4*n^2*v^2) (ht : FewDivisors ((3*L*(K+n^2))^2) T) :
    Count (fun i => ∃ J, (0 < J ∧ J ≤ K) ∧ On N W n J i ∧
      v*(coord i).x = v*(coord i).y+e*i.1) (2*T^3) := by
  let B := (3*L*(K+n^2))^2
  have hp' := Nat.mul_pos (show 0 < 3 by decide) hp
  have hc : 0 < cost n e v L := Nat.mul_pos (Nat.mul_pos hp' (Nat.pow_pos hn))
    (Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hn)) (Nat.pow_pos hv)))
  have lift {J : Nat} (i : Entry) (h : On N W n J i)
      (he : v*(coord i).x = v*(coord i).y+e*i.1) :=
    complete h.pos hl he (h.eqn (g := 1) (q := J) (p := J+2*n^2)
      (C := 8*n^4+12*J*n^2+6*J^2) (by decide) (Nat.one_mul _) (Nat.one_mul _) (Nat.one_mul _))
  have bound {J : Nat} (h : J ≤ K) : (3*L*(J+n^2))^2 ≤ B :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)) _
  by_cases hb : cost n e v L ≤ B
  case neg =>
    apply Count.empty
    rintro i ⟨J,hj,h,he⟩
    obtain ⟨z,hz,_⟩ := lift i h he
    have := bound hj.2
    omega
  rw [show 2*T^3 = T*(T*T)*2 by grind]
  apply (Conic.count ht hc hb L hp).index (fun p i => ∃ J, 0 < J ∧ p.1 = 3*L*(J+n^2) ∧
    On N W n J i ∧ (6*n^2*v*(coord i).y = 3*J*e*i.1+p.2*i.1 ∨
       6*n^2*v*(coord i).y+p.2*i.1 = 3*J*e*i.1))
  · rintro i ⟨J,hj,h,he⟩
    obtain ⟨z,hz,hs⟩ := lift i h he
    exact ⟨(_,z),⟨hz,bound hj.2⟩,J,hj.1,rfl,h,hs⟩
  intro p _
  by_cases hh : ∃ J, 0 < J ∧ p.1 = 3*L*(J+n^2)
  · obtain ⟨J,hj,hp⟩ := hh
    apply (signs (N := N) (W := W) (e := e) (z := p.2) hn hv hj).mono
    rintro i ⟨_,j,_,hj',h⟩
    have := Nat.eq_of_mul_eq_mul_left hp' (hp.symm.trans hj')
    rwa [show J = j by omega]
  exact Count.empty fun _ h => by obtain ⟨_,j,a,b,_⟩ := h; exact hh ⟨j,a,b⟩

/-- The order d < b forces the Pell discriminant to be positive.
This version needs no hypotheses on e. -/
theorem count_ratio (hn : 0 < n) (hv : 0 < v)
    (ht : FewDivisors ((3*e^2*(K+n^2))^2) T) :
    Count (fun i => ∃ J, (0 < J ∧ J ≤ K) ∧ On N W n J i ∧
      v*(coord i).x = v*(coord i).y+e*i.1) (2*T^3) := by
  by_cases h : 2*n*v < e
  · have hs := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [Nat.mul_pow,Nat.mul_pow,show 2^2 = 4 by decide] at hs
    obtain ⟨L,hL⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hs)
    have h' : L ≤ e^2 := by omega
    apply count hn hv (show 0 < L by omega) (by omega)
    exact fun a ha hb => ht a ha (Nat.le_trans hb (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h')) 2))
  apply Count.empty
  rintro i ⟨J,_,hi,he⟩
  have hh : i.1*((coord i).y+2*n*i.1) < i.1*(coord i).x := by
    have hg := hi.good
    unfold Collisions.Good at hg
    rw [Nat.mul_add,← hi.diffs.1,← hi.diffs.2,
      show i.1*(2*n*i.1) = 2*i.1^2*n by grind]
    have := hi.label.gap
    omega
  have h1 := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left hh) hv
  have h2 := Nat.mul_le_mul_right i.1 (Nat.le_of_not_gt h)
  grind

end Erdos1206.ProgressionDifference
