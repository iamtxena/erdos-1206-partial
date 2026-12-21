import Erdos1206.CubeFactors

/-! No nonconstant three-term arithmetic progression of integer cubes
with nonzero middle term. A descent in the absolute middle root covers
signed outer roots, which need not both stay positive. -/
namespace Erdos1206.CubeProgression
open CubeFactors

variable {a b c u v x y z : Int}

private theorem of_triple (cp : Cop x y) (odd : ¬ (2:Int) ∣ x+y)
    (e : x*(x-y)*(x+y) = z^3) :
    ∃ a b c : Int, x-y = a^3 ∧ x+y = b^3 ∧ x = c^3 := by
  have cl : Cop x (x-y) := Cop.mk fun _ hx h =>
    cp.one hx (by rw [show y = x-(x-y) by omega]; exact Int.dvd_sub hx h)
  have cr : Cop x (x+y) := Cop.mk fun _ hx h =>
    cp.one hx (by rw [show y = x+y-x by omega]; exact Int.dvd_sub h hx)
  have cs : Cop (x+y) (x-y) := by
    apply Cop.mk
    intro n ha hb
    have d := Int.dvd_add ha hb
    rw [show (x+y)+(x-y) = 2*x by omega] at d
    have h := (Cop.two odd).dvd ha
    exact cr.one (h.cancel d) ha
  obtain ⟨i,hi⟩ := cube (c := z) (by rw [← e]; grind) (cl.symm.mul cs.symm)
  obtain ⟨j,hj⟩ := cube (c := z) (by rw [← e]; grind) (cr.symm.mul cs)
  obtain ⟨k,hk⟩ := cube (c := z) (by rw [← e]; grind) (cl.mul cr)
  exact ⟨i,j,k,hi,hj,hk⟩

private def Bad (h : Nat) := ∃ a b c : Int, c.natAbs = h ∧ c ≠ 0 ∧
  a ≠ b ∧ a^3+b^3 = 2*c^3

private theorem scale_down (ne : a ≠ b) (nz : c ≠ 0)
    (eq : a^3+b^3 = 2*c^3) (least : ∀ h, Bad h → c.natAbs ≤ h)
    {g : Nat} (ha : (g:Int) ∣ a) (hb : (g:Int) ∣ b) (hc : (g:Int) ∣ c) : g = 1 := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨t,rfl⟩ := hb
  obtain ⟨r,rfl⟩ := hc
  have hg : (g:Int) ≠ 0 := by intro h; rw [h] at nz; simp at nz
  have hr : r ≠ 0 := by intro h; rw [h] at nz; simp at nz
  have st : s ≠ t := fun h => ne (by rw [h])
  have he : s^3+t^3 = 2*r^3 :=
    Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m := 3) hg) (by grind)
  have h := least _ ⟨s,t,r,rfl,hr,st,he⟩
  rw [Int.natAbs_mul,Int.natAbs_natCast] at h
  have := Nat.le_of_mul_le_mul_right (show g*r.natAbs ≤ 1*r.natAbs by omega)
    (Int.natAbs_pos.mpr hr)
  omega

private theorem primitive (ne : u-v ≠ u+v) (nz : c ≠ 0)
    (e : u*(u^2+3*v^2) = c^3) (least : ∀ h, Bad h → c.natAbs ≤ h) :
    Cop u v ∧ ¬ (2:Int) ∣ u+v := by
  have eq : (u-v)^3+(u+v)^3 = 2*c^3 := by grind
  constructor
  · apply Cop.mk
    intro g hu hv
    apply scale_down ne nz eq least (Int.dvd_sub hu hv) (Int.dvd_add hu hv)
    rw [Int.ofNat_dvd_left]
    apply cube_dvd
    rw [← Int.natAbs_pow,← Int.ofNat_dvd_left,← e]
    obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    exact ⟨s*(s^2+3*t^2),by rw [hs,ht]; push_cast; grind⟩
  · intro hb
    have ha : (2:Int) ∣ u-v := by omega
    have hc : (2:Int) ∣ c := by
      apply Classical.byContradiction
      intro ht
      have ht' : (2:Int) ∣ c^3 := by
        obtain ⟨s,hs⟩ := ha
        obtain ⟨t,ht⟩ := hb
        rw [hs,ht] at eq
        exact ⟨2*(s^3+t^3),by grind⟩
      rw [show c^3 = c*c*c by grind] at ht'
      exact ht ((Cop.two ht).symm.sq.cancel (by rw [show c^2=c*c by grind]; exact ht'))
    have := scale_down ne nz eq least (g := 2) ha hb hc
    contradiction

private theorem small_middle (h : x = z^3) (hx : x^2 ≤ c.natAbs) (hc : 1 < c.natAbs) :
    z.natAbs < c.natAbs := by
  apply Nat.lt_of_not_ge
  intro he
  have ha := Nat.pow_le_pow_right (show 0 < z.natAbs by omega) (show 1 ≤ 3 by decide)
  rw [Nat.pow_one,← Int.natAbs_pow,← h] at ha
  have ht := Nat.mul_lt_mul_of_pos_right hc (show 0 < c.natAbs by omega)
  have hh := Nat.pow_le_pow_left (Nat.le_trans he ha) 2
  rw [← Int.natAbs_pow x] at hh
  have := Int.sq_nonneg x
  rw [Nat.pow_succ,Nat.pow_one] at hh
  omega

private theorem smaller (cp : Cop x y) (odd : ¬ (2:Int) ∣ x+y)
    (e : x*(x-y)*(x+y) = z^3) (nx : x ≠ 0) (ny : y ≠ 0)
    (hx : x^2 ≤ c.natAbs) (hc : 1 < c.natAbs) (least : ∀ h, Bad h → c.natAbs ≤ h) : False := by
  obtain ⟨i,j,k,hi,hj,hk⟩ := of_triple cp odd e
  have nk : k ≠ 0 := by intro h; rw [h] at hk; simp [hk] at nx
  have ne : i ≠ j := by intro h; rw [h] at hi; omega
  have eq : i^3+j^3 = 2*k^3 := by rw [← hi,← hj,← hk]; omega
  exact Nat.not_lt_of_ge (least _ ⟨i,j,k,rfl,nk,ne,eq⟩) (small_middle hk hx hc)

private theorem extract (cp : Cop a b) (odd : ¬ (2:Int) ∣ a+b) (un : ¬ (3:Int) ∣ a)
    (nb : b ≠ 0) (nc : c ≠ 0) (dvd : a^2+3*b^2 ∣ c^3) (cubeNorm : ∃ s : Int, a^2+3*b^2 = s^3) :
    ∃ i j : Int, a = i*(i-3*j)*(i+3*j) ∧ b = 3*j*(i-j)*(i+j) ∧
      Cop i j ∧ ¬ (2:Int) ∣ i+j ∧ ¬ (3:Int) ∣ i ∧ i ≠ 0 ∧ j ≠ 0 ∧
      i^2 ≤ c.natAbs ∧ j^2 ≤ c.natAbs ∧ 1 < c.natAbs := by
  obtain ⟨s,hs⟩ := cubeNorm
  obtain ⟨i,j,hi,hj,he⟩ := representation cp odd un hs
  have ia : i ∣ a := ⟨(i-3*j)*(i+3*j),by grind⟩
  have jb : j ∣ b := ⟨3*(i-j)*(i+j),by grind⟩
  have cij := (cp.dvd ia).symm.dvd jb
  have ni : ¬ (3:Int) ∣ i := fun h => un (Int.dvd_trans h ia)
  have nz : i ≠ 0 := by intro h; rw [h] at ni; simp at ni
  have nj : j ≠ 0 := by intro h; rw [h] at hj; simp [hj] at nb
  have op : ¬ (2:Int) ∣ i+j := by
    intro hd
    have hl : (2:Int) ∣ a := by
      rw [hi]; exact Int.dvd_mul_of_dvd_right (show (2:Int) ∣ i+3*j by omega)
    have hr : (2:Int) ∣ b := by rw [hj]; exact Int.dvd_mul_of_dvd_right hd
    exact odd (Int.dvd_add hl hr)
  rw [hs,← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_pow] at dvd
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nc) (cube_dvd dvd)
  have := Int.sq_nonneg i
  have := Int.sq_nonneg j
  have hp := Int.pow_ne_zero (m := 2) nj
  exact ⟨i,j,hi,hj,cij.symm,op,ni,nz,nj,by omega,by omega,by omega⟩

private theorem descend (ne : u-v ≠ u+v) (nz : c ≠ 0)
    (e : u*(u^2+3*v^2) = c^3) (least : ∀ h, Bad h → c.natAbs ≤ h) : False := by
  obtain ⟨cp,odd⟩ := primitive ne nz e least
  have nv : v ≠ 0 := by omega
  by_cases hu : (3:Int) ∣ u
  · -- The ramified case. First 3 divides c, then 9 divides u.
    have un : ¬ (3:Int) ∣ v := by
      intro hv; have := cp.one (n := 3) hu hv; contradiction
    have hc : (3:Int) ∣ c := by
      apply Classical.byContradiction
      intro h
      have hh := Int.dvd_mul_of_dvd_left (c := u^2+3*v^2) hu
      rw [e,Int.pow_succ] at hh
      exact h ((Cop.three h).symm.sq.cancel hh)
    obtain ⟨w,hw⟩ := hu
    obtain ⟨t,ht⟩ := hc
    rw [hw,ht] at e
    have h3 : w*(v^2+3*w^2) = 3*t^3 := by grind
    have hr : (3:Int) ∣ w := by
      apply (Cop.three un).symm.sq.cancel
      exact ⟨t^3-w^3,by grind⟩
    obtain ⟨r,hr⟩ := hr
    rw [hr] at h3
    have es : r*(v^2+3*w^2) = t^3 := by rw [hr]; grind
    have cw := cp.dvd (show w ∣ u from ⟨3,by grind⟩)
    have cr := cw.dvd (show r ∣ w from ⟨3,by grind⟩)
    have cn : Cop r (v^2+3*w^2) := by
      apply Cop.mk
      intro n hn he
      have hd : (n:Int) ∣ 3*w^2 := Int.dvd_trans hn ⟨9*w,by grind⟩
      have hh := Int.dvd_sub he hd
      rw [Int.add_sub_cancel] at hh
      exact cr.sq.one hn hh
    have nw : w ≠ 0 := by
      intro h; rw [h] at e
      have ht0 : (3*t)^3 = 0 := by grind
      exact Int.pow_ne_zero (show 3*t ≠ 0 by omega) ht0
    have dd : v^2+3*w^2 ∣ c^3 := ⟨27*r, by rw [ht]; grind⟩
    obtain ⟨i,j,hi,hj,co,op,_,ni,nj,_,le,lt⟩ := extract cw.symm (by omega) un nw nz dd
      (cube (c := t) (by rw [Int.mul_comm]; exact es) cn.symm)
    obtain ⟨z,hz⟩ := cube es cn
    exact smaller co.symm (by omega) (z := -z) (by grind) nj ni le lt least
  · have cn : Cop u (u^2+3*v^2) := by
      apply Cop.mk
      intro n hn he
      have hh := Int.dvd_sub he (show (n:Int) ∣ u^2 by
        rw [Int.pow_succ,Int.pow_one]; exact Int.dvd_mul_of_dvd_left hn)
      rw [show u^2+3*v^2-u^2 = 3*v^2 by omega] at hh
      exact ((Cop.three hu).mul cp.sq).one hn hh
    have dd : u^2+3*v^2 ∣ c^3 := by rw [← e]; exact Int.dvd_mul_left _ _
    obtain ⟨i,j,hi,hj,co,op,un,ni,nj,le,_,lt⟩ := extract cp odd hu nv nz dd
      (cube (c := c) (by rw [Int.mul_comm]; exact e) cn.symm)
    obtain ⟨z,hz⟩ := cube e cn
    exact smaller ((Cop.three un).mul co) (by omega) (z := z) (hi.symm.trans hz)
      ni (by omega) le lt least

private theorem parity (a : Int) : (2:Int) ∣ a^3-a := by
  rcases (show (2:Int) ∣ a ∨ (2:Int) ∣ a-1 by omega) with ⟨k,h⟩ | ⟨k,h⟩
  · exact ⟨4*k^3-k,by grind⟩
  · exact ⟨4*k^3+6*k^2+2*k,by grind⟩

/-- A nonzero middle cube admits no other two-term representation
of twice its value, even with arbitrary integer summands. -/
theorem signed (nc : c ≠ 0) (e : a^3+b^3 = 2*c^3) : a = c ∧ b = c := by
  suffices a = b by
    subst b
    have := injective a c (by omega)
    exact ⟨this,this⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨h,⟨a,b,c,rfl,nz,neq,eq⟩,least⟩ :=
    Divisors.least (P := Bad) ⟨_,a,b,c,rfl,nc,ne,e⟩
  have := parity a
  have := parity b
  obtain ⟨u,hu⟩ : (2:Int) ∣ a+b := by omega
  obtain ⟨v,hv⟩ : (2:Int) ∣ b-a := by omega
  rw [show a = u-v by omega,show b = u+v by omega] at eq
  exact descend (u := u) (v := v) (by omega) nz (by grind) least

theorem natural {a b c : Nat} (e : a^3+b^3 = c^3+c^3) : a = c ∧ b = c := by
  by_cases h : c = 0
  · simp [h] at e; omega
  have d : (a:Int)^3+(b:Int)^3 = 2*(c:Int)^3 := by
    rw [Int.two_mul]; exact_mod_cast e
  exact_mod_cast signed (by omega) d

end Erdos1206.CubeProgression

namespace Erdos1206.Collisions

theorem Good.strict {N : Nat} {q : Quad} (h : Good N q) : q.c < q.d := by
  obtain ⟨_,hac,hcd,_,_,he⟩ := h
  rcases Nat.eq_or_lt_of_le hcd with e|e
  · rw [← e] at he
    exact False.elim ((Nat.ne_of_lt hac) (CubeProgression.natural he).1)
  exact e

theorem Good.nodup {N : Nat} {q : Quad} (h : Good N q) :
    [q.a,q.b,q.c,q.d].Nodup := by
  have := h.strict
  unfold Good at h
  simp; omega

end Erdos1206.Collisions
