import Erdos1206.Exclusion
import Erdos1206.Representative
import Erdos1206.Binary

/-!
Exact normalization of the rotation construction. The small-prime
progressions specify both coordinates. The extra divisor h can be 1.
-/

namespace Erdos1206.Content
open Rotation Collisions Sieve

variable {a b c : Vec} {f : Data} {k L h l : Nat} {w : Quad}

def K (L : Nat) := 3*L

/-- Coordinates are in the scalar residue class t modulo K L. -/
def Scalar (L : Nat) (a : Vec) (t : Nat) :=
  a.1 % (K L*L) = t % (K L*L) ∧ K L*L ∣ a.2

structure Box (L : Nat) (a b c : Vec) : Prop where
  pos : 0 < L
  six : 6 ∣ L
  alpha : Scalar L a (1+L)
  beta : Scalar L b 1
  gamma : Scalar L c 1

/-- Local divisibility and exclusions. In the applications h is a
product of distinct large primes. No squarefreeness premise is needed. -/
structure Tests (L h : Nat) (f : Data) (c : Vec) : Prop where
  pos : 0 < h
  cop : Nat.gcd h L = 1
  y : h ∣ f.y
  cube : h ∣ f.p^3-f.q^3
  x : f.p*f.x % h = f.q^2*f.r % h
  lift : ∀ l, Prime l → l ∣ h → ¬ l*l ∣ f.y
  primitive : ∀ l, Prime l → ¬ l ∣ L → l ∣ c.1 → l ∣ c.2 → False
  avoid : ∀ l, Prime l → ¬ l ∣ L → ¬ l ∣ h → l ∣ f.y → l ∣ f.p^3-f.q^3 → False

private def Rel (m x y : Int) := x%m = y%m

namespace Rel
variable {m x y u v : Int}
private theorem add (hx : Rel m x y) (hu : Rel m u v) : Rel m (x+u) (y+v) := by
  unfold Rel at *
  rw [Int.add_emod,hx,hu,← Int.add_emod]
private theorem sub (hx : Rel m x y) (hu : Rel m u v) : Rel m (x-u) (y-v) := by
  unfold Rel at *
  rw [Int.sub_emod,hx,hu,← Int.sub_emod]
private theorem mul (hx : Rel m x y) (hu : Rel m u v) : Rel m (x*u) (y*v) := by
  unfold Rel at *
  rw [Int.mul_emod,hx,hu,← Int.mul_emod]
private theorem sq (hx : Rel m x y) : Rel m (x^2) (y^2) := by
  rw [show x^2 = x*x by grind, show y^2 = y*y by grind]
  exact hx.mul hx
private theorem self (x : Int) : Rel m x x := rfl
private theorem trans (hx : Rel m x y) (hy : Rel m y u) : Rel m x u :=
  Eq.trans hx hy
private theorem cast {x y m : Nat} : Rel m x y ↔ x%m = y%m := by
  simp only [Rel,← Int.natCast_emod,Int.natCast_inj]
end Rel

private def ScalarZ (m : Int) (z : Z) (t : Int) := Rel m z.1 t ∧ Rel m z.2 0

private theorem Scalar.conv {t : Nat} (e : Scalar L a t) :
    ScalarZ (↑(K L*L)) (lift a) t :=
  ⟨Rel.cast.mpr e.1,by simpa only [lift,Rel,Int.zero_emod] using
    Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr e.2)⟩

namespace ScalarZ
variable {m t u : Int} {z v : Z}
private theorem prod (hz : ScalarZ m z t) (hv : ScalarZ m v u) :
    ScalarZ m (mul z v) (t*u) := by
  have hx := (hz.1.mul hv.1).sub (((Rel.self 3).mul hz.2).mul hv.2)
  have hy := (hz.1.mul hv.2).add (hz.2.mul hv.1)
  simp only [Int.mul_zero,Int.zero_mul,Int.sub_zero,Int.add_zero] at hx hy
  exact ⟨hx,hy⟩
private theorem conj (hz : ScalarZ m z t) : ScalarZ m (bar z) t := by
  have hy := (Rel.self 0).sub hz.2
  simp only [Int.zero_sub,Int.neg_zero] at hy
  exact ⟨hz.1,hy⟩
private theorem nrm (hz : ScalarZ m z t) : Rel m (size z) (t^2) := by
  have h := hz.1.sq.add ((Rel.self 3).mul hz.2.sq)
  simpa only [size,show (0:Int)^2 = 0 by decide,Int.mul_zero,Int.add_zero] using h
end ScalarZ

private theorem snorm {t p : Nat} (e : Scalar L a t) (h : norm a = p) :
    Rel (↑(K L*L)) p ((t:Int)^2) := by
  rw [← h,show ((norm a : Nat) : Int) = size (lift a) by simp [size,lift,norm]]
  exact e.conv.nrm

private theorem cube_residue (d : 3 ∣ L) :
    Rel (↑(K L*L)) (((1+L : Nat) : Int)^2 * ↑(1+L : Nat) - 1) (K L) := by
  obtain ⟨i,rfl⟩ := d
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨1+i,?_⟩
  unfold K
  push_cast
  grind

/-- All four raw coordinates are K modulo KL. Also R is 1 there. -/
theorem residues (B : Box L a b c) (e : Factors f a b c) (F : Form f k w) :
    Narrow.Same (K L*L) (K L) (Narrow.dil k w) ∧ f.r%(K L*L) = 1%(K L*L) := by
  let m := ((K L*L : Nat) : Int)
  let t := ((1+L : Nat) : Int)
  have hp := snorm B.alpha e.na
  have hq : Rel m f.q 1 := by simpa [m] using snorm B.beta e.nb
  have hr : Rel m f.r 1 := by simpa [m] using snorm B.gamma e.nc
  have hh := (B.alpha.conv.prod B.beta.conv.conj).prod (B.gamma.conv.prod B.gamma.conv)
  rw [e.eq] at hh
  have hx : Rel m f.x t := by simpa [lift,m,t] using hh.1
  have hy : Rel m f.y 0 := hh.2
  have h0 : Rel m (t^2*t-1) (K L) :=
    cube_residue (Nat.dvd_trans (by decide : 3 ∣ 6) B.six)
  have h1 : Rel m ((t^2)^2-1*t) (K L) := by
    have H := h0.mul (Rel.self t)
    have hK : Rel m ((K L : Int)*t) (K L) := by
      unfold Rel m t
      rw [show (K L : Int)*↑(1+L : Nat) = ↑(K L)+↑(K L*L : Nat) by push_cast; grind]
      simp
    rw [show (t^2)^2-1*t = (t^2*t-1)*t by grind]
    exact H.trans hK
  have U : Rel m ((f.p:Int)*f.x-(f.q:Int)^2*f.r) (K L) := by
    have h := (hp.mul hx).sub (hq.sq.mul hr)
    simp only [Int.one_pow,Int.mul_one] at h
    exact h.trans h0
  have V := (hp.sq.mul hr).sub (hq.mul hx)
  rw [Int.mul_one] at V
  have V := V.trans h1
  have aux {x z b : Int} (hz : Rel m z (K L)) (hb : Rel m b 0)
      (he : x = z-b ∨ x = z+b) : Rel m x (K L) := by
    rcases he with rfl|rfl
    · simpa only [Int.sub_zero] using hz.sub hb
    · simpa only [Int.add_zero] using hz.add hb
  have d1 : Rel m (3*(f.p:Int)*f.y) 0 := by
    simpa only [Int.mul_zero] using (Rel.self (3*(f.p:Int))).mul hy
  have d2 : Rel m (3*(f.q:Int)*f.y) 0 := by
    simpa only [Int.mul_zero] using (Rel.self (3*(f.q:Int))).mul hy
  let cast := fun n : Nat => (n:Int)
  have ha := congrArg cast F.a
  have hb := congrArg cast F.b
  have hc := congrArg cast F.c
  have hd := congrArg cast F.d
  unfold cast at ha hb hc hd
  push_cast at ha hb hc hd
  refine ⟨⟨Rel.cast.mp (aux U d1 (.inl ?_)), Rel.cast.mp (aux V d2 (.inr ?_)),
    Rel.cast.mp (aux U d1 (.inr ?_)), Rel.cast.mp (aux V d2 (.inl ?_))⟩,Rel.cast.mp hr⟩
  all_goals simp only [Narrow.dil,Int.natCast_mul]; grind

private theorem reduce_mod {d x y m : Nat} (hd : d ∣ m) (he : x%m = y%m) :
    x%d = y%d := by
  rw [← Nat.mod_mod_of_dvd x hd,he,Nat.mod_mod_of_dvd _ hd]

private theorem avoid_one {m x : Nat} (hl : Prime l) (hd : l ∣ m) (he : x%m = 1%m)
    (hx : l ∣ x) : False := by
  have ha := reduce_mod hd he
  rw [Nat.mod_eq_zero_of_dvd hx,Nat.mod_eq_of_lt hl.1] at ha
  contradiction

private theorem units (d : 6 ∣ L) (hl : ¬ l ∣ L) : l ≠ 2 ∧ l ≠ 3 :=
  ⟨fun h => hl (h ▸ Nat.dvd_trans (by decide : 2 ∣ 6) d),
   fun h => hl (h ▸ Nat.dvd_trans (by decide : 3 ∣ 6) d)⟩

private theorem norm_unit (e : Factors f a b c) (hl : Prime l) (dr : l ∣ f.r) :
    ¬ (l:Int) ∣ size (mul (lift a) (bar (lift b))) := by
  have de : size (mul (lift a) (bar (lift b))) = ↑(f.p*f.q : Nat) := by
    rw [← e.na,← e.nb]
    simp only [size,mul,bar,lift,norm]
    push_cast
    grind
  have dr2 : l ∣ f.r^2 := by rw [Nat.pow_two]; exact Nat.dvd_trans dr (Nat.dvd_mul_right _ _)
  rw [de,Int.natCast_dvd_natCast]
  intro hd
  have h1 := hl.1
  rcases hl.split hd with dp|dq
  · have := Nat.gcd_eq_one_iff.mp e.left l dp (Nat.dvd_trans dr2 (Nat.dvd_mul_left _ _))
    omega
  · have := Nat.gcd_eq_one_iff.mp e.right l dq (Nat.dvd_trans dr2 (Nat.dvd_mul_left _ _))
    omega

/-- A common prime of Y,R outside 6 must divide both coordinates of γ. -/
theorem common (e : Factors f a b c) (hl : Prime l) (h2 : l ≠ 2) (h3 : l ≠ 3)
    (dy : l ∣ f.y) (dr : l ∣ f.r) : l ∣ c.1 ∧ l ∣ c.2 := by
  have dx : l ∣ f.x := by
    have d1 : l ∣ f.r^2 := by rw [Nat.pow_two]; exact Nat.dvd_trans dr (Nat.dvd_mul_right _ _)
    have d2 : l ∣ f.y^2 := by rw [Nat.pow_two]; exact Nat.dvd_trans dy (Nat.dvd_mul_right _ _)
    have d3 : l ∣ f.x^2 := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_trans d2 (Nat.dvd_mul_left _ 3))).mpr
      rw [e.normEq]
      exact Nat.dvd_trans d1 (Nat.dvd_mul_left _ _)
    rw [Nat.pow_two] at d3
    exact (hl.split d3).elim id id
  have sq := Exclusion.unit_cancel hl (w := mul (lift c) (lift c)) (norm_unit e hl dr)
    (by rw [e.eq]; exact Int.natCast_dvd_natCast.mpr dx)
    (by rw [e.eq]; exact Int.natCast_dvd_natCast.mpr dy)
  have hc := Exclusion.square_zero hl h2 h3 sq.1 sq.2
  exact ⟨Int.natCast_dvd_natCast.mp hc.1,Int.natCast_dvd_natCast.mp hc.2⟩

theorem reduced (B : Box L a b c) (e : Factors f a b c) (F : Form f k w)
    (T : Tests L h f c) (hq : 0 < f.q) (hlt : f.q < f.p) (hy : 0 < f.y) : Reduced f := by
  refine ⟨hq,hlt,hy,Nat.gcd_eq_one_iff.mpr (fun d dp dq =>
    Nat.gcd_eq_one_iff.mp e.left d dp (Nat.dvd_trans dq (Nat.dvd_mul_right _ _))),?_⟩
  have hg := Nat.gcd_pos_of_pos_left f.r hy
  by_cases hg1 : Nat.gcd f.y f.r = 1
  · exact hg1
  obtain ⟨l,hl,hd⟩ := Representative.factor (show 1 < Nat.gcd f.y f.r by omega)
  have dy := Nat.dvd_trans hd (Nat.gcd_dvd_left _ _)
  have dr := Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)
  have hs : ¬ l ∣ L := fun dl =>
    avoid_one hl (Nat.dvd_trans dl (Nat.dvd_mul_left _ _)) (residues B e F).2 dr
  have hu := units B.six hs
  have hc := common e hl hu.1 hu.2 dy dr
  exact False.elim (T.primitive l hl hs hc.1 hc.2)

private theorem all_dvd {m : Nat} (hw : gcd w = 1)
    (ha : m ∣ k*w.a) (hb : m ∣ k*w.b) (hc : m ∣ k*w.c) (hd : m ∣ k*w.d) : m ∣ k := by
  have hh := Nat.dvd_gcd (Nat.dvd_gcd ha hb) (Nat.dvd_gcd hc hd)
  unfold gcd at hw
  rwa [Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left,hw,Nat.mul_one] at hh

private theorem small_dvd (hw : gcd w = 1)
    (hr : Narrow.Same (K L*L) (K L) (Narrow.dil k w)) : K L ∣ k := by
  have aux {x : Nat} (he : x%(K L*L) = K L%(K L*L)) : K L ∣ x := by
    apply Nat.dvd_of_mod_eq_zero
    rw [reduce_mod (Nat.dvd_mul_right _ _) he,Nat.mod_self]
  exact all_dvd hw (aux hr.1) (aux hr.2.1) (aux hr.2.2.1) (aux hr.2.2.2)

private theorem coprime {m n : Nat} (hm : 0 < m)
    (hs : ∀ l, Prime l → l ∣ m → l ∣ n → False) : Nat.gcd m n = 1 := by
  have := Nat.gcd_pos_of_pos_left n hm
  by_cases he : Nat.gcd m n = 1
  · exact he
  obtain ⟨l,hl,hd⟩ := Representative.factor (show 1 < Nat.gcd m n by omega)
  exact False.elim (hs l hl (Nat.dvd_trans hd (Nat.gcd_dvd_left _ _))
    (Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)))

private theorem large_dvd (F : Form f k w) (hf : Reduced f) (hw : gcd w = 1)
    (T : Tests L h f c) : h ∣ k := by
  have hy (x : Nat) : h ∣ x*f.y := Nat.dvd_trans T.y (Nat.dvd_mul_left _ _)
  have ha : h ∣ k*w.a := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 := T.x
    rw [← F.a,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hy _),Nat.add_zero,Nat.mod_mod] at h1
    let z := f.q^2*f.r
    have H := (Rel.cast.mpr h1).sub (Rel.self (z:Int))
    change Rel h (↑(k*w.a + z) - ↑z) (↑z - ↑z) at H
    simp only [Int.natCast_add,Int.add_sub_cancel,Int.sub_self,Rel,Int.zero_emod,← Int.natCast_emod] at H
    omega
  have hc : h ∣ k*w.c := by rw [F.c]; exact Nat.dvd_add ha (hy _)
  have hpc : Nat.gcd h f.p = 1 := by
    apply coprime T.pos
    intro l hl dh dp
    have d3 : l ∣ f.p^3 := by rw [Nat.pow_succ']; exact Nat.dvd_trans dp (Nat.dvd_mul_right _ _)
    have d4 := (Nat.dvd_sub_iff_right (Nat.pow_le_pow_left (Nat.le_of_lt hf.lt) 3) d3).mp
      (Nat.dvd_trans dh T.cube)
    rw [Nat.pow_succ',Nat.pow_two] at d4
    have dq := (hl.split d4).elim id (fun d => (hl.split d).elim id id)
    have := Nat.gcd_eq_one_iff.mp hf.slope l dp dq
    have := hl.1
    omega
  have hd : h ∣ k*w.d := by
    apply Binary.cancel hpc
    have da : h ∣ f.q*(k*w.a) := Nat.dvd_trans ha (Nat.dvd_mul_left _ _)
    have de : f.p*(k*w.d) + (f.q*(k*w.a) + 6*f.p*f.q*f.y) =
        (f.p^3-f.q^3)*f.r := by
      have := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.le_of_lt hf.lt) 3)
      have := F.a
      have := F.d
      grind
    apply (Nat.dvd_add_iff_left (Nat.dvd_add da (hy (6*f.p*f.q)))).mpr
    rw [de]
    exact Nat.dvd_trans T.cube (Nat.dvd_mul_right _ _)
  have hb : h ∣ k*w.b := by rw [F.b]; exact Nat.dvd_add hd (hy _)
  exact all_dvd hw ha hb hc hd

private theorem scaled {m : Nat} (hp : 0 < K L)
    (hr : Narrow.Same (K L*L) (K L) (Narrow.dil (K L*m) w)) :
    Narrow.Same L 1 (Narrow.dil m w) := by
  have aux {x : Nat} (he : K L*m*x%(K L*L) = K L%(K L*L)) : m*x%L = 1%L := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← Nat.mul_mod_mul_left,← Nat.mul_mod_mul_left,Nat.mul_one,← Nat.mul_assoc]
    exact he
  exact ⟨aux hr.1,aux hr.2.1,aux hr.2.2.1,aux hr.2.2.2⟩

/-- Identify the full common divisor and recover the shared unit class.
The only restrictions on the extra primes are the local tests. -/
theorem exact_factor (B : Box L a b c) (e : Factors f a b c) (F : Form f k w)
    (hw : gcd w = 1) (hf : Reduced f) (T : Tests L h f c) :
    k = K L*h ∧ Narrow.Same L 1 (Narrow.dil h w) := by
  have hp := Nat.mul_pos (by decide : 0 < 3) B.pos
  have hr := (residues B e F).1
  obtain ⟨m,hm⟩ := small_dvd hw hr
  have hk : Nat.gcd h (K L) = 1 := by
    apply coprime T.pos
    intro l hl dh dk
    have dL : l ∣ L := (hl.split dk).elim
      (fun d => Nat.dvd_trans d (Nat.dvd_trans (by decide : 3 ∣ 6) B.six)) id
    have := Nat.gcd_eq_one_iff.mp T.cop l dh dL
    have := hl.1
    omega
  have dhm : h ∣ m := Binary.cancel hk (hm ▸ large_dvd F hf hw T)
  obtain ⟨t,rfl⟩ := dhm
  have hs := scaled hp (hm ▸ hr)
  have ht : t = 1 := by
    have tp := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (hm ▸ F.pos :
      0 < K L*(h*t)))
    by_cases h1 : t = 1
    · exact h1
    obtain ⟨l,hl,dt⟩ := Representative.factor (show 1 < t by omega)
    have dm := Nat.dvd_trans dt (Nat.dvd_mul_left t h)
    have dk : l ∣ k := hm ▸ Nat.dvd_trans dm (Nat.dvd_mul_left _ _)
    have hL : ¬ l ∣ L := fun dl => avoid_one hl dl hs.1
      (Nat.dvd_trans dm (Nat.dvd_mul_right _ _))
    have hu := units B.six hL
    by_cases dh : l ∣ h
    · have dd : l*l ∣ k := hm ▸ Nat.dvd_trans (Nat.mul_dvd_mul dh dt) (Nat.dvd_mul_left _ _)
      have dy : l*l ∣ 6*f.y := by
        rw [← F.gap_gcd hf]
        exact Nat.dvd_trans dd (Nat.dvd_mul_right _ _)
      have h6 : ¬ l ∣ 6 := fun d => hL (Nat.dvd_trans d B.six)
      obtain ⟨v,hv⟩ := (hl.split (Nat.dvd_trans (Nat.dvd_mul_right l l) dy)).resolve_left h6
      rw [hv,Nat.mul_left_comm] at dy
      have dv := (hl.split (Nat.dvd_of_mul_dvd_mul_left (by have := hl.1; omega) dy)).resolve_left h6
      exact False.elim (T.lift l hl dh (hv ▸ Nat.mul_dvd_mul (Nat.dvd_refl l) dv))
    · rcases Exclusion.prime_dvd F e hl hu.1 hu.2 dk with ⟨dc,dc'⟩ | ⟨dy,dz⟩
      · exact False.elim (T.primitive l hl hL dc dc')
      · rw [← Int.natCast_pow,← Int.natCast_pow,
          ← Int.natCast_sub (Nat.pow_le_pow_left (Nat.le_of_lt hf.lt) 3),
          Int.natCast_dvd_natCast] at dz
        exact False.elim (T.avoid l hl hL dh dy dz)
  rw [ht,Nat.mul_one] at hm hs
  exact ⟨hm,hs⟩

/-- From polynomial conditions and local tests to primitive collisions.
No primitivity, gcd of Y and R, or normalized residue is assumed. -/
theorem normalize (B : Box L a b c) (e : Factors f a b c) (T : Tests L h f c)
    (hq : 0 < f.q) (hlt : f.q < f.p) (hy : 0 < f.y)
    (ha : 0 < (raw f).a) (hcd : (raw f).c ≤ (raw f).d) :
    Reduced f ∧ gcd (raw f) = K L*h ∧ gcd (output f) = 1 ∧
    Narrow.Same L 1 (Narrow.dil h (output f)) ∧ Good (output f).b (output f) := by
  obtain ⟨F,hw,ha',hcd'⟩ := normalized ha hcd
  have hf := reduced B e F T hq hlt hy
  obtain ⟨hk,hs⟩ := exact_factor B e F hw hf T
  exact ⟨hf,hk,hw,hs,F.good hf e.normEq ha' hcd'⟩

end Erdos1206.Content
