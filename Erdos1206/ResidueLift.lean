import Erdos1206.ResidueInverse
import Erdos1206.Labels

/-!
The normalized rotation is injective at every prime power above 3 on
rows whose first pair is nonzero modulo the prime. The first digit uses
the cleared inverse and the diagonal chart. Further digits use the
Jacobian, even when b-d is a nonunit.
-/
namespace Erdos1206.ResidueInverse

open ResidueRotation Sieve

variable {p : Nat} {m a b c d x y t x' y' t' : Int}

theorem Cg.symm (h : Cg m a b) : Cg m b a := by
  unfold Cg
  rw [← Int.neg_sub]
  exact Int.dvd_neg.mpr h

theorem Cg.trans (h : Cg m a b) (k : Cg m b c) : Cg m a c := by
  unfold Cg
  rw [show a-c = (a-b)+(b-c) by omega]
  exact Int.dvd_add h k

theorem Cg.down (h : Cg m a b) (hd : d ∣ m) : Cg d a b := Int.dvd_trans hd h

theorem Cg.left (h : Cg m a b) (k : m ∣ b) : m ∣ a := by
  simpa using Int.dvd_add (show m ∣ a-b from h) k

private theorem strip (hp : Prime p) (ha : ¬ (p : Int) ∣ a)
    (h : (p : Int) ∣ a*b) : (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rw [Int.ofNat_dvd_left] at ha ⊢
  exact (hp.split h).resolve_left ha

private theorem unitMul (hp : Prime p) (ha : ¬ (p : Int) ∣ a)
    (hb : ¬ (p : Int) ∣ b) : ¬ (p : Int) ∣ a*b := fun h => hb (strip hp ha h)

private theorem small (hab : 0 < a) (hlt : a < p) : ¬ (p : Int) ∣ a := by
  intro h
  have := Int.le_of_dvd hab h
  omega

private theorem six (hp : Prime p) (h : 3 < p) : ¬ (p : Int) ∣ 6 :=
  unitMul (a := 2) (b := 3) hp (small (by decide) (by omega)) (small (by decide) (by omega))

private theorem witness (hp : Prime p) (ha : ¬ (p : Int) ∣ a) :
    ∃ e, (p : Int) ∣ e*a-1 := by
  have hg : Nat.gcd a.natAbs p = 1 :=
    (hp.2 _ (Nat.gcd_dvd_right _ _)).resolve_right fun h =>
      ha (Int.ofNat_dvd_left.mpr (h ▸ Nat.gcd_dvd_left a.natAbs p))
  obtain ⟨i,j,e⟩ := Labels.bezout a.natAbs p
  rw [hg,Int.natCast_one] at e
  rcases Int.natAbs_eq a with h|h
  · exact ⟨i,-j, by rw [h]; grind⟩
  · exact ⟨-i,-j, by rw [h]; grind⟩

private theorem vanish (hp : Prime p) (h : 3 < p) {z : Int}
    (hz : (p : Int) ∣ z^3-1) (hs : (p : Int) ∣ (a+c)-z*(b+d))
    (he : (b-d)*z = c-a) (hu : (p : Int) ∣ 2*(a+c))
    (hv : (p : Int) ∣ 3*(a+c)^2+z^2*(b-d)^2) :
    (p : Int) ∣ a ∧ (p : Int) ∣ b ∧ (p : Int) ∣ c ∧ (p : Int) ∣ d := by
  have h2 : ¬ (p : Int) ∣ 2 := small (by decide) (by omega)
  have nz : ¬ (p : Int) ∣ z := by
    intro hz'
    have h3 : (p : Int) ∣ z^3 := by rw [Int.pow_succ]; exact Int.dvd_mul_of_dvd_right hz'
    have hh := Int.dvd_sub h3 hz
    rw [Int.sub_sub_self] at hh
    exact small (by decide : (0:Int) < 1) (by omega) hh
  have u := strip hp h2 hu
  have v := strip hp nz (show (p : Int) ∣ z*(b+d) by
    simpa only [Int.sub_sub_self] using Int.dvd_sub u hs)
  have k : (p : Int) ∣ b-d := by
    have hh : (p : Int) ∣ z^2*(b-d)^2 := by
      have hh := Int.dvd_sub hv (show (p : Int) ∣ 3*(a+c)^2 by
        rw [Int.pow_succ]; exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right u))
      simpa only [show ∀ u v : Int, u+v-u = v from fun u v => by omega] using hh
    rw [show z^2 = z*z by grind, show (b-d)^2 = (b-d)*(b-d) by grind] at hh
    have hsq := strip hp (unitMul hp nz nz) hh
    exact Classical.byContradiction fun hk => hk (strip hp hk hsq)
  have w : (p : Int) ∣ c-a := he ▸ Int.dvd_mul_of_dvd_left k
  refine ⟨strip hp h2 ?_,strip hp h2 ?_,strip hp h2 ?_,strip hp h2 ?_⟩
  · rw [show 2*a = (a+c)-(c-a) by omega]; exact Int.dvd_sub u w
  · rw [show 2*b = (b+d)+(b-d) by omega]; exact Int.dvd_add v k
  · rw [show 2*c = (a+c)+(c-a) by omega]; exact Int.dvd_add u w
  · rw [show 2*d = (b+d)-(b-d) by omega]; exact Int.dvd_sub v k

/-- Both alternative denominators fail only above the zero row. -/
theorem zero_row (hp : Prime p) (h : 3 < p)
    (hz : (p : Int) ∣ n x y^3-1)
    (hs : (p : Int) ∣ (t*A x y+t*C x y)-n x y*(t*B x y+t*D x y)) :
    (p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y ∧
    (p : Int) ∣ t*C x y ∧ (p : Int) ∣ t*D x y := by
  obtain ⟨hu,hv⟩ := both_vanish x y t p hz hs
  exact vanish hp h hz hs (clear x y t).1 hu hv

theorem one_unit_mod (hp : Prime p) (h : 3 < p)
    (reg : ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y)) :
    (∃ g, (p : Int) ∣ g*(2*(n x y^3-1))-1) ∨
    (∃ g, (p : Int) ∣ g*(6*((t*A x y+t*C x y)-n x y*(t*B x y+t*D x y)))-1) := by
  by_cases hz : (p : Int) ∣ n x y^3-1
  · refine Or.inr (witness hp (unitMul hp (six hp h) fun hs => ?_))
    obtain ⟨ha,hb,_⟩ := zero_row hp h hz hs
    exact reg ⟨ha,hb⟩
  · exact Or.inl (witness hp (unitMul hp (small (by decide) (by omega)) hz))

/-- The diagonal chart b = d. No assumption on x is needed. -/
theorem diagonal (x y t : Int) (hy : m ∣ y) :
    Cg m (t*B x y) (t*A x y*x) ∧ Cg m (t*A x y) ((x^3-1)*t) := by
  constructor
  · have he : t*B x y-t*A x y*x = y*(3*t*(n x y*(x+y)+1)) := by simp only [A,B,n]; grind
    unfold Cg; rw [he]; exact Int.dvd_mul_of_dvd_left hy
  · have he : t*A x y-(x^3-1)*t = y*(3*t*(x*y-n x y)) := by simp only [A,n]; grind
    unfold Cg; rw [he]; exact Int.dvd_mul_of_dvd_left hy

private theorem t_unit (reg : ¬ (m ∣ t*A x y ∧ m ∣ t*B x y)) : ¬ m ∣ t :=
  fun ht => reg ⟨Int.dvd_mul_of_dvd_left ht,Int.dvd_mul_of_dvd_left ht⟩

/-- Injectivity in the residue field, including y = 0. -/
theorem field_inverse (hp : Prime p) (h : 3 < p)
    (reg : ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y))
    (ha : Cg p (t*A x y) (t'*A x' y')) (hb : Cg p (t*B x y) (t'*B x' y'))
    (hc : Cg p (t*C x y) (t'*C x' y')) (hd : Cg p (t*D x y) (t'*D x' y')) :
    Cg p x x' ∧ Cg p y y' ∧ Cg p t t' := by
  by_cases hy : (p : Int) ∣ y
  · have reg' : ¬ ((p : Int) ∣ t'*A x' y' ∧ (p : Int) ∣ t'*B x' y') :=
      fun hr => reg ⟨ha.left hr.1,hb.left hr.2⟩
    have hk := (hb.sub hd).congr (clear x y t).2.2.2.1.symm (clear x' y' t').2.2.2.1.symm
    have hy' := strip hp (unitMul hp (six hp h) (t_unit reg'))
      (hk.symm.left (Int.dvd_mul_of_dvd_right hy))
    obtain ⟨ba,atx⟩ := diagonal x y t hy
    obtain ⟨ba',atx'⟩ := diagonal x' y' t' hy'
    have na : ¬ (p : Int) ∣ t*A x y :=
      fun u => reg ⟨u,ba.left (Int.dvd_mul_of_dvd_left u)⟩
    obtain ⟨i,hi⟩ := witness hp na
    have hx := cancel hi ha (ba.symm.trans (hb.trans ba'))
    have nx : ¬ (p : Int) ∣ x^3-1 :=
      fun u => na (atx.left (Int.dvd_mul_of_dvd_left u))
    obtain ⟨j,hj⟩ := witness hp nx
    refine ⟨hx,Int.dvd_sub hy hy',cancel hj ?_ (atx.symm.trans (ha.trans atx'))⟩
    exact ((hx.mul (hx.mul hx)).sub (Cg.refl _ 1)).congr (by grind) (by grind)
  · exact inverse ha hb hc hd (witness hp (unitMul hp
      (unitMul hp (six hp h) (t_unit reg)) hy)) (one_unit_mod hp h reg)

private def cross (v w : Row) : Row :=
  (v.2.1*w.2.2-v.2.2*w.2.1, v.2.2*w.1-v.1*w.2.2, v.1*w.2.1-v.2.1*w.1)

private def adj (u v w : Row) (a b c : Int) : Row :=
  let f := fun (r : Row → Int) => r (cross v w)*a+r (cross w u)*b+r (cross u v)*c
  (f (·.1),f (·.2.1),f (·.2.2))

private theorem kernel (hp : Prime p) {u v w r : Row} (hd : ¬ (p : Int) ∣ det u v w)
    (hu : (p : Int) ∣ dot u r) (hv : (p : Int) ∣ dot v r) (hw : (p : Int) ∣ dot w r) :
    (p : Int) ∣ r.1 ∧ (p : Int) ∣ r.2.1 ∧ (p : Int) ∣ r.2.2 := by
  have E : adj u v w (dot u r) (dot v r) (dot w r) =
      (det u v w*r.1,det u v w*r.2.1,det u v w*r.2.2) := by
    simp only [adj,cross,dot,det,Prod.mk.injEq]
    exact ⟨by grind,by grind,by grind⟩
  have H (f : Row → Int) :
      (p : Int) ∣ f (cross v w)*dot u r+f (cross w u)*dot v r+f (cross u v)*dot w r :=
    Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_right hu)
        (Int.dvd_mul_of_dvd_right hv)) (Int.dvd_mul_of_dvd_right hw)
  have he : ∀ a : Row, a = adj u v w (dot u r) (dot v r) (dot w r) →
      (p : Int) ∣ a.1 ∧ (p : Int) ∣ a.2.1 ∧ (p : Int) ∣ a.2.2 :=
    fun _ e => e.symm ▸ And.intro (H (·.1)) ⟨H (·.2.1),H (·.2.2)⟩
  obtain ⟨h1,h2,h3⟩ := he _ E.symm
  exact ⟨strip hp hd h1,strip hp hd h2,strip hp hd h3⟩

private theorem det_units (hp : Prime p) (h : 3 < p)
    (reg : ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y)) :
    ¬ (p : Int) ∣ det (gradB x y t) (gradC x y t) (gradD x y t) ∨
    ¬ (p : Int) ∣ det (gradA x y t) (gradC x y t) (gradD x y t) := by
  obtain ⟨_,_,e,f⟩ := minors x y t
  rw [e,f]
  have sq {a : Int} (ha : ¬ (p : Int) ∣ a) : ¬ (p : Int) ∣ a^2 := by
    rw [show a^2 = a*a by grind]; exact unitMul hp ha ha
  by_cases ha : (p : Int) ∣ t*A x y
  · exact Or.inr (unitMul hp (fun h' => six hp h (Int.dvd_neg.mp h')) (sq fun hb => reg ⟨ha,hb⟩))
  · exact Or.inl (unitMul hp (six hp h) (sq ha))

private theorem digit_zero {u v r : Int} (hm : m ≠ 0) (hd : (p : Int) ∣ m)
    (he : Cg (m*p) u v) (hf : m^2 ∣ u-v-m*r) : (p : Int) ∣ r := by
  have l : m*(p : Int) ∣ m^2 := by
    rw [show m^2 = m*m by grind]
    obtain ⟨i,hi⟩ := hd
    exact ⟨i,by rw [Int.mul_assoc,← hi]⟩
  have hh := Int.dvd_sub (show m*(p : Int) ∣ u-v from he) (Int.dvd_trans l hf)
  rw [Int.sub_sub_self] at hh
  exact Int.dvd_of_mul_dvd_mul_left hm hh

/-- Two lifts with the same four outputs have identical new digits. -/
theorem hensel_inj (hp : Prime p) (h : 3 < p) (hm : m ≠ 0) (hd : (p : Int) ∣ m)
    (reg : ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y)) (i j k : Int)
    (a : Cg (m*p) ((t+m*k)*A (x+m*i) (y+m*j)) (t*A x y))
    (b : Cg (m*p) ((t+m*k)*B (x+m*i) (y+m*j)) (t*B x y))
    (c : Cg (m*p) ((t+m*k)*C (x+m*i) (y+m*j)) (t*C x y))
    (d : Cg (m*p) ((t+m*k)*D (x+m*i) (y+m*j)) (t*D x y)) :
    (p : Int) ∣ i ∧ (p : Int) ∣ j ∧ (p : Int) ∣ k := by
  obtain ⟨fa,fb,fc,fd⟩ := first_digit x y t i j k m
  have C0 := digit_zero hm hd c fc
  have D0 := digit_zero hm hd d fd
  rcases det_units hp h reg with e|e
  · exact kernel hp e (digit_zero hm hd b fb) C0 D0
  · exact kernel hp e (digit_zero hm hd a fa) C0 D0

private theorem down_pow (p : Nat) (e : Nat) : (p : Int) ∣ (p : Int)^(e+1) := by
  rw [Int.pow_succ]; exact Int.dvd_mul_left _ _

/-- Injectivity modulo p^(e+1) throughout the first chart. -/
theorem power_inverse (hp : Prime p) (h : 3 < p) (e : Nat)
    (reg : ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y))
    (ha : Cg ((p : Int)^(e+1)) (t*A x y) (t'*A x' y'))
    (hb : Cg ((p : Int)^(e+1)) (t*B x y) (t'*B x' y'))
    (hc : Cg ((p : Int)^(e+1)) (t*C x y) (t'*C x' y'))
    (hd : Cg ((p : Int)^(e+1)) (t*D x y) (t'*D x' y')) :
    Cg ((p : Int)^(e+1)) x x' ∧ Cg ((p : Int)^(e+1)) y y' ∧ Cg ((p : Int)^(e+1)) t t' := by
  induction e with
  | zero =>
    simp only [Nat.zero_add,Int.pow_one] at *
    exact field_inverse hp h reg ha hb hc hd
  | succ e ih =>
    rw [Int.pow_succ] at ha hb hc hd ⊢
    let m := (p : Int)^(e+1)
    have ds : m ∣ m*(p : Int) := Int.dvd_mul_right _ _
    obtain ⟨hx,hy,ht⟩ := ih (ha.down ds) (hb.down ds) (hc.down ds) (hd.down ds)
    obtain ⟨i,hi⟩ := hx.symm
    obtain ⟨j,hj⟩ := hy.symm
    obtain ⟨k,hk⟩ := ht.symm
    rw [show x' = x+m*i by unfold m; omega,show y' = y+m*j by unfold m; omega,
        show t' = t+m*k by unfold m; omega] at ha hb hc hd
    obtain ⟨⟨a,ea⟩,⟨b,eb⟩,⟨c,ec⟩⟩ := hensel_inj hp h
      (Int.pow_ne_zero (show (p : Int) ≠ 0 by omega)) (down_pow p e)
      reg i j k ha.symm hb.symm hc.symm hd.symm
    refine ⟨Cg.symm ⟨a,?_⟩,Cg.symm ⟨b,?_⟩,Cg.symm ⟨c,?_⟩⟩
    · rw [hi,ea,Int.mul_assoc]
    · rw [hj,eb,Int.mul_assoc]
    · rw [hk,ec,Int.mul_assoc]

theorem cubic (x y t : Int) :
    (t*A x y)^3+(t*B x y)^3 = (t*C x y)^3+(t*D x y)^3 := by
  simp only [A,B,C,D,n]
  grind

theorem Cg.cube (h : Cg m a b) : Cg m (a^3) (b^3) :=
  (h.mul (h.mul h)).congr (by grind) (by grind)

/-- The first family of deleted partners in (91). The root r acts
by (a,b) ↦ (rb,a/r), so the second equation is stated as a = rd. -/
theorem no_twisted_swap (hp : Prime p) (h : 3 < p)
    (reg : ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y))
    {r : Int} (hr : Cg p (r^3) 1)
    (hc : Cg p (t*C x y) (r*(t*B x y))) (ha : Cg p (t*A x y) (r*(t*D x y))) :
    False := by
  obtain ⟨eq,_,_,gap,_⟩ := clear x y t
  by_cases hk : (p : Int) ∣ t*B x y-t*D x y
  · have hy := strip hp (unitMul hp (six hp h) (t_unit reg))
      (show (p : Int) ∣ 6*t*y by rw [gap]; exact hk)
    obtain ⟨ba,atx⟩ := diagonal x y t hy
    have na : ¬ (p : Int) ∣ t*A x y :=
      fun u => reg ⟨u,ba.left (Int.dvd_mul_of_dvd_left u)⟩
    have db := (show Cg p (t*B x y) (t*D x y) from hk).symm
    have e := ha.trans ((db.trans ba).const r)
    obtain ⟨i,hi⟩ := witness hp na
    have rx : Cg p (r*x) 1 :=
      cancel hi (Cg.refl _ _) (e.symm.congr (by grind) (by grind))
    have xx : Cg p (x^3) 1 :=
      ((hr.symm.mul (Cg.refl _ (x^3))).congr (by grind)
        (show r^3*x^3 = (r*x)^3 by rw [Int.mul_pow])).trans rx.cube
    exact na (atx.left (Int.dvd_mul_of_dvd_left xx))
  · obtain ⟨i,hi⟩ := witness hp hk
    have hz : Cg p (n x y) r := cancel hi (Cg.refl _ _)
      ((hc.sub ha).congr eq.symm (by grind))
    have hs : Cg p (t*A x y+t*C x y) (n x y*(t*B x y+t*D x y)) :=
      ((ha.add hc).congr rfl (show r*(t*D x y)+r*(t*B x y) =
        r*(t*B x y+t*D x y) by grind)).trans (hz.symm.mul (Cg.refl _ _))
    obtain ⟨a,b,_⟩ := zero_row hp h (hz.cube.trans hr) hs
    exact reg ⟨a,b⟩

/-- The extra exclusions in (91) when the same axis is hit twice.
The hypothesis on x,y is needed for the second axis at x = y = 0. -/
theorem no_same_axis (hp : Prime p) (h : 3 < p)
    (reg : ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y))
    (nz : ¬ ((p : Int) ∣ x ∧ (p : Int) ∣ y)) :
    ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*C x y) ∧
    ¬ ((p : Int) ∣ t*B x y ∧ (p : Int) ∣ t*D x y) := by
  obtain ⟨eq,_,_,gap,_⟩ := clear x y t
  have by_gap (hk : (p : Int) ∣ t*B x y-t*D x y) : (p : Int) ∣ y :=
    strip hp (unitMul hp (six hp h) (t_unit reg))
      (show (p : Int) ∣ 6*t*y by rw [gap]; exact hk)
  constructor
  · rintro ⟨ha,hc⟩
    have hn : ¬ (p : Int) ∣ n x y := by
      intro hz
      have hh := Int.dvd_sub (Int.dvd_mul_of_dvd_left (c := x-3*y) hz) (strip hp (t_unit reg) ha)
      rw [A,Int.sub_sub_self] at hh
      exact small (by decide : (0:Int) < 1) (by omega) hh
    have hk : (p : Int) ∣ n x y*(t*B x y-t*D x y) := by
      rw [Int.mul_comm,eq]; exact Int.dvd_sub hc ha
    have ba := (diagonal x y t (by_gap (strip hp hn hk))).1
    exact reg ⟨ha, ba.left (Int.dvd_mul_of_dvd_left ha)⟩
  · rintro ⟨hb,hd⟩
    have hy := by_gap (Int.dvd_sub hb hd)
    have na : ¬ (p : Int) ∣ t*A x y := fun ha => reg ⟨ha,hb⟩
    exact nz ⟨strip hp na ((diagonal x y t hy).1.symm.left hb),hy⟩

private theorem solve (hp : Prime p) {u v w : Row} (hd : ¬ (p : Int) ∣ det u v w)
    (a b c : Int) :
    ∃ r : Row, Cg p (dot u r) a ∧ Cg p (dot v r) b ∧ Cg p (dot w r) c := by
  obtain ⟨i,hi⟩ := witness hp hd
  refine ⟨adj u v w (i*a) (i*b) (i*c),?_,?_,?_⟩
  · exact Cg.congr ((Cg.mul (show Cg p (i*det u v w) 1 from hi)) (Cg.refl _ a))
      (by simp only [adj,cross,dot,det]; grind) (by grind)
  · exact Cg.congr ((Cg.mul (show Cg p (i*det u v w) 1 from hi)) (Cg.refl _ b))
      (by simp only [adj,cross,dot,det]; grind) (by grind)
  · exact Cg.congr ((Cg.mul (show Cg p (i*det u v w) 1 from hi)) (Cg.refl _ c))
      (by simp only [adj,cross,dot,det]; grind) (by grind)

private theorem match_digit {r s : Int} (hd : (p : Int) ∣ m)
    (hf : m^2 ∣ a-b-m*r) (he : c-b = m*s) (hr : Cg p r s) : Cg (m*p) a c := by
  obtain ⟨i,hi⟩ := hd
  have l : m*(p : Int) ∣ m^2 := ⟨i,by rw [Int.mul_assoc,← hi]; grind⟩
  have h1 := Int.dvd_trans l hf
  have h2 : m*(p : Int) ∣ m*(r-s) := by
    obtain ⟨j,hj⟩ := hr
    exact ⟨j,by rw [Int.mul_assoc,hj]⟩
  unfold Cg
  rw [show a-c = (a-b-m*r)+m*(r-s) by grind]
  exact Int.dvd_add h1 h2

private theorem close_cube (hp : Prime p) (h : 3 < p) (hm : m ≠ 0)
    (hd : (p : Int) ∣ m) (ha : ¬ (p : Int) ∣ a) (hc : Cg m a b)
    (he : Cg (m*p) (a^3) (b^3)) : Cg (m*p) a b := by
  obtain ⟨i,hi⟩ := hc
  have F : ¬ (p : Int) ∣ a^2+a*b+b^2 := by
    intro hf
    have hg : (p : Int) ∣ (a-b)*(2*a+b) :=
      Int.dvd_mul_of_dvd_left (Int.dvd_trans hd ⟨i,hi⟩)
    have h3 : (p : Int) ∣ 3*(a*a) := by
      rw [show 3*(a*a) = a^2+a*b+b^2+(a-b)*(2*a+b) by grind]
      exact Int.dvd_add hf hg
    exact unitMul hp (small (by decide) (by omega)) (unitMul hp ha ha) h3
  unfold Cg at he ⊢
  rw [show a^3-b^3 = m*((a^2+a*b+b^2)*i) by grind] at he
  obtain ⟨j,hj⟩ := strip hp F (Int.dvd_of_mul_dvd_mul_left hm he)
  exact ⟨j, by rw [hi,hj,Int.mul_assoc]⟩

/-- A target row is given in the order a,b,c,d. -/
def Image (m x y t a b c d : Int) : Prop :=
  Cg m a (t*A x y) ∧ Cg m b (t*B x y) ∧ Cg m c (t*C x y) ∧ Cg m d (t*D x y)

theorem Image.down (hr : Image m x y t a b c d) {l : Int} (hd : l ∣ m) :
    Image l x y t a b c d :=
  ⟨hr.1.down hd,hr.2.1.down hd,hr.2.2.1.down hd,hr.2.2.2.down hd⟩

private theorem known_digit {r : Int} (hf : m^2 ∣ a-b-m*r) : Cg m a b := by
  have h : m ∣ m^2 := by rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
  simpa only [Cg,Int.sub_add_cancel] using Int.dvd_add (Int.dvd_trans h hf) (Int.dvd_mul_right m r)

/-- Surjectivity onto all next digits satisfying the cubic. Solve for
three outputs and use the cube derivative to force the omitted output. -/
theorem hensel_surj (hp : Prime p) (h : 3 < p) (hm : m ≠ 0) (hd : (p : Int) ∣ m)
    (reg : ¬ ((p : Int) ∣ a ∧ (p : Int) ∣ b))
    (hr : Image m x y t a b c d) (he : Cg (m*p) (a^3+b^3) (c^3+d^3)) :
    ∃ i j k, Image (m*p) (x+m*i) (y+m*j) (t+m*k) a b c d := by
  have reg' : ¬ ((p : Int) ∣ t*A x y ∧ (p : Int) ∣ t*B x y) :=
    fun hu => reg ⟨(hr.1.down hd).left hu.1,(hr.2.1.down hd).left hu.2⟩
  obtain ⟨⟨ra,ea⟩,⟨rb,eb⟩,⟨rc,ec⟩,⟨rd,ed⟩⟩ := show Image m x y t a b c d from And.intro hr.1 hr.2
  rcases det_units hp h reg' with u|u
  · have nz : ¬ (p : Int) ∣ a := by
      rw [(minors x y t).2.2.2] at u
      intro ha
      have hh := (hr.1.down hd).symm.left ha
      apply u
      rw [Int.pow_succ]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right hh)
    obtain ⟨⟨i,j,k⟩,bi,ci,di⟩ := solve hp u rb rc rd
    obtain ⟨fa,fb,fc,fd⟩ := first_digit x y t i j k m
    have hb := (match_digit hd fb eb bi).symm
    have hc := (match_digit hd fc ec ci).symm
    have hd' := (match_digit hd fd ed di).symm
    refine ⟨i,j,k,close_cube hp h hm hd nz (hr.1.trans (known_digit fa).symm) ?_,hb,hc,hd'⟩
    exact ((he.trans (hc.cube.add hd'.cube)).sub hb.cube).congr (by omega)
      (by rw [← cubic]; omega)
  · have nz : ¬ (p : Int) ∣ b := by
      rw [(minors x y t).2.2.1] at u
      intro hb
      have hh := (hr.2.1.down hd).symm.left hb
      apply u
      rw [Int.pow_succ]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right hh)
    obtain ⟨⟨i,j,k⟩,ai,ci,di⟩ := solve hp u ra rc rd
    obtain ⟨fa,fb,fc,fd⟩ := first_digit x y t i j k m
    have ha := (match_digit hd fa ea ai).symm
    have hc := (match_digit hd fc ec ci).symm
    have hd' := (match_digit hd fd ed di).symm
    refine ⟨i,j,k,ha,close_cube hp h hm hd nz (hr.2.1.trans (known_digit fb).symm) ?_,hc,hd'⟩
    exact ((he.trans (hc.cube.add hd'.cube)).sub ha.cube).congr (by omega)
      (by rw [← cubic]; omega)

/-- There is a lift of the given field preimage to any compatible
solution modulo p^(e+1). Uniqueness modulo p^(e+1) is power_inverse. -/
theorem power_lift (hp : Prime p) (h : 3 < p) (e : Nat)
    (reg : ¬ ((p : Int) ∣ a ∧ (p : Int) ∣ b))
    (hr : Image p x y t a b c d) (he : Cg ((p : Int)^(e+1)) (a^3+b^3) (c^3+d^3)) :
    ∃ X Y T, Cg p X x ∧ Cg p Y y ∧ Cg p T t ∧ Image ((p : Int)^(e+1)) X Y T a b c d := by
  induction e with
  | zero =>
    simp only [Nat.zero_add,Int.pow_one]
    exact ⟨x,y,t,Cg.refl _ _,Cg.refl _ _,Cg.refl _ _,hr⟩
  | succ e ih =>
    rw [Int.pow_succ] at he ⊢
    obtain ⟨X,Y,T,hX,hY,hT,H⟩ := ih (he.down (Int.dvd_mul_right _ _))
    obtain ⟨i,j,k,R⟩ := hensel_surj hp h
      (Int.pow_ne_zero (show (p : Int) ≠ 0 by omega)) (down_pow p e) reg H he
    have move (v r : Int) : Cg p (v+(p : Int)^(e+1)*r) v := by
      unfold Cg
      rw [show ∀ u v : Int, u+v-u = v from fun u v => by omega]
      exact Int.dvd_mul_of_dvd_left (down_pow p e)
    exact ⟨_,_,_,(move _ i).trans hX,(move _ j).trans hY,(move _ k).trans hT,R⟩

end Erdos1206.ResidueInverse
