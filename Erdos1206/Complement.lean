import Erdos1206.InverseRotation

/-!
The product of the two inverse-rotation gcds, on all three charts.
Expand the product as a gcd of four terms and take out 6C. The remaining
gcd is gcd(6,z) by primitivity. No factorization of D, M or F is needed.
-/
namespace Erdos1206.Complement
open Sieve Collisions SlopeProduct

variable {p q z x y C F r s l t a b c d : Nat}

private theorem sq (hl : Prime l) (h : l ∣ t^2) : l ∣ t := by
  rw [Nat.pow_two] at h
  exact (hl.split h).elim id id

private theorem factor_left (h : l ∣ t) (v : Nat) : l ∣ t*v :=
  Nat.dvd_trans h (Nat.dvd_mul_right _ _)
private theorem factor_right (h : l ∣ t) (v : Nat) : l ∣ v*t :=
  Nat.dvd_trans h (Nat.dvd_mul_left _ _)

/-- A pair of bases, with the sum and difference in either order. -/
def Pair (x t b a : Nat) : Prop :=
  (x = b+a ∧ t+a = b) ∨ (t = b+a ∧ x+a = b)

theorem Pair.content (h : Pair x t b a) (hx : l ∣ x) (ht : l ∣ t) :
    l ∣ 2*b ∧ l ∣ 2*a := by
  have hb : 2*b = x+t := by unfold Pair at h; omega
  rw [hb]
  refine ⟨Nat.dvd_add hx ht,?_⟩
  rcases h with h | h
  · rw [show 2*a = x-t by omega]; exact Nat.dvd_sub hx ht
  · rw [show 2*a = t-x by omega]; exact Nat.dvd_sub ht hx

private theorem even_norm (v w : Nat) :
    2 ∣ v^2+3*v*w+3*w^2 → 2 ∣ v ∧ 2 ∣ w := by
  intro h
  have e := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod,Nat.add_mod (v^2),Nat.mul_mod (3*v),Nat.mul_mod 3 v,
      Nat.mul_mod 3 (w^2),Nat.pow_mod v,Nat.pow_mod w] at e
  have hv : v%2 = 0 ∨ v%2 = 1 := by omega
  have hw : w%2 = 0 ∨ w%2 = 1 := by omega
  rcases hv with hv|hv <;> rcases hw with hw|hw <;>
    rw [hv,hw] at e <;> first | contradiction | omega

theorem Pair.norm (h : Pair x t b a) :
    ∃ n, 3*x^2+t^2 = 4*n ∧ (2 ∣ n → 2 ∣ b ∧ 2 ∣ a) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨t^2+3*t*a+3*a^2,by grind,fun e => ?_⟩
    obtain ⟨i,j⟩ := even_norm _ _ e
    exact ⟨Nat.dvd_add i j,j⟩
  · refine ⟨x^2+x*a+a^2,by grind,fun e => ?_⟩
    have hh := Nat.dvd_add e (Nat.dvd_mul_right 2 (a*(x+a)))
    rw [show x^2+x*a+a^2+2*(a*(x+a)) = x^2+3*x*a+3*a^2 by grind] at hh
    obtain ⟨i,j⟩ := even_norm _ _ hh
    exact ⟨Nat.dvd_add i j,j⟩

private theorem three : Prime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide)
  have : d ≠ 2 := by rintro rfl; contradiction
  omega

/-- The properties of F that suffice to control every common prime. -/
structure Norms (p q z x y F : Nat) : Prop where
  left : 3*x^2+(q*z)^2 = 4*(p*F)
  right : 3*y^2+(p*z)^2 = 4*(q*F)
  odd : ¬ 2 ∣ F
  prim : ∀ l, l ∣ z → l ∣ x → l ∣ y → l ∣ 2

theorem norms (ha : Pair x (q*z) b a) (hc : Pair y (p*z) d c)
    (pr : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (cop : p.Coprime q) (hp : 0 < p)
    (he : q*(3*x^2+(q*z)^2) = p*(3*y^2+(p*z)^2)) :
    ∃ F, Norms p q z x y F := by
  obtain ⟨m,hm,om⟩ := ha.norm
  obtain ⟨n,hn,on'⟩ := hc.norm
  rw [hm,hn,Nat.mul_left_comm q,Nat.mul_left_comm p] at he
  have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) he
  obtain ⟨f,ef⟩ := cop.dvd_of_dvd_mul_left (show p ∣ q*m from ⟨n,eq⟩)
  have en : n = q*f := Nat.eq_of_mul_eq_mul_left hp (by rw [← eq,ef,Nat.mul_left_comm])
  rw [ef] at hm om
  rw [en] at hn on'
  refine ⟨f,hm,hn,?_,?_⟩
  · intro h
    obtain ⟨hb,ha⟩ := om (factor_right h p)
    obtain ⟨hd,hc⟩ := on' (factor_right h q)
    have := Nat.dvd_gcd (Nat.dvd_gcd ha hb) (Nat.dvd_gcd hc hd)
    rw [pr] at this
    contradiction
  · intro l hz hx hy
    obtain ⟨hb,ha⟩ := ha.content hx (factor_right hz q)
    obtain ⟨hd,hc⟩ := hc.content hy (factor_right hz p)
    have hh := Nat.dvd_gcd (Nat.dvd_gcd ha hb) (Nat.dvd_gcd hc hd)
    rwa [Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left,pr,Nat.mul_one] at hh

private theorem three_norm (h : 3*x^2+(q*z)^2 = 4*(p*F)) (hz : 3 ∣ z) :
    3 ∣ p*F ∧ (9 ∣ F → 3 ∣ x) := by
  have hd : 9 ∣ (q*z)^2 := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr (factor_right hz q)
  constructor
  · omega
  · intro hf
    have hh := factor_right (factor_right hf p) 4
    have h9 : 9 ∣ 3*x^2 := by omega
    exact sq three (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h9)

theorem Norms.at_three (h : Norms p q z x y F) (cop : p.Coprime q) (hz : 3 ∣ z) :
    3 ∣ F ∧ ¬ 9 ∣ F := by
  obtain ⟨a,b⟩ := three_norm h.left hz
  obtain ⟨c,d⟩ := three_norm h.right hz
  constructor
  · by_cases hf : 3 ∣ F
    · exact hf
    have := Nat.dvd_gcd ((three.split a).resolve_right hf) ((three.split c).resolve_right hf)
    rw [show Nat.gcd p q = 1 from cop] at this
    contradiction
  · intro hf
    have := h.prim 3 hz (b hf) (d hf)
    contradiction

private theorem hit (h : 3*x^2+(q*z)^2 = 4*(p*F)) (hl : Prime l) (h3 : ¬ l ∣ 3)
    (hz : l ∣ z) (hf : l ∣ F) : l ∣ x := by
  have hd := factor_right (factor_right hf p) 4
  rw [← h] at hd
  have hs : l ∣ (q*z)^2 := by rw [Nat.pow_two]; exact factor_left (factor_right hz q) _
  exact sq hl ((hl.split ((Nat.dvd_add_left hs).mp hd)).resolve_left h3)

/-- Strip exactly gcd(6,z) from 2F. The quotient is coprime to z. -/
theorem Norms.strip (h : Norms p q z x y F) (cop : p.Coprime q) :
    ∃ t, 2*F = Nat.gcd 6 z*t ∧ ∀ l, Prime l → l ∣ t → ¬ l ∣ z := by
  generalize he : Nat.gcd 6 z = g
  have d6 : g ∣ 6 := he ▸ Nat.gcd_dvd_left _ _
  have dz : g ∣ z := he ▸ Nat.gcd_dvd_right _ _
  have d2 (hd : 2 ∣ z) : 2 ∣ g := he ▸ Nat.dvd_gcd (by decide) hd
  have d3 (hd : 3 ∣ z) : 3 ∣ g := he ▸ Nat.dvd_gcd (by decide) hd
  have hp := Nat.pos_of_dvd_of_pos d6 (by decide)
  have hg := Nat.le_of_dvd (by decide : 0 < 6) d6
  have h4 : g ≠ 4 := by rintro rfl; contradiction
  have h5 : g ≠ 5 := by rintro rfl; contradiction
  have df : g ∣ 2*F := by
    have aux (hd : 3 ∣ z) := (h.at_three cop hd).1
    have hh : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 6 := by omega
    rcases hh with rfl|rfl|rfl|rfl <;> first | omega | have := aux (by omega); omega
  obtain ⟨t,ht⟩ := df
  refine ⟨t,ht,fun l hl dl hz => ?_⟩
  by_cases e2 : l ∣ 2
  · have := hl.1
    have := Nat.le_of_dvd (by decide : 0 < 2) e2
    have : l = 2 := by omega
    subst l
    have hh := Nat.mul_dvd_mul (d2 hz) dl
    rw [← ht] at hh
    have := h.odd
    omega
  by_cases e3 : l ∣ 3
  · have := hl.eq three e3
    subst l
    have hh := Nat.mul_dvd_mul (d3 hz) dl
    rw [← ht] at hh
    have := (h.at_three cop hz).2
    omega
  have hf := (hl.split (ht ▸ factor_right dl g : l ∣ 2*F)).resolve_left e2
  exact e2 (h.prim l hz (hit h.left hl e3 hz hf) (hit h.right hl e3 hz hf))

private theorem no_common (cop : p.Coprime q) (hc : p^3 = q^3+C)
    (hl : Prime l) (dc : l ∣ C) : ¬ l ∣ p ∧ ¬ l ∣ q := by
  have contra (a : l ∣ p) (b : l ∣ q) : False := by
    have := Nat.gcd_eq_one_iff.mp cop l a b
    have := hl.1
    omega
  have cube {n : Nat} (h : l ∣ n^3) : l ∣ n := by
    rw [Nat.pow_succ] at h
    exact (hl.split h).elim (sq hl) id
  constructor
  · intro dp
    apply contra dp
    apply cube
    apply (Nat.dvd_add_left dc).mp
    rw [← hc,Nat.pow_succ]
    exact factor_right dp _
  · intro dq
    apply flip contra dq
    apply cube
    rw [hc,Nat.pow_succ]
    exact Nat.dvd_add (factor_right dq _) dc

private theorem residue_gcd {g v m : Nat} (h : Norms p q z x y F)
    (cop : p.Coprime q) (hc : p^3 = q^3+C)
    (e : 2*F = g*t) (u : ∀ l, Prime l → l ∣ t → ¬ l ∣ z)
    (hz : z = g*v) (hm : C*z = 6*m) (hx : p*x = r+s) :
    Nat.gcd (Nat.gcd t (v*s)) (Nat.gcd (v*r) (v*m)) = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro w h1 h2
  obtain ⟨dw,dvs⟩ := Nat.dvd_gcd_iff.mp h1
  obtain ⟨dvr,dvm⟩ := Nat.dvd_gcd_iff.mp h2
  have tw : 0 < t := by
    have := h.odd
    exact Nat.pos_of_mul_pos_left (show 0 < g*t by rw [← e]; omega)
  have := Nat.pos_of_dvd_of_pos dw tw
  by_cases hw : w = 1
  · exact hw
  obtain ⟨l,hl,dl⟩ := Representative.factor (show 1 < w by omega)
  have dt := Nat.dvd_trans dl dw
  have nz := u l hl dt
  have nv : ¬ l ∣ v := fun dv => nz (hz ▸ factor_right dv g)
  have mul {n : Nat} (d : w ∣ v*n) := (hl.split (Nat.dvd_trans dl d)).resolve_left nv
  have dc := (hl.split (hm ▸ factor_right (mul dvm) 6 : l ∣ C*z)).resolve_right nz
  obtain ⟨np,nq⟩ := no_common cop hc hl dc
  have dx := (hl.split (hx ▸ Nat.dvd_add (mul dvr) (mul dvs) : l ∣ p*x)).resolve_left np
  have hh : l ∣ 4*(p*F) := by
    rw [show 4*(p*F) = (2*p)*(2*F) by grind,e]
    exact factor_right (factor_right dt _) _
  rw [← h.left,Nat.pow_two x] at hh
  have dq := sq hl ((Nat.dvd_add_right (factor_right (factor_left dx x) 3)).mp hh)
  exact False.elim (nz ((hl.split dq).resolve_left nq))

private theorem expanded {g v m : Nat} (h : Norms p q z x y F) (cop : p.Coprime q)
    (hc : p^3 = q^3+C) (e : 2*F = g*t) (u : ∀ l, Prime l → l ∣ t → ¬ l ∣ z)
    (hz : z = g*v) (hm : C*z = 6*m) (hx : p*x = r+s) (hy : q*y+s = r) :
    Nat.gcd (6*r) (C*z) * Nat.gcd (6*s) (C*z) = 6*g*C := by
  have ab : (6*r)*(6*s) = 6*g*C*t := by
    have h1 := h.left
    have h2 := h.right
    have h3 := congrArg (p^2 * ·) h1
    have h4 := congrArg (q^2 * ·) h2
    have hr := congrArg (· ^2) hx
    rw [← hy] at hr ⊢
    have he := congrArg (C * ·) e
    have hj := congrArg (F * ·) hc
    clear h cop u hm hz h1 h2 e hc hx hy
    grind
  have gg := residue_gcd h cop hc e u hz hm hx
  rw [← Nat.gcd_mul_left,← Nat.gcd_mul_right,← Nat.gcd_mul_right,ab,
    show C*z*(6*s) = 6*g*C*(v*s) by rw [hz]; grind,
    show 6*r*(C*z) = 6*g*C*(v*r) by rw [hz]; grind,
    show C*z*(C*z) = 6*g*C*(v*m) by
      calc
        _ = C*(g*v)*(6*m) := by rw [← hz,← hm]
        _ = _ := by grind,
    Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left,gg,Nat.mul_one]

/-- The two branches share exactly the prescribed product.
Here r and s are (px+qy)/2 and (px-qy)/2. -/
theorem Norms.product (h : Norms p q z x y F) (cop : p.Coprime q)
    (hc : p^3 = q^3+C) (hm : 6 ∣ C*z) (hx : p*x = r+s) (hy : q*y+s = r) :
    Nat.gcd (3*(p*x+q*y)) (C*z) * Nat.gcd (3*(p*x-q*y)) (C*z) =
      6*Nat.gcd 6 z*C := by
  obtain ⟨t,e,u⟩ := h.strip cop
  obtain ⟨v,hz⟩ := Nat.gcd_dvd_right 6 z
  obtain ⟨m,hm⟩ := hm
  rw [show 3*(p*x+q*y) = 6*r by omega, show 3*(p*x-q*y) = 6*s by omega]
  exact expanded h cop hc e u hz hm hx hy

def Product (s t x y : Nat) : Prop :=
  let p := num s t
  let q := num t s
  let z := Nat.gcd s t
  let C := p^3-q^3
  Nat.gcd (3*(p*x+q*y)) (C*z) * Nat.gcd (3*(p*x-q*y)) (C*z) =
    6*Nat.gcd 6 z*C

theorem chart (ha : Pair x t b a) (hc : Pair y s d c)
    (pr : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (hs : t < s) (hxy : y ≤ x) (h6 : 6 ∣ s-t)
    (he : t*(3*x^2+t^2) = s*(3*y^2+s^2)) : Product s t x y := by
  let p := num s t
  let q := num t s
  let z := Nat.gcd s t
  have hz : 0 < z := Nat.gcd_pos_of_pos_left _ (by omega)
  have ep : s = p*z := (Nat.mul_comm z p).symm ▸ (restore_num s t).symm
  have eq : t = q*z := by unfold z q; rw [Nat.mul_comm,Nat.gcd_comm,restore_num]
  have cop : p.Coprime q := by
    apply Nat.eq_of_mul_eq_mul_right hz
    rw [← Nat.gcd_mul_right,← ep,← eq,Nat.one_mul]
  have lt := Nat.lt_of_mul_lt_mul_right (show q*z < p*z by omega)
  have h : q*(3*x^2+(q*z)^2) = p*(3*y^2+(p*z)^2) := by
    rw [eq,ep,Nat.mul_right_comm q,Nat.mul_right_comm p] at he
    exact Nat.eq_of_mul_eq_mul_right hz he
  obtain ⟨f,n⟩ := norms (eq ▸ ha) (ep ▸ hc) pr cop (by omega) h
  have hp := Nat.pow_le_pow_left (Nat.le_of_lt lt) 3
  let C := p^3-q^3
  have ec : p^3 = q^3+C := (Nat.add_sub_of_le hp).symm
  have div : 6 ∣ C*z := by
    have e : C*z = (s-t)*(p^2+p*q+q^2) := by
      have hh := Nat.sub_add_cancel (Nat.le_of_lt hs)
      rw [ep,eq] at hh
      rw [ep,eq]
      have h1 := congrArg (· * (p^2+p*q+q^2)) hh
      have h2 := congrArg (· * z) ec
      clear ha hc ec he pr h6 hs n cop h hp lt hxy hh ep eq hz
      grind
    rw [e]; exact factor_left h6 _
  have ea : p*x+p*t = 2*(p*b) := by
    rw [← Nat.mul_add,show x+t = 2*b by unfold Pair at ha; omega,Nat.mul_left_comm]
  have eb : q*y+q*s = 2*(q*d) := by
    rw [← Nat.mul_add,show y+s = 2*d by unfold Pair at hc; omega,Nat.mul_left_comm]
  have et : p*t = q*s := by rw [eq,ep,Nat.mul_left_comm]
  have xy : q*y ≤ p*x := Nat.mul_le_mul (Nat.le_of_lt lt) hxy
  have equal : p*x = q*y+(p*b-q*d)+(p*b-q*d) := by
    omega
  exact n.product (r := q*y+(p*b-q*d)) (s := p*b-q*d) cop ec div equal rfl

private theorem mod_six (v : Nat) : v^3%6 = v%6 := by
  rw [Nat.pow_mod]
  have : v%6 = 0 ∨ v%6 = 1 ∨ v%6 = 2 ∨ v%6 = 3 ∨ v%6 = 4 ∨ v%6 = 5 := by omega
  rcases this with h|h|h|h|h|h <;> rw [h]

theorem six_gap (he : a^3+b^3 = c^3+d^3) : 6 ∣ c+d-(a+b) := by
  have := congrArg (· % 6) he
  simp only [Nat.add_mod (a^3),Nat.add_mod (c^3),mod_six] at this
  omega

private theorem diff_chart (ha : a < c) (hb : d < b) (hs : a+b < c+d)
    (he : a^3+b^3 = c^3+d^3) (pr : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (hxy : a+c ≤ b+d) : Product (c-a) (b-d) (b+d) (c+a) := by
  have h6 := six_gap he
  have pr' : Nat.gcd (Nat.gcd d b) (Nat.gcd a c) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro l ld la
    obtain ⟨hd,hb⟩ := Nat.dvd_gcd_iff.mp ld
    obtain ⟨ha,hc⟩ := Nat.dvd_gcd_iff.mp la
    exact Nat.gcd_eq_one_iff.mp pr l (Nat.dvd_gcd ha hb) (Nat.dvd_gcd hc hd)
  apply chart (a := d) (b := b) (c := a) (d := c) (.inl ⟨rfl,by omega⟩)
    (.inl ⟨rfl,by omega⟩) pr' (by omega) (by omega) (by omega)
  have bd : b-d+d = b := by omega
  have ca : c-a+a = c := by omega
  grind

/-- All six inverse rotations of any primitive positive collision satisfy
the three complementary denominator products, including at 2 and 3. -/
theorem all_charts {w : Quad} (hw : Good w.b w) (pr : Rotation.gcd w = 1) :
    Product (w.c+w.d) (w.a+w.b) (w.b-w.a) (w.d-w.c) ∧
    Product (w.c-w.a) (w.b-w.d) (w.b+w.d) (w.c+w.a) ∧
    Product (w.d-w.a) (w.b-w.c) (w.b+w.c) (w.d+w.a) := by
  obtain ⟨_,ac,cd,db,_,he⟩ := hw
  have hs := gap ac cd db he
  refine ⟨?_,diff_chart ac db hs he pr (by omega),?_⟩
  · apply chart (a := w.a) (b := w.b) (c := w.c) (d := w.d)
      (.inr ⟨by omega,by omega⟩) (.inr ⟨by omega,by omega⟩) pr hs (by omega) (six_gap he)
    have ab : w.b-w.a+w.a = w.b := by omega
    have dc : w.d-w.c+w.c = w.d := by omega
    grind
  · apply diff_chart (by omega) (by omega) (by omega) (by rw [he,Nat.add_comm (w.c^3)]) _ (by omega)
    rw [Nat.gcd_comm w.d]
    exact pr

end Erdos1206.Complement
