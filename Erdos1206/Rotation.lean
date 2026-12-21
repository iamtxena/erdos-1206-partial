import Erdos1206.Narrow

/-!
Conics of variable slope. Use X + Y√(-3) of norm p q R². Writing
U = p X - q² R and V = p² R - q X, the four raw coordinates are
U ± 3 p Y and V ± 3 q Y. A positive common divisor k may be removed.
We recover the parameters even after this division.
-/

namespace Erdos1206.Rotation
open Collisions

structure Data where
  p : Nat
  q : Nat
  r : Nat
  x : Nat
  y : Nat

def NormEq (f : Data) : Prop :=
  f.x^2 + 3*f.y^2 = f.p*f.q*f.r^2

structure Reduced (f : Data) : Prop where
  qpos : 0 < f.q
  lt : f.q < f.p
  ypos : 0 < f.y
  slope : Nat.gcd f.p f.q = 1
  cop : Nat.gcd f.y f.r = 1

/-- The four formulas as equations over the naturals, without rounding. -/
structure Form (f : Data) (k : Nat) (w : Quad) : Prop where
  pos : 0 < k
  a : k*w.a + f.q^2*f.r + 3*f.p*f.y = f.p*f.x
  c : k*w.c = k*w.a + 6*f.p*f.y
  d : k*w.d + f.q*f.x + 3*f.q*f.y = f.p^2*f.r
  b : k*w.b = k*w.d + 6*f.q*f.y

variable {f g : Data} {k l : Nat} {w : Quad}

private theorem diff {a c u p y : Nat} (ha : a+3*p*y = u) (hc : c = a+6*p*y) :
    c^3 = a^3 + 18*y*p*(u^2 + 3*p^2*y^2) := by
  grind

theorem Form.good (h : Form f k w) (hf : Reduced f) (hn : NormEq f)
    (ha : 0 < w.a) (hcd : w.c ≤ w.d) : Good w.b w := by
  let U := k*w.a + 3*f.p*f.y
  let V := k*w.d + 3*f.q*f.y
  have hp := Nat.lt_trans hf.qpos hf.lt
  have hu : U + f.q^2*f.r = f.p*f.x := by unfold U; have := h.a; omega
  have hv : V + f.q*f.x = f.p^2*f.r := by unfold V; have := h.d; omega
  have he : f.p*(U^2 + 3*f.p^2*f.y^2) = f.q*(V^2 + 3*f.q^2*f.y^2) := by
    unfold NormEq at hn
    grind
  refine ⟨ha,?_,hcd,?_,Nat.le_refl _,?_⟩
  · have := Nat.mul_pos (Nat.mul_pos (show 0 < 6 by decide) hp) hf.ypos
    exact Nat.lt_of_mul_lt_mul_left (by rw [h.c]; omega : k*w.a < k*w.c)
  · have := Nat.mul_pos (Nat.mul_pos (show 0 < 6 by decide) hf.qpos) hf.ypos
    exact Nat.lt_of_mul_lt_mul_left (by rw [h.b]; omega : k*w.d < k*w.b)
  · apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 3) h.pos)
    rw [Nat.mul_add,Nat.mul_add,← Nat.mul_pow,← Nat.mul_pow,← Nat.mul_pow,← Nat.mul_pow,
      diff (u := V) rfl h.b,diff (u := U) rfl h.c]
    grind

theorem Form.sum (h : Form f k w) (hf : Reduced f) :
    k*(f.q*(w.a+w.c)+f.p*(w.d+w.b)) = 2*(f.p^3-f.q^3)*f.r := by
  have := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.le_of_lt hf.lt) 3)
  have u : k*(w.a+w.c)+2*f.q^2*f.r = 2*f.p*f.x := by
    have := h.a
    rw [Nat.mul_add,h.c]
    grind
  have v : k*(w.d+w.b)+2*f.q*f.x = 2*f.p^2*f.r := by
    have := h.d
    rw [Nat.mul_add,h.b]
    grind
  apply Nat.add_right_cancel (m := 2*f.q^3*f.r)
  rw [Nat.mul_add k, Nat.mul_left_comm k f.q, Nat.mul_left_comm k f.p]
  calc
    _ = f.q*(k*(w.a+w.c)+2*f.q^2*f.r) + f.p*(k*(w.d+w.b)) := by
      clear u v this; grind
    _ = f.p*(k*(w.d+w.b)+2*f.q*f.x) := by
      rw [u]; clear u v this; grind
    _ = 2*((f.p^3-f.q^3)+f.q^3)*f.r := by
      rw [v,this]; clear u v this; grind
    _ = _ := by clear u v this; grind

theorem Form.gap (h : Form f k w) :
    k*(w.c-w.a) = 6*f.y*f.p ∧ k*(w.b-w.d) = 6*f.y*f.q := by
  have hc := h.c
  have hb := h.b
  simp only [Nat.mul_sub]
  grind

private theorem scale_gcd {u v t a b : Nat} (hc : Nat.gcd a b = 1)
    (hu : u = t*a) (hv : v = t*b) : Nat.gcd u v = t := by
  rw [hu,hv,Nat.gcd_mul_left,hc,Nat.mul_one]

theorem Form.gap_gcd (h : Form f k w) (hf : Reduced f) :
    k * Nat.gcd (w.c-w.a) (w.b-w.d) = 6*f.y := by
  rw [← Nat.gcd_mul_left]
  exact scale_gcd hf.slope (h.gap).1 (h.gap).2

/-- The raw content divides 6 gcd(Y,p³-q³), so only primes in the
discriminant p³-q³ can require sieving away from 2 and 3. -/
theorem Form.content (h : Form f k w) (hf : Reduced f) :
    k ∣ 6 * Nat.gcd f.y (f.p^3-f.q^3) := by
  let z := f.p^3-f.q^3
  have hy : k ∣ 6*f.y := ⟨_,(h.gap_gcd hf).symm⟩
  have hr : k ∣ 2*z*f.r := ⟨_,(h.sum hf).symm⟩
  have hz : k ∣ 6*z := by
    rw [← Nat.mul_one (6*z),← hf.cop,← Nat.gcd_mul_left]
    apply Nat.dvd_gcd
    · rw [Nat.mul_right_comm]
      exact Nat.dvd_trans hy (Nat.dvd_mul_right _ _)
    · rw [show 6*z*f.r = 3*(2*z*f.r) by grind]
      exact Nat.dvd_trans hr (Nat.dvd_mul_left _ _)
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd hy hz

private theorem recover_pair {a b c d t u : Nat} (ht : 0 < t)
    (h : Nat.gcd a b = 1) (h' : Nat.gcd c d = 1) (ha : t*a = u*c) (hb : t*b = u*d) :
    t = u ∧ a = c ∧ b = d := by
  have he : t = u := by
    rw [← scale_gcd h ha.symm hb.symm]
    exact scale_gcd h' rfl rfl
  subst u
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ht ha,Nat.eq_of_mul_eq_mul_left ht hb⟩

/-- The same ordered output cannot come from different reduced parameters,
even with different choices of the common divisor. -/
theorem Form.unique (h : Form f k w) (hf : Reduced f) (j : Form g l w) (hg : Reduced g) :
    f = g ∧ k = l := by
  obtain ⟨ha,hb⟩ := h.gap
  obtain ⟨hc,hd⟩ := j.gap
  have ht := Nat.mul_pos j.pos (Nat.mul_pos (show 0 < 6 by decide) hf.ypos)
  obtain ⟨hs,hp,hq⟩ := recover_pair (u := k*(6*g.y)) ht hf.slope hg.slope
    (by rw [Nat.mul_assoc,← ha,Nat.mul_assoc k,← hc,Nat.mul_left_comm])
    (by rw [Nat.mul_assoc,← hb,Nat.mul_assoc k,← hd,Nat.mul_left_comm])
  have hy : l*f.y = k*g.y := by grind
  have hj := j.sum hg
  rw [← hp,← hq] at hj
  have hr : l*f.r = k*g.r := by
    have hh := h.sum hf
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (show 0 < 2 by decide)
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hf.lt (by decide : 3 ≠ 0))))
    rw [Nat.mul_left_comm,← hh,Nat.mul_left_comm (2*_) k,← hj,Nat.mul_left_comm]
  obtain ⟨rfl,hy,hr⟩ := recover_pair j.pos hf.cop hg.cop hy hr
  have hx : f.x = g.x := by
    have ha := j.a
    rw [← hp,← hq,← hy,← hr,h.a] at ha
    exact Nat.eq_of_mul_eq_mul_left (Nat.lt_trans hf.qpos hf.lt) ha
  cases f; cases g
  simp_all


/-! ## Recovering the three factors of X + Y√(-3) -/

abbrev Vec := Nat × Nat
abbrev Z := Int × Int

def norm (a : Vec) := a.1^2 + 3*a.2^2
def lift (a : Vec) : Z := (a.1,a.2)
def bar (a : Z) : Z := (a.1,-a.2)
def mul (a b : Z) : Z := (a.1*b.1-3*a.2*b.2,a.1*b.2+a.2*b.1)
def size (a : Z) := a.1^2 + 3*a.2^2

private theorem assoc (a b c : Z) : mul (mul a b) c = mul a (mul b c) := by
  simp only [mul,Prod.mk.injEq]; constructor <;> grind

private theorem comm (a b : Z) : mul a b = mul b a := by
  simp only [mul,Prod.mk.injEq]; constructor <;> grind

private theorem conjugate (a b : Z) : bar (mul a b) = mul (bar a) (bar b) := by
  simp only [mul,bar,Prod.mk.injEq]; constructor <;> grind

private theorem twice (a : Z) : bar (bar a) = a := by simp [bar]

private theorem size_mul (a b : Z) : size (mul a b) = size a * size b := by
  simp only [size,mul]; grind

private theorem size_bar (a : Z) : size (bar a) = size a := by
  simp only [size,bar]; grind

private theorem size_lift (a : Vec) : size (lift a) = (norm a : Int) := by
  simp [size,lift,norm]

-- If a z = b w over Z[√(-3)], taking imaginary parts after multiplying
-- by the conjugate of b z gives a determinant times N(z).
private theorem det (a b z v : Z) (h : mul a z = mul b v) :
    (a.1*b.2-b.1*a.2)*size z = size b*(z.2*v.1-z.1*v.2) := by
  have he := congrArg (fun t => (mul t (bar (mul b z))).2) h
  simp only [mul,bar] at he
  simp only [size]
  grind

private theorem small_product {a b : Vec} {p : Nat} (ha : norm a = p) (hb : norm b = p)
    (hp : 0 < p) : a.1*b.2 < p := by
  unfold norm at ha hb
  have h1 : a.1^2 ≤ p := by omega
  have h2 : b.2^2 < p := by omega
  apply Nat.lt_of_not_ge
  intro h
  have h3 := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow,Nat.pow_two p] at h3
  exact Nat.not_lt_of_ge h3 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
    (Nat.mul_lt_mul_of_pos_left h2 hp))

private theorem det_zero {p m a b : Nat} (h : Nat.gcd p m = 1) (ha : a < p) (hb : b < p)
    (hd : (p : Int) ∣ ((a : Int)-b)*m) : a = b := by
  have aux {x y : Nat} (hle : y ≤ x) (hx : x < p)
      (hd : (p : Int) ∣ ((x : Int)-y)*m) : x = y := by
    rw [← Int.natCast_sub hle, ← Int.natCast_mul, Int.natCast_dvd_natCast] at hd
    have hu : p ∣ x-y := by
      rw [← Nat.mul_one (x-y), ← h, ← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (Nat.dvd_mul_left _ _) hd
    have := Nat.eq_zero_of_dvd_of_lt hu (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx)
    omega
  rcases Nat.le_total b a with hle | hle
  · exact aux hle ha hd
  · apply Eq.symm
    apply aux hle hb
    rw [show ((b : Int)-a)*m = -(((a : Int)-b)*m) by grind]
    exact Int.dvd_neg.mpr hd

private theorem recover_factor {a b : Vec} {p m : Nat} {z v : Z}
    (hp : 0 < p) (ha : norm a = p) (hb : norm b = p) (hz : size z = (m : Int))
    (hc : Nat.gcd p m = 1) (he : mul (lift a) z = mul (lift b) v) : a = b := by
  have h := det _ _ _ _ he
  rw [hz,size_lift,hb] at h
  have hd : a.1*b.2 = b.1*a.2 := by
    apply det_zero hc (small_product ha hb hp) (small_product hb ha hp)
    rw [Int.natCast_mul, Int.natCast_mul]
    exact ⟨_,h⟩
  have h1 : a.1^2*p = b.1^2*p := by
    rw [← hb, show b.1^2*norm b = b.1^2*norm a by rw [ha,hb]]
    have h2 := congrArg (· ^ 2) hd
    unfold norm
    grind
  have h2 := Nat.eq_of_mul_eq_mul_right hp h1
  unfold norm at ha hb
  exact Prod.ext ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h2)
    ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega))

private theorem cancel {a b c : Z} (ha : size a ≠ 0) (h : mul a b = mul a c) :
    b = c := by
  have he := congrArg (mul (bar a)) h
  rw [← assoc,← assoc,show mul (bar a) a = (size a,0) by
    simp only [mul,bar,Prod.mk.injEq,size]; constructor <;> grind] at he
  simp [mul] at he
  exact Prod.ext (Int.eq_of_mul_eq_mul_left ha he.1) (Int.eq_of_mul_eq_mul_left ha he.2)

private theorem unsquare {a b : Vec} (hn : norm a = norm b)
    (h : mul (lift a) (lift a) = mul (lift b) (lift b)) : a = b := by
  have he := congrArg Prod.fst h
  simp only [mul,lift,Int.mul_assoc 3,← Int.natCast_mul,← Nat.pow_two] at he
  unfold norm at hn
  apply Prod.ext
  · apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    omega
  · apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    omega

/-- A factorization by three vectors in the first quadrant. The two
coprimalities isolate the norms of the first and second factors. -/
structure Factors (f : Data) (a b c : Vec) : Prop where
  na : norm a = f.p
  nb : norm b = f.q
  nc : norm c = f.r
  left : Nat.gcd f.p (f.q*f.r^2) = 1
  right : Nat.gcd f.q (f.p*f.r^2) = 1
  eq : mul (mul (lift a) (bar (lift b))) (mul (lift c) (lift c)) = lift (f.x,f.y)

variable {a b c a' b' c' : Vec}

theorem Factors.normEq (e : Factors f a b c) : NormEq f := by
  have h := congrArg size e.eq
  rw [size_mul,size_mul,size_mul,size_bar,size_lift,size_lift,size_lift,size_lift,
    e.na,e.nb,e.nc,← Int.natCast_mul,← Int.natCast_mul,← Int.natCast_mul,
    Int.natCast_inj,← Nat.pow_two] at h
  exact h.symm

theorem Factors.unique (hf : Reduced f) (e : Factors f a b c) (d : Factors f a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hp := Nat.lt_trans hf.qpos hf.lt
  have he := e.eq.trans d.eq.symm
  have h1 := he
  rw [assoc,assoc (lift a')] at h1
  have ha := recover_factor hp e.na d.na (by
    rw [size_mul,size_mul,size_bar,size_lift,size_lift,e.nb,e.nc]
    simp [Nat.pow_two]) e.left h1
  subst a'
  have h2 := congrArg bar he
  simp only [conjugate,twice] at h2
  rw [comm _ (lift b),comm _ (lift b'),assoc,assoc (lift b')] at h2
  have hb := recover_factor hf.qpos e.nb d.nb (by
    rw [size_mul,size_mul,size_bar,size_bar,size_lift,size_lift,e.na,e.nc]
    simp [Nat.pow_two]) e.right h2
  subst b'
  have hn : size (mul (lift a) (bar (lift b))) ≠ 0 := by
    rw [size_mul,size_bar,size_lift,size_lift,e.na,e.nb,← Int.natCast_mul]
    exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hp hf.qpos))
  exact ⟨rfl,rfl,unsquare (e.nc.trans d.nc.symm) (cancel hn he)⟩

/-- Full recovery of the six integer coordinates and the divisor. -/
theorem injective (h : Form f k w) (hf : Reduced f) (e : Factors f a b c)
    (j : Form g l w) (hg : Reduced g) (d : Factors g a' b' c') :
    a = a' ∧ b = b' ∧ c = c' ∧ k = l := by
  obtain ⟨rfl,rfl⟩ := h.unique hf j hg
  obtain ⟨rfl,rfl,rfl⟩ := e.unique hf d
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! ## From parameter counts to primitive collisions -/

def raw (f : Data) : Quad :=
  let a := f.p*f.x - (f.q^2*f.r+3*f.p*f.y)
  let d := f.p^2*f.r - (f.q*f.x+3*f.q*f.y)
  ⟨a,d+6*f.q*f.y,a+6*f.p*f.y,d⟩

def gcd (w : Quad) := Nat.gcd (Nat.gcd w.a w.b) (Nat.gcd w.c w.d)

def output (f : Data) : Quad :=
  let w := raw f
  let k := gcd w
  ⟨w.a/k,w.b/k,w.c/k,w.d/k⟩

private theorem restore (f : Data) : Narrow.dil (gcd (raw f)) (output f) = raw f := by
  let w := raw f
  have h1 : gcd w ∣ Nat.gcd w.a w.b := Nat.gcd_dvd_left _ _
  have h2 : gcd w ∣ Nat.gcd w.c w.d := Nat.gcd_dvd_right _ _
  change Quad.mk (gcd w*(w.a/gcd w)) (gcd w*(w.b/gcd w)) (gcd w*(w.c/gcd w))
    (gcd w*(w.d/gcd w)) = w
  rw [Nat.mul_div_cancel' (Nat.dvd_trans h1 (Nat.gcd_dvd_left _ _)),
    Nat.mul_div_cancel' (Nat.dvd_trans h1 (Nat.gcd_dvd_right _ _)),
    Nat.mul_div_cancel' (Nat.dvd_trans h2 (Nat.gcd_dvd_left _ _)),
    Nat.mul_div_cancel' (Nat.dvd_trans h2 (Nat.gcd_dvd_right _ _))]

theorem normalized (ha : 0 < (raw f).a) (hcd : (raw f).c ≤ (raw f).d) :
    Form f (gcd (raw f)) (output f) ∧ gcd (output f) = 1 ∧
    0 < (output f).a ∧ (output f).c ≤ (output f).d := by
  have hk : 0 < gcd (raw f) := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have he := restore f
  have h1 := congrArg Quad.a he
  have h2 := congrArg Quad.b he
  have h3 := congrArg Quad.c he
  have h4 := congrArg Quad.d he
  simp only [Narrow.dil] at h1 h2 h3 h4
  refine ⟨⟨hk,?_,?_,?_,?_⟩,?_,Nat.pos_of_mul_pos_left (h1.symm ▸ ha),?_⟩
  · rw [h1]; simp only [raw] at ha ⊢; omega
  · rw [h3,h1]; rfl
  · rw [h4]; simp only [raw] at ha hcd ⊢; omega
  · rw [h2,h4]; rfl
  · apply Nat.eq_of_mul_eq_mul_left hk
    have hg (k : Nat) (w : Quad) : gcd (Narrow.dil k w) = k*gcd w := by
      simp only [gcd,Narrow.dil,Nat.gcd_mul_left]
    rw [← hg,he,Nat.mul_one]
  · apply Nat.le_of_mul_le_mul_left _ hk
    rw [h3,h4]
    exact hcd

/-- All dilates have one colour if the normalized bases have a common
multiplicative inverse modulo D. No cancellation property of g is needed. -/
theorem local_dilates {D : Nat} {g : Nat → Nat} (hg : Local.Invariant D g)
    (hw : Good w.b w) (hl : 0 < l) (hh : Narrow.Same D 1 (Narrow.dil l w))
    (t : Nat) (ht : 0 < t) :
    g (t*w.a) = g (t*w.b) ∧ g (t*w.c) = g (t*w.b) ∧ g (t*w.d) = g (t*w.b) := by
  obtain ⟨ha,hac,hcd,hdb,_,_⟩ := hw
  have hb : 0 < w.b := by omega
  have aux (x : Nat) (hx : 0 < x) (hi : l*x%D = 1%D) : g (t*x) = g (t*w.b) := by
    have h1 := hg (t*x) (l*w.b) (Nat.mul_pos ht hx) (Nat.mul_pos hl hb) hh.2.1
    have h2 := hg (t*w.b) (l*x) (Nat.mul_pos ht hb) (Nat.mul_pos hl hx) hi
    rw [← h1,← h2,show t*x*(l*w.b) = t*w.b*(l*x) by grind]
  exact ⟨aux _ ha hh.1,aux _ (by omega) hh.2.2.1,aux _ (by omega) hh.2.2.2⟩

abbrev Input := Data × Vec × Vec × Vec

/-- Rectangular window and common unit conditions on the construction.
This test contains no cube equations. -/
def Admissible (D L N : Nat) (v : Input) :=
  let f := v.1
  Reduced f ∧ Factors f v.2.1 v.2.2.1 v.2.2.2 ∧
  0 < (raw f).a ∧ (raw f).c ≤ (raw f).d ∧
  L < (output f).a ∧ (output f).b ≤ N ∧
  ∃ l, 0 < l ∧ Narrow.Same D 1 (Narrow.dil l (output f))

/-- The arithmetic and geometric restrictions in Admissible suffice to
transfer a lower bound with no multiplicity loss. -/
theorem many {D L N M : Nat} (hc : Blocks.Many (Admissible D L N) M)
    {g : Nat → Nat} (hg : Local.Invariant D g) :
    Blocks.Many (fun w : Quad => Good N w ∧ L < w.a ∧ gcd w = 1 ∧
      ∀ t, 0 < t → g (t*w.a) = g (t*w.b) ∧ g (t*w.c) = g (t*w.b) ∧
        g (t*w.d) = g (t*w.b)) M := by
  apply hc.map (fun v => output v.1)
  · rintro ⟨f,a,b,c⟩ ⟨hf,he,ha,hcd,hL,hN,l,hl,hh⟩
    obtain ⟨h,hp,ha',hcd'⟩ := normalized ha hcd
    have hw := h.good hf he.normEq ha' hcd'
    have hd := local_dilates hg hw hl hh
    obtain ⟨h1,h2,h3,h4,_,h5⟩ := hw
    exact ⟨⟨h1,h2,h3,h4,hN,h5⟩,hL,hp,hd⟩
  · rintro ⟨f,a,b,c⟩ ⟨hf,he,ha,hcd,_⟩ ⟨f',a',b',c'⟩ ⟨hf',he',ha',hcd',_⟩ ho
    have h : Form f (gcd (raw f)) (output f) := (normalized ha hcd).1
    have h' : Form f' (gcd (raw f')) (output f') := (normalized ha' hcd').1
    change output f = output f' at ho
    rw [← ho] at h'
    have h1 : f = f' := (h.unique hf h' hf').1
    have h2 : a = a' ∧ b = b' ∧ c = c' ∧ _ := injective h hf he h' hf' he'
    rw [h1,h2.1,h2.2.1,h2.2.2.1]

end Erdos1206.Rotation
