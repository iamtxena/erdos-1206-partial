import Erdos1206.Blocks
import Erdos1206.Collisions

/-!
Local colourings force too many monochromatic collisions for the linear
exception budget. We use a rational conic through a trivial solution,
with two integral parameters. Squarefree dilations keep the map injective.
-/
namespace Erdos1206.Local
open Collisions Blocks

/-- This includes periodic colourings and additive colourings given by
valuations at primes dividing m together with characters on the units. -/
def Invariant (m : Nat) (g : Nat → Nat) :=
  ∀ t x, 0 < t → 0 < x → x % m = 1 % m → g (t*x) = g t

private theorem cancel {m x y : Nat} (h : Nat.gcd m x = 1) (hd : m ∣ x*y) : m ∣ y := by
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
  have := Nat.gcd_eq_one_iff.mp h a (he ▸ Nat.dvd_mul_right a b) ha
  rw [this,Nat.one_mul] at he
  rwa [← he]

private theorem reduced {r s x y : Nat} (hs : Conic.Squarefree s)
    (hc : Nat.gcd x y = 1) (he : r*x^2 = s*y^2) : x = 1 := by
  have cop : Nat.gcd (x*x) y = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro d hd hy
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    have := Nat.gcd_eq_one_iff.mp hc a ha (Nat.dvd_trans (Nat.dvd_mul_right a b) hy)
    have := Nat.gcd_eq_one_iff.mp hc b hb (Nat.dvd_trans (Nat.dvd_mul_left b a) hy)
    grind
  apply hs
  have h : x*x ∣ y*(y*s) := by
    rw [← Nat.mul_assoc,← Nat.pow_two y, Nat.mul_comm (y^2),← he,Nat.pow_two]
    exact Nat.dvd_mul_left _ _
  exact cancel cop (cancel cop h)

/-- Squarefree multiplier and positive square root are both recoverable. -/
private theorem unique {r s x y : Nat} (hr : Conic.Squarefree r) (hs : Conic.Squarefree s)
    (hx : 0 < x) (he : r*x^2 = s*y^2) : r = s ∧ x = y := by
  let d := Nat.gcd x y
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  have h1 : d*(x/d) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : d*(y/d) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : Nat.gcd (x/d) (y/d) = 1 :=
    Nat.eq_of_mul_eq_mul_left hd (by rw [← Nat.gcd_mul_left,h1,h2,Nat.mul_one])
  have he' : r*(x/d)^2 = s*(y/d)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hd)
    rw [Nat.mul_left_comm,← Nat.mul_pow,h1, Nat.mul_left_comm _ s,← Nat.mul_pow,h2,he]
  have hr' := reduced hs hc he'
  have hs' := reduced hr (by rw [Nat.gcd_comm]; exact hc) he'.symm
  rw [hr',Nat.mul_one] at h1
  rw [hs',Nat.mul_one] at h2
  simp only [hr',hs',Nat.one_pow,Nat.mul_one] at he'
  exact ⟨he',h1.symm.trans h2⟩

-- Put l = 20z+u, z = p³w. The outer and inner bases are paired as
-- (a,c) and (d,b) with midpoints l²−3(z²−w²) and p(l²+3(z²−w²))
-- and respective half-differences 6zl and 6pwl.
private def form (p w z u : Nat) : Quad :=
  let l := 20*z+u
  let a := 277*z^2 + 34*z*u + u^2 + 3*w^2
  let d := p*(280*z^2 + 34*z*u + u^2 + 3*(z-w)*(z+w) + 6*(z-w)*l)
  ⟨a,d+12*p*w*l,a+12*z*l,d⟩

private theorem identity (p w z u : Nat) (hw : w ≤ z) (hz : z = p^3*w) :
    let q := form p w z u
    q.a^3+q.b^3 = q.c^3+q.d^3 := by
  have hr := Nat.sub_add_cancel hw
  have he : 280*z^2 + 34*z*u + u^2 + 3*(z-w)*(z+w) + 6*(z-w)*(20*z+u) +
      (3*w^2 + 6*w*(20*z+u)) = (20*z+u)^2 + 3*z^2 := by grind
  simp only [form]
  grind

private theorem proper (p w z u : Nat) (hp : 2 ≤ p) (hpos : 0 < w)
    (hw : w ≤ z) (hu : 0 < u) :
    let q := form p w z u
    0 < q.a ∧ q.a < q.c ∧ q.c ≤ q.d ∧ q.d < q.b := by
  have hz : 0 < z := by omega
  have hl : 0 < 20*z+u := by omega
  have := Nat.pow_pos (n := 2) hu
  have := Nat.pow_le_pow_left hw 2
  have := Nat.mul_pos (Nat.mul_pos (show 0 < 12 by decide) hz) hl
  have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < 12 by decide)
    (show 0 < p by omega)) hpos) hl
  have := Nat.mul_le_mul_right (280*z^2 + 34*z*u + u^2 + 3*(z-w)*(z+w) + 6*(z-w)*(20*z+u)) hp
  simp only [form]
  grind

private theorem height (p w z u : Nat) (hw : w ≤ z) :
    (form p w z u).b ≤ 700*p*(z+u)^2 := by
  have := Nat.mul_le_mul_right (z+w) (Nat.sub_le z w)
  have := Nat.mul_le_mul_left z hw
  have := Nat.mul_le_mul_right (20*z+u) (Nat.sub_le z w)
  have := Nat.mul_le_mul_right (20*z+u) hw
  have h : 280*z^2 + 34*z*u + u^2 + 3*(z-w)*(z+w) + 6*(z-w)*(20*z+u) +
      12*w*(20*z+u) ≤ 700*(z+u)^2 := by grind
  have := Nat.mul_le_mul_left p h
  simp only [form]
  grind

private theorem recover (p w z u : Nat) (hw : w ≤ z) :
    let q := form p w z u
    p*(q.a+q.c)+(q.b+q.d) = 4*p*(20*z+u)^2 ∧ q.c = q.a + 12*z*(20*z+u) := by
  have := Nat.sub_add_cancel hw
  simp only [form]
  grind

private theorem residues (m x w z : Nat) (hw : m ∣ w) (hz : m ∣ z) :
    let q := form (m+1) w z (m*x+1)
    q.a % m = 1 % m ∧ q.b % m = 1 % m ∧ q.c % m = 1 % m ∧ q.d % m = 1 % m := by
  let u := m*x+1
  let l := 20*z+u
  let q := form (m+1) w z u
  have add0 (a b : Nat) (h : m ∣ b) : (a+b)%m = a%m := by
    obtain ⟨i,rfl⟩ := h
    exact Nat.add_mul_mod_self_left _ _ _
  have f (i j : Nat) (h : m ∣ j) : (i*z^2 + 34*z*u + u^2 + j)%m = 1%m := by
    rw [add0 _ _ h,Nat.add_comm _ (u^2)]
    have h1 : m ∣ i*z^2 + 34*z*u := by
      obtain ⟨v,hv⟩ := hz
      exact ⟨i*m*v^2 + 34*v*u, by rw [hv]; grind⟩
    rw [add0 _ _ h1,show u^2 = 1+m*(m*x^2+2*x) by unfold u; grind,
      Nat.add_mul_mod_self_left]
  have ha : q.a%m = 1%m := f 277 _ (by
    obtain ⟨v,hv⟩ := hw
    exact ⟨3*m*v^2,by rw [hv]; grind⟩)
  have hd : q.d%m = 1%m := by
    have h1 : m ∣ 3*(z-w)*(z+w)+6*(z-w)*l := by
      obtain ⟨v,hv⟩ := Nat.dvd_sub hz hw
      exact ⟨3*v*(z+w)+6*v*l,by rw [hv]; grind⟩
    change (m+1)*(280*z^2+34*z*u+u^2+3*(z-w)*(z+w)+6*(z-w)*l)%m = _
    rw [Nat.add_assoc _ (3*(z-w)*(z+w)), Nat.add_mul,Nat.one_mul,Nat.add_comm,
      Nat.add_mul_mod_self_left]
    exact f 280 _ h1
  refine ⟨ha,?_,?_,hd⟩
  · have h : m ∣ 12*(m+1)*w*l := Nat.dvd_trans hw ⟨12*(m+1)*l,by grind⟩
    exact (add0 q.d _ h).trans hd
  · have h : m ∣ 12*z*l := Nat.dvd_trans hz ⟨12*l,by grind⟩
    exact (add0 q.a _ h).trans ha

def constant (m : Nat) := 700*(m+1)*((m+1)^3*m+m+1)^2

theorem constant_pos (m : Nat) : 0 < constant m :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))

private def family (m : Nat) (v : Triple) : Quad :=
  let (t,x,y) := v
  let q := form (m+1) (m*y) ((m+1)^3*(m*y)) (m*x+1)
  ⟨t*q.a,t*q.b,t*q.c,t*q.d⟩

private theorem valid {m H : Nat} {g : Nat → Nat} (hm : 0 < m) (hg : Invariant m g)
    (v : Triple) (hv : Inside H v) :
    let q := family m v
    Good (constant m*H) q ∧ (g q.a = g q.b ∧ g q.c = g q.b ∧ g q.d = g q.b) := by
  obtain ⟨t,x,y⟩ := v
  change 0 < t ∧ _ ∧ 0 < x ∧ 0 < y ∧ t*(max x y)^2 ≤ H at hv
  obtain ⟨ht,_,hx,hy,hH⟩ := hv
  let p := m+1
  let w := m*y
  let z := p^3*w
  let u := m*x+1
  let q := form p w z u
  have hp : 2 ≤ p := by unfold p; omega
  have hw : w ≤ z := Nat.le_mul_of_pos_left w (Nat.pow_pos (Nat.succ_pos _))
  have hr : m ∣ z := Nat.dvd_trans (Nat.dvd_mul_right m y) (Nat.dvd_mul_left w (p^3))
  obtain ⟨ra,rb,rc,rd⟩ := residues m x w z (Nat.dvd_mul_right _ _) hr
  obtain ⟨ha,hac,hcd,hdb⟩ := proper p w z u hp (Nat.mul_pos hm hy) hw (Nat.succ_pos _)
  have he : q.a^3+q.b^3 = q.c^3+q.d^3 := identity p w z u hw rfl
  change (Good _ ⟨t*q.a,t*q.b,t*q.c,t*q.d⟩ ∧ _)
  refine ⟨⟨Nat.mul_pos ht ha,Nat.mul_lt_mul_of_pos_left hac ht,Nat.mul_le_mul_left _ hcd,
    Nat.mul_lt_mul_of_pos_left hdb ht,?_,?_⟩,?_⟩
  · have hu : z+u ≤ (p^3*m+m+1)*max x y := by
      have := Nat.mul_le_mul_left (p^3*m) (Nat.le_max_right x y)
      have := Nat.mul_le_mul_left m (Nat.le_max_left x y)
      have := Nat.le_max_left x y
      unfold u z w
      grind
    have h1 := Nat.le_trans (height p w z u hw) (Nat.mul_le_mul_left (700*p) (Nat.pow_le_pow_left hu 2))
    have h2 := Nat.mul_le_mul_left t h1
    have h3 := Nat.mul_le_mul_left (constant m) hH
    change t*(form p w z u).b ≤ constant m*H
    unfold constant at *
    unfold p at *
    grind
  · change (t*q.a)^3+(t*q.b)^3 = (t*q.c)^3+(t*q.d)^3
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← Nat.mul_add,← Nat.mul_add,he]
  · have ca := hg t q.a ht ha ra
    have cb := hg t q.b ht (by unfold q; omega) rb
    have cc := hg t q.c ht (by unfold q; omega) rc
    have cd := hg t q.d ht (by unfold q; omega) rd
    exact ⟨ca.trans cb.symm,cc.trans cb.symm,cd.trans cb.symm⟩

private theorem parameter_inj {p t t' w w' z z' u u' : Nat}
    (hp : 0 < p) (ht : 0 < t) (hf : Conic.Squarefree t) (hf' : Conic.Squarefree t')
    (hw : w ≤ z) (hw' : w' ≤ z') (hu : 0 < u)
    (eq : let q := form p w z u
          let r := form p w' z' u'
          t*q.a = t'*r.a ∧ t*q.b = t'*r.b ∧ t*q.c = t'*r.c ∧ t*q.d = t'*r.d) :
    t = t' ∧ z = z' ∧ u = u' := by
  let q := form p w z u
  let r := form p w' z' u'
  let l := 20*z+u
  let l' := 20*z'+u'
  have hl : 0 < l := by unfold l; omega
  obtain ⟨ha,hb,hc,hd⟩ := eq
  have hv : t*l^2 = t'*l'^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (show 0 < 4 by decide) hp)
    rw [Nat.mul_left_comm, Nat.mul_left_comm (4*p) t', ← (recover p w z u hw).1,
      ← (recover p w' z' u' hw').1]
    grind
  obtain ⟨rfl,he⟩ := unique hf hf' hl hv
  have hac := Nat.eq_of_mul_eq_mul_left ht ha
  have hcc := Nat.eq_of_mul_eq_mul_left ht hc
  rw [(recover p w z u hw).2,(recover p w' z' u' hw').2,hac] at hcc
  have h : 12*z*l = 12*z'*l' := Nat.add_left_cancel hcc
  rw [← he] at h
  have := Nat.eq_of_mul_eq_mul_right hl h
  unfold l l' at he
  omega

private theorem injective {m H : Nat} (hm : 0 < m) (v : Triple) (hv : Inside H v)
    (v' : Triple) (hv' : Inside H v') (he : family m v = family m v') : v = v' := by
  obtain ⟨t,x,y⟩ := v
  obtain ⟨t',x',y'⟩ := v'
  simp only [Inside] at hv hv'
  simp only [family,Quad.mk.injEq] at he
  have hp := Nat.pow_pos (n := 3) (Nat.succ_pos m)
  obtain ⟨rfl,hz,hu⟩ := parameter_inj (Nat.succ_pos m) hv.1 hv.2.1 hv'.2.1
    (Nat.le_mul_of_pos_left (m*y) hp) (Nat.le_mul_of_pos_left (m*y') hp)
    (Nat.succ_pos (m*x)) he
  have hy := Nat.eq_of_mul_eq_mul_left hm (Nat.eq_of_mul_eq_mul_left hp hz)
  have hx := Nat.eq_of_mul_eq_mul_left hm (Nat.succ.inj hu)
  rw [hx,hy]

/-- At height N = constant(m) * 16^(k+1), the number of ordered
monochromatic collisions is at least k * 16^k, uniformly in g. -/
theorem lower {m : Nat} {g : Nat → Nat} (hm : 0 < m) (hg : Invariant m g) (k : Nat) :
    Many (fun q => Good (constant m*16^(k+1)) q ∧
      (g q.a = g q.b ∧ g q.c = g q.b ∧ g q.d = g q.b)) (k*16^k) :=
  (triples k).map (family m) (valid hm hg) (injective hm)

/-- Representations of n by x²+180w² in a fixed sector give distinct
four-vertex collisions sharing the largest vertex 2n. -/
theorem star {n k : Nat}
    (h : Many (fun v : Nat × Nat =>
      0 < v.2 ∧ 163*v.2 < v.1 ∧ v.1^2+180*v.2^2 = n) k) :
    Many (fun q => Good (2*n) q ∧ q.c < q.d ∧ q.b = 2*n ∧ q.c-q.a = 4*(q.b-q.d)) k := by
  apply h.map (fun v => form 2 v.2 (8*v.2) (v.1-163*v.2))
  · rintro ⟨x,w⟩ ⟨hw,hx,hn⟩
    change 0 < w at hw
    change 163*w < x at hx
    change x^2+180*w^2 = n at hn
    let u := x-163*w
    have hu : 0 < u := Nat.sub_pos_of_lt hx
    have he : x = u+163*w := (Nat.sub_add_cancel (Nat.le_of_lt hx)).symm
    have hz : w ≤ 8*w := by omega
    have hs : 8*w-w = 7*w := by omega
    have hb : (form 2 w (8*w) u).b = 2*n := by
      simp only [form,hs]
      rw [← hn,he]
      grind
    obtain ⟨ha,hac,_,hdb⟩ := proper 2 w (8*w) u (by decide) hw hz hu
    have hd : (form 2 w (8*w) u).c < (form 2 w (8*w) u).d := by
      have := Nat.pow_pos (n := 2) hu
      simp only [form,hs]
      grind
    refine ⟨⟨ha,hac,Nat.le_of_lt hd,hdb,Nat.le_of_eq hb,
      identity 2 w (8*w) u hz rfl⟩,hd,hb,?_⟩
    simp only [form,Nat.add_sub_cancel_left]
    grind
  · rintro ⟨x,w⟩ ⟨_,hx,_⟩ ⟨y,v⟩ ⟨_,hy,_⟩ eq
    change 163*w < x at hx
    change 163*v < y at hy
    have sf : Conic.Squarefree 1 := by
      intro i hi
      exact Nat.dvd_one.mp (Nat.dvd_trans (Nat.dvd_mul_right _ _) hi)
    have hv := parameter_inj (p := 2) (t := 1) (t' := 1)
      (w := w) (z := 8*w) (w' := v) (z' := 8*v) (u := x-163*w) (u' := y-163*v)
      (by decide) (by decide) sf sf (by omega) (by omega) (Nat.sub_pos_of_lt hx)
    simp only at eq
    obtain ⟨_,e,f⟩ := hv (by rw [eq]; exact ⟨rfl,rfl,rfl,rfl⟩)
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end Erdos1206.Local
