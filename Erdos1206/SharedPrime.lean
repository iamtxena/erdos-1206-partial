import Erdos1206.PrimeLinks
import Erdos1206.CubeFactors

/-!
Two entries with a common prime p. Write the signed equation as
x³+y³ = p³(u³+v³), with p not dividing x and 0 < |x+y| < p³.
Extract a cube in the Eisenstein ring, then split the two remaining norms.
The same integral parameters give both a cubic surface and a square test.
-/
namespace Erdos1206.SharedPrime
open Sieve Eisenstein

def linSum (z : E) := z.1 + z.2
def third (z : E) := mul z (mul z z)
def form (l z : E) := linSum (mul (third z) l)

variable {p : Nat} {x y u v : Int} {w a b : E}

private theorem prime_mul (hp : Prime p) {s t : Int}
    (h : (p : Int) ∣ s*t) : (p : Int) ∣ s ∨ (p : Int) ∣ t := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  exact (hp.split h).imp Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr

private theorem product_bar (w : E) : mul w (bar w) = (norm w, 0) := by
  simp only [mul,bar,norm,Prod.mk.injEq]
  constructor <;> grind

private theorem factor (x y : Int) : x^3+y^3 = (x+y)*norm (x,y) := by
  simp only [norm]
  grind

/-- All three powers go into the quadratic factor. -/
theorem norm_dvd (hp : Prime p) (large : 5 ≤ p) (unit : ¬ (p:Int) ∣ x)
    (nz : x+y ≠ 0) (short : (x+y).natAbs < p^3)
    (eq : x^3+y^3 = (p:Int)^3*(u^3+v^3)) :
    (p:Int)^3 ∣ norm (x,y) := by
  have cop {z : Int} (h : ¬ (p:Int) ∣ z) : (p^3).Coprime z.natAbs := by
    apply Nat.Coprime.pow_left
    exact Nat.gcd_eq_one_iff.mpr fun d hd hz =>
      (hp.2 d hd).resolve_right (fun e => h (Int.ofNat_dvd_left.mpr (e ▸ hz)))
  rw [factor x y] at eq
  have hd : p^3 ∣ (x+y).natAbs * (norm (x,y)).natAbs := by
    rw [← Int.natAbs_mul,eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.dvd_mul_right _ _
  have hn : (p:Int) ∣ norm (x,y) := by
    apply Classical.byContradiction
    intro h
    exact Nat.not_le_of_lt short (Nat.le_of_dvd (Int.natAbs_pos.mpr nz)
      ((cop h).dvd_of_dvd_mul_right hd))
  have hs : ¬ (p:Int) ∣ x+y := by
    intro h
    have d : (p:Int) ∣ 3*(x*x) := by
      rw [show 3*(x*x) = norm (x,y)+(x+y)*(2*x-y) by simp only [norm]; grind]
      exact Int.dvd_add hn (Int.dvd_mul_of_dvd_left h)
    have h3 : ¬ (p:Int) ∣ 3 := fun e => by
      have := Int.le_of_dvd (by decide : (0:Int) < 3) e
      omega
    exact unit ((prime_mul hp ((prime_mul hp d).resolve_left h3)).elim id id)
  rw [← Int.natCast_pow,Int.ofNat_dvd_left]
  exact (cop hs).dvd_of_dvd_mul_left hd

private theorem bez_unit (hp : Prime p) (h : Bez a b)
    (ha : (p:Int) ∣ norm a) (hb : Div p b) : False := by
  obtain ⟨i,j,e⟩ := h
  have hd : (p:Int) ∣ norm (mul a i) := by rw [norm_mul]; exact Int.dvd_mul_of_dvd_left ha
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hb
  generalize mul a i = z at e hd
  simp only [add,mul,Prod.mk.injEq] at e
  let c := s*j.1-t*j.2
  let d := s*j.2+t*j.1-t*j.2
  have e1 : z.1 = 1-p*c := by unfold c; grind
  have e2 : z.2 = -((p:Int)*d) := by unfold d; grind
  have bad : (p:Int) ∣ 1 := by
    obtain ⟨r,hr⟩ := hd
    refine ⟨r+2*c-d-p*(c^2-c*d+d^2),?_⟩
    simp only [norm,e1,e2] at hr
    grind
  have := Int.le_of_dvd (by decide : (0:Int) < 1) bad
  have := hp.1
  omega

/-- The gcd of w with the rational prime has norm p, and after
division the cofactor is coprime to the conjugate factor. -/
theorem prime_factor (hp : Prime p) (unit : ¬ (p:Int) ∣ w.1)
    (hd : (p:Int) ∣ norm w) :
    ∃ r t : E, norm r = p ∧ w = mul r t ∧ Bez t (bar r) := by
  obtain ⟨r,t,s,e,f,c⟩ := split_gcd w (p,0)
  have pn : (p:Int) ≠ 0 := by have := hp.1; omega
  have n : (p:Int)*p = norm r * norm s := by
    rw [← norm_mul,← f]
    simp only [norm]; grind
  have dr : (p:Int) ∣ norm r := by
    by_cases h : (p:Int) ∣ norm r
    · exact h
    rw [e,norm_mul] at hd
    have l : mul (bar r) (p,0) = smul (norm r) s := by rw [f,emul_bar]
    have ds : Div p s := by
      simp only [mul,smul,Prod.mk.injEq] at l
      exact ⟨(prime_mul hp (show (p:Int) ∣ norm r * s.1 from
        ⟨(bar r).1,by grind⟩)).resolve_left h,
        (prime_mul hp (show (p:Int) ∣ norm r * s.2 from
        ⟨(bar r).2,by grind⟩)).resolve_left h⟩
    exact (bez_unit hp c ((prime_mul hp hd).resolve_left h) ds).elim
  have ds : (p:Int) ∣ norm s := by
    by_cases h : (p:Int) ∣ norm s
    · exact h
    have l : mul (bar s) (p,0) = smul (norm s) r := by rw [f,emul_comm r,emul_bar]
    simp only [mul,smul,Prod.mk.injEq] at l
    have l1 := (prime_mul hp (show (p:Int) ∣ norm s * r.1 from
      ⟨(bar s).1,by grind⟩)).resolve_left h
    have l2 := (prime_mul hp (show (p:Int) ∣ norm s * r.2 from
      ⟨(bar s).2,by grind⟩)).resolve_left h
    apply False.elim
    apply unit
    rw [e]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left l1) (Int.dvd_mul_of_dvd_left l2)
  have nr : norm r = p := by
    apply Int.dvd_antisymm (norm_nn r) (by omega) _ dr
    apply Int.dvd_of_mul_dvd_mul_right pn
    rw [n]
    exact Int.mul_dvd_mul (Int.dvd_refl _) ds
  have ne : r ≠ (0,0) := by intro h; rw [h] at nr; simp [norm] at nr; omega
  have es : s = bar r := emul_cancel ne (by rw [← f,product_bar,nr])
  exact ⟨r,t,nr,e,es ▸ c⟩

private theorem another (h : Bez a (bar b)) (hd : norm b ∣ norm a) :
    ∃ z, a = mul b z ∧ Bez z (bar b) := by
  obtain ⟨m,hm⟩ := hd
  have div : ∃ z, a = mul b z := by
    obtain ⟨i,j,e⟩ := h
    have t : bar a = mul (bar b) (add (smul m (mul b i)) (mul (bar a) j)) := by
      have k := congrArg (mul (bar a)) e
      rw [show mul (bar a) (add (mul a i) (mul (bar b) j)) =
        add (mul (bar a) (mul a i)) (mul (bar b) (mul (bar a) j)) by
          simp only [add,mul,Prod.mk.injEq]; constructor <;> grind,emul_bar,hm] at k
      rw [show mul (bar b) (add (smul m (mul b i)) (mul (bar a) j)) =
        add (smul (norm b*m) i) (mul (bar b) (mul (bar a) j)) by
          simp only [add,smul,mul,norm,bar,Prod.mk.injEq]; constructor <;> grind, k]
      simp [mul]
    exact ⟨_,by rw [← bar_bar a,t,bar_mul,bar_bar]⟩
  obtain ⟨z,hz⟩ := div
  rw [hz] at h
  exact ⟨z,hz,h.right⟩

/-- Extract a factor r³ with norm of r equal to p. -/
theorem extract (hp : Prime p) (unit : ¬ (p:Int) ∣ w.1)
    (hd : (p:Int)^3 ∣ norm w) :
    ∃ r l : E, norm r = p ∧ w = mul (third r) l := by
  obtain ⟨m,hm⟩ := hd
  obtain ⟨r,t,n,e,c⟩ := prime_factor hp unit ⟨(p:Int)^2*m,by grind⟩
  have pn : (p:Int) ≠ 0 := by have := hp.1; omega
  rw [e,norm_mul,n] at hm
  have ht : norm t = (p:Int)*((p:Int)*m) := Int.eq_of_mul_eq_mul_left pn (by grind)
  obtain ⟨z,hz,h⟩ := another c ⟨(p:Int)*m,by rw [n,ht]⟩
  rw [hz,norm_mul,n] at ht
  obtain ⟨l,hl,_⟩ := another h ⟨m,by rw [n]; exact Int.eq_of_mul_eq_mul_left pn ht⟩
  exact ⟨r,l,n,by rw [e,hz,hl,third,emul_assoc,emul_assoc]⟩

def other (z w : E) := linSum (mul z w) * norm w

/-- g is the common part of the two norms, e and norm w the reduced ratio.
d may be negative if both signed sums are negative. -/
structure Data (p : Nat) (x y u v : Int) where
  r : E
  l : E
  z : E
  w : E
  e : Nat
  d : Int
  pos : 0 < e
  pr : norm r = p
  left : (x,y) = mul (third r) l
  right : (u,v) = mul z w
  size : norm l = e * norm z
  cop : e.Coprime (norm w).natAbs
  first : form l r = d * norm w
  second : u+v = d * e

theorem Data.surface (t : Data p x y u v) : t.e * form t.l t.r = other t.z t.w := by
  have b : linSum (mul t.z t.w) = t.d * t.e := by rw [← t.right]; exact t.second
  rw [other,t.first,b]
  grind

theorem Data.square (t : Data p x y u v) :
    t.d * (3*(u-v)^2+(t.d*t.e)^2) = 4*norm t.z*form t.l t.r := by
  have n : norm (u,v) = norm t.z * norm t.w := by rw [t.right,norm_mul]
  have h : 3*(u-v)^2+(t.d*t.e)^2 = 4*(norm t.z * norm t.w) := by
    rw [← t.second,← n]; simp only [norm]; grind
  rw [h,t.first]
  grind

theorem Data.norm_left (t : Data p x y u v) :
    norm (x,y) = (p:Int)^3 * norm t.l := by
  rw [t.left,third,norm_mul,norm_mul,norm_mul,t.pr]
  grind

theorem Data.norm_right (t : Data p x y u v) :
    norm (u,v)*t.e = norm t.l * norm t.w := by
  rw [t.right,norm_mul,t.size]
  grind

theorem Data.identity (t : Data p x y u v) :
    x^3+y^3 = (p:Int)^3*(u^3+v^3) := by
  have f : x+y = t.d * norm t.w := by
    rw [← t.first,form,← t.left]; rfl
  rw [factor,factor,t.norm_left,f,t.second,t.size,t.right,norm_mul]
  grind

/-- Algebraic reduction for either orientation of either pair of slots. -/
theorem reduce (hp : Prime p) (large : 5 ≤ p) (unit : ¬ (p:Int) ∣ x)
    (nz : x+y ≠ 0) (short : (x+y).natAbs < p^3)
    (eq : x^3+y^3 = (p:Int)^3*(u^3+v^3)) :
    Nonempty (Data p x y u v) := by
  obtain ⟨r,l,nr,hl⟩ := extract (w := (x,y)) hp unit (norm_dvd hp large unit nz short eq)
  have nx : (x,y) ≠ (0,0) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have pl : 0 < norm l := norm_pos (by intro h; rw [h] at hl; exact nx (by simpa [mul] using hl))
  have pn : (p:Int) ≠ 0 := by omega
  have n : norm (x,y) = (p:Int)^3 * norm l := by
    rw [hl,third,norm_mul,norm_mul,norm_mul,nr]; grind
  rw [factor,factor,n] at eq
  have bal : (x+y)*norm l = (u+v)*norm (u,v) := by
    apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero pn (Int.mul_ne_zero pn pn))
    grind
  have pu : 0 < norm (u,v) := by
    have := norm_nn (u,v)
    have ne := Int.mul_ne_zero nz (Int.ne_of_gt pl)
    rw [bal] at ne
    by_cases h : norm (u,v) = 0
    · simp [h] at ne
    omega
  let g := Nat.gcd (norm l).natAbs (norm (u,v)).natAbs
  let e := (norm l).natAbs/g
  let f := (norm (u,v)).natAbs/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have cp : e.Coprime f := Nat.coprime_div_gcd_div_gcd pg
  have nl : norm l = (g:Int)*e := by
    rw [← Int.natCast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    omega
  have nu : norm (u,v) = (g:Int)*f := by
    rw [← Int.natCast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    omega
  have pe : 0 < e := by
    by_cases h : e = 0
    · rw [h] at nl; simp at nl; omega
    exact Nat.pos_of_ne_zero h
  have ratio : (f:Int)*norm l = (e:Int)*norm (u,v) := by rw [nl,nu]; grind
  obtain ⟨A,B,L,M,na,nb,h1,h2⟩ := split_pair cp pe
    (show l ≠ (0,0) by intro h; rw [h] at pl; contradiction) ratio
  let z := mul L (bar M)
  have hu : (u,v) = mul z B := by rw [h2,emul_assoc,emul_comm B]
  have size : norm l = e*norm z := by
    rw [h1,norm_mul,norm_mul,norm_bar,na]
    simp only [z,norm_mul,norm_bar]; grind
  have rel : (x+y)*e = (u+v)*f := by
    apply Int.eq_of_mul_eq_mul_left (show (g:Int) ≠ 0 by omega)
    rw [nl,nu] at bal
    grind
  have de : (e:Int) ∣ u+v := by
    apply Int.ofNat_dvd_left.mpr
    apply cp.dvd_of_dvd_mul_right
    have a := congrArg Int.natAbs rel
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at a
    rw [← a]; exact Nat.dvd_mul_left _ _
  obtain ⟨d,hd⟩ := de
  rw [Int.mul_comm] at hd
  refine ⟨⟨r,l,z,B,e,d,pe,nr,hl,hu,size,by rw [nb,Int.natAbs_natCast]; exact cp,?_,hd⟩⟩
  rw [form,← hl,linSum,nb]
  apply Int.eq_of_mul_eq_mul_right (show (e:Int) ≠ 0 by omega)
  rw [rel,hd]
  grind

/-- Coefficients in order X³, X²Y, XY², Y³. -/
structure Cubic where
  a : Int
  b : Int
  c : Int
  d : Int

def Cubic.eval (f : Cubic) (x y : Int) :=
  f.a*x^3 + f.b*x^2*y + f.c*x*y^2 + f.d*y^3

def Cubic.disc (f : Cubic) :=
  f.b^2*f.c^2 - 4*f.a*f.c^3 - 4*f.b^3*f.d - 27*f.a^2*f.d^2 + 18*f.a*f.b*f.c*f.d

def leftForm (l : E) : Cubic :=
  ⟨l.1+l.2,3*l.1-6*l.2,3*l.2-6*l.1,l.1+l.2⟩

def rightForm (z : E) : Cubic :=
  ⟨z.1+z.2,-3*z.2,3*z.2,z.1-2*z.2⟩

theorem left_eval (l : E) (x y : Int) : (leftForm l).eval x y = form l (x,y) := by
  simp only [Cubic.eval,leftForm,form,linSum,third,mul]; grind

theorem right_eval (z : E) (x y : Int) : (rightForm z).eval x y = other z (x,y) := by
  simp only [Cubic.eval,rightForm,other,linSum,mul,norm]; grind

theorem left_disc (l : E) : (leftForm l).disc = 729 * (norm l)^2 := by
  simp only [Cubic.disc,leftForm,norm]; grind

theorem right_disc (z : E) : (rightForm z).disc = -27 * (norm z)^2 := by
  simp only [Cubic.disc,rightForm,norm]; grind

/-- The two small slots control the linear factor regardless of the other heights. -/
theorem sum_bound {a b : Int} {S : Nat} (ha : a.natAbs ≤ S) (hb : b.natAbs ≤ S)
    (eq : x^3+y^3 = a^3+b^3) : (x+y).natAbs ≤ 2*S := by
  have f : (x+y)^2 ≤ 4*norm (x,y) := by
    have := Int.sq_nonneg (x-y)
    simp only [norm]; grind
  have nn := norm_nn (x,y)
  have f' : (x+y).natAbs^2 ≤ 4*(norm (x,y)).natAbs := by
    rw [← Int.natAbs_pow]
    have := Int.sq_nonneg (x+y)
    omega
  have h := Nat.mul_le_mul_left (x+y).natAbs f'
  rw [show (x+y).natAbs * (x+y).natAbs^2 = (x+y).natAbs^3 by grind,
    show (x+y).natAbs * (4*(norm (x,y)).natAbs) =
      4*((x+y).natAbs * (norm (x,y)).natAbs) by grind,
    ← Int.natAbs_mul,← factor,eq] at h
  have e := Int.natAbs_add_le (a^3) (b^3)
  rw [Int.natAbs_pow,Int.natAbs_pow] at e
  have := Nat.pow_le_pow_left ha 3
  have := Nat.pow_le_pow_left hb 3
  apply Nat.le_of_not_gt
  intro bad
  have t := Nat.pow_lt_pow_left bad (by decide : 3 ≠ 0)
  rw [Nat.mul_pow] at t
  omega

open Collisions

def HasData (p : Nat) (q : Quad) : Prop :=
  ∃ x y u v : Int, Nonempty (Data p x y u v) ∧ ¬ (p:Int) ∣ x ∧ ¬ (p:Int) ∣ y ∧
    x+y ≠ 0 ∧ [q.a,q.b,q.c,q.d] ⊆
      [x.natAbs,y.natAbs,((p:Int)*u).natAbs,((p:Int)*v).natAbs]

/-- Every mixed row with exactly two p entries has the reduction when
only those two entries are bounded by S and 2S < p³. -/
theorem of_two {S X : Nat} {q : Quad} (hp : Prime p) (large : 5 ≤ p)
    (hg : Good X q) (two : PrimeLinks.multiplicity p q = 2)
    (small : ∀ a ∈ [q.a,q.b,q.c,q.d], p ∣ a → a ≤ S) (lt : 2*S < p^3) :
    HasData p q := by
  have use {x y a b : Int} (unit : ¬ p ∣ x.natAbs) (unit' : ¬ p ∣ y.natAbs)
      (da : p ∣ a.natAbs) (db : p ∣ b.natAbs)
      (ma : a.natAbs ∈ [q.a,q.b,q.c,q.d]) (mb : b.natAbs ∈ [q.a,q.b,q.c,q.d])
      (nz : x+y ≠ 0) (eq : x^3+y^3 = a^3+b^3)
      (sub : [q.a,q.b,q.c,q.d] ⊆ [x.natAbs,y.natAbs,a.natAbs,b.natAbs]) :
      HasData p q := by
    have hs := sum_bound (small _ ma da) (small _ mb db) eq
    obtain ⟨u,rfl⟩ := Int.ofNat_dvd_left.mpr da
    obtain ⟨v,rfl⟩ := Int.ofNat_dvd_left.mpr db
    rw [← Int.ofNat_dvd_left] at unit unit'
    exact ⟨x,y,u,v,reduce hp large unit nz (by omega) (by grind),unit,unit',nz,sub⟩
  obtain ⟨a,b,c,d,h,e⟩ := hg
  have eq := congrArg (fun t : Nat => (t:Int)) e
  push_cast at eq
  by_cases pa : p ∣ q.a <;> by_cases pb : p ∣ q.b <;>
    by_cases pc : p ∣ q.c <;> by_cases pd : p ∣ q.d <;>
    simp [PrimeLinks.multiplicity,pa,pb,pc,pd] at two
  · apply use (x := q.c) (y := q.d) (a := q.a) (b := q.b)
    all_goals (try simp [pa,pb,pc,pd]) <;> grind
  · apply use (x := q.d) (y := -(q.b:Int)) (a := q.a) (b := -(q.c:Int))
    all_goals (try simp [pa,pb,pc,pd]) <;> grind
  · apply use (x := q.c) (y := -(q.b:Int)) (a := q.a) (b := -(q.d:Int))
    all_goals (try simp [pa,pb,pc,pd]) <;> grind
  · apply use (x := q.a) (y := -(q.d:Int)) (a := q.c) (b := -(q.b:Int))
    all_goals (try simp [pa,pb,pc,pd]) <;> grind
  · apply use (x := q.a) (y := -(q.c:Int)) (a := q.d) (b := -(q.b:Int))
    all_goals (try simp [pa,pb,pc,pd]) <;> grind
  · apply use (x := q.a) (y := q.b) (a := q.c) (b := q.d)
    all_goals (try simp [pa,pb,pc,pd]) <;> grind

/-! Excluding lines with nonzero common value on the surface. -/

def Cubic.pull (f : Cubic) (u v : E) : Cubic :=
  ⟨f.eval u.1 u.2,
    3*f.a*u.1^2*v.1+f.b*(u.1^2*v.2+2*u.1*v.1*u.2)+
      f.c*(2*u.1*u.2*v.2+v.1*u.2^2)+3*f.d*u.2^2*v.2,
    3*f.a*u.1*v.1^2+f.b*(v.1^2*u.2+2*u.1*v.1*v.2)+
      f.c*(2*v.1*v.2*u.2+u.1*v.2^2)+3*f.d*u.2*v.2^2,
    f.eval v.1 v.2⟩

theorem Cubic.eval_pull (f : Cubic) (u v : E) (x y : Int) :
    (f.pull u v).eval x y = f.eval (x*u.1+y*v.1) (x*u.2+y*v.2) := by
  simp only [pull,eval]; grind

set_option maxHeartbeats 1500000 in
theorem Cubic.disc_pull (f : Cubic) (u v : E) :
    (f.pull u v).disc = (det u v)^6 * f.disc := by
  simp only [pull,disc,eval,det]
  grind

theorem Cubic.disc_eq {e : Int} {f g : Cubic} (h : ∀ x y, e*f.eval x y = g.eval x y) :
    e^4*f.disc = g.disc := by
  have a := h 1 0
  have d := h 0 1
  have b := h 1 1
  have c := h 1 (-1)
  simp only [eval,Int.mul_add] at a b c d
  have ha : g.a = e*f.a := by grind
  have hb : g.b = e*f.b := by grind
  have hc : g.c = e*f.c := by grind
  have hd : g.d = e*f.d := by grind
  rw [disc,disc,ha,hb,hc,hd]
  grind

/-- On a rational line contained in the surface both projections
have rank at most one, provided the binary forms are nondegenerate. -/
theorem ranks {l z a b u v : E} {e : Int}
    (ne : e ≠ 0) (nl : l ≠ (0,0)) (nz : z ≠ (0,0))
    (h : ∀ x y : Int, e * form l (lin a b (x,y)) = other z (lin u v (x,y))) :
    det a b = 0 ∧ det u v = 0 := by
  have eq : e^4*((leftForm l).pull a b).disc = ((rightForm z).pull u v).disc := by
    apply Cubic.disc_eq
    intro x y
    rw [Cubic.eval_pull,Cubic.eval_pull,left_eval,right_eval]
    exact h x y
  rw [Cubic.disc_pull,Cubic.disc_pull,left_disc,right_disc] at eq
  have s : 729 * (e^2 * det a b ^ 3 * norm l)^2 =
      -27 * (det u v ^ 3 * norm z)^2 := by grind
  have zn (k : Int) (hk : k^2 = 0) : k = 0 :=
    Classical.byContradiction fun g => Int.pow_ne_zero g hk
  have := Int.sq_nonneg (e^2 * det a b ^ 3 * norm l)
  have := Int.sq_nonneg (det u v ^ 3 * norm z)
  have h1 := zn (e^2 * det a b ^ 3 * norm l) (by omega)
  have h2 := zn (det u v ^ 3 * norm z) (by omega)
  constructor
  · exact Classical.byContradiction fun bad =>
      Int.mul_ne_zero (Int.mul_ne_zero (Int.pow_ne_zero ne) (Int.pow_ne_zero bad))
        (Int.ne_of_gt (norm_pos nl)) h1
  · exact Classical.byContradiction fun bad =>
      Int.mul_ne_zero (Int.pow_ne_zero bad) (Int.ne_of_gt (norm_pos nz)) h2

private theorem zero_on_span {z u v : E} {x y : Int} (nz : other z u ≠ 0)
    (r : det u v = 0) (eq : other z (lin u v (x,y)) = 0) :
    lin u v (x,y) = (0,0) := by
  let w := lin u v (x,y)
  have dw : det u w = 0 := by simp only [w,det,lin,add,smul] at r ⊢; grind
  have h : other z w = 0 := eq
  rw [other,Int.mul_eq_zero] at h
  rcases h with l|n
  · have un : linSum (mul z u) ≠ 0 := fun h => nz (by rw [other,h,Int.zero_mul])
    have e : smul (linSum (mul z u)) w = smul (linSum (mul z w)) u := by
      simp only [linSum,mul,smul,Prod.mk.injEq,det] at dw ⊢
      constructor <;> grind
    rw [l] at e
    simp only [smul,Prod.mk.injEq,Int.zero_mul,Int.mul_eq_zero,un,false_or] at e
    exact Prod.ext e.1 e.2
  · exact Classical.byContradiction fun bad => (Int.ne_of_gt (norm_pos bad)) n

/-- No rational line on the cubic surface passes through a point
with nonzero common value. An integral parametrization there always
has a nontrivial kernel. -/
theorem no_line {l z a b u v : E} {e : Int}
    (nz : e * form l a ≠ 0)
    (h : ∀ x y : Int, e * form l (lin a b (x,y)) = other z (lin u v (x,y))) :
    ∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ lin a b (x,y) = (0,0) ∧ lin u v (x,y) = (0,0) := by
  have eq := h 1 0
  simp [lin,smul,add] at eq
  have nu : other z u ≠ 0 := eq ▸ nz
  have ne : e ≠ 0 := fun bad => nz (by rw [bad,Int.zero_mul])
  have nl : l ≠ (0,0) := fun bad => nz (by simp [form,bad,mul,linSum])
  have na : a ≠ (0,0) := fun bad => nz (by simp [form,bad,mul,third,linSum])
  have zne : z ≠ (0,0) := fun bad => nu (by simp [other,bad,mul,linSum])
  obtain ⟨hl,hr⟩ := ranks ne nl zne h
  have ker : ∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ lin a b (x,y) = (0,0) := by
    by_cases h1 : a.1 = 0
    · have h2 : a.2 ≠ 0 := fun hn => na (Prod.ext h1 hn)
      refine ⟨-b.2,a.2,.inr h2,?_⟩
      simp only [lin,add,smul,Prod.mk.injEq,det] at hl ⊢
      constructor <;> grind
    · refine ⟨-b.1,a.1,.inr h1,?_⟩
      simp only [lin,add,smul,Prod.mk.injEq,det] at hl ⊢
      constructor <;> grind
  obtain ⟨x,y,n,k⟩ := ker
  exact ⟨x,y,n,k,zero_on_span nu hr (by rw [← h,k]; simp [form,linSum,mul,third])⟩
end Erdos1206.SharedPrime
