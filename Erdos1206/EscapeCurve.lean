import Erdos1206.ClosureFactors

/-! Primitive obstructions lie on ternary cubics even at nonsquarefree moduli.
For the prime-only case, we also give a square test valid on every lattice
line away from the origin, including directions annihilating the binary form. -/
namespace Erdos1206.PrefixTree.EscapeCurve
open Sieve Eisenstein SharedPrime ClosureFactors

variable {p d w h : Nat} {X r l a b : E} {x y u v s : Int}

private theorem div_mul {Y : E} (h : Div p X) : Div p (mul X Y) :=
  ⟨Int.dvd_sub (Int.dvd_mul_of_dvd_left h.1) (Int.dvd_mul_of_dvd_left h.2),
   Int.dvd_sub (Int.dvd_add (Int.dvd_mul_of_dvd_left h.1)
     (Int.dvd_mul_of_dvd_left h.2)) (Int.dvd_mul_of_dvd_left h.2)⟩

private theorem first_unit (hp : Prime p) (dv : (p:Int) ∣ norm X)
    (unit : ¬Div p X) : ¬ (p:Int) ∣ X.1 := by
  intro m
  have n : (p:Int) ∣ X.2*X.2 := by
    rw [show X.2*X.2 = norm X - X.1*(X.1-X.2) by unfold norm; grind]
    exact Int.dvd_sub dv (Int.dvd_mul_of_dvd_left m)
  rw [Int.ofNat_dvd_left,Int.natAbs_mul] at n
  exact unit ⟨m,Int.ofNat_dvd_left.mpr ((hp.split n).elim id id)⟩

private theorem third_mul (a b : E) : third (mul a b) = mul (third a) (third b) := by
  simp only [third,mul,Prod.mk.injEq]
  constructor <;> grind

/-- Strip a cube of norm d³. A common rational prime in the extracted
coordinates would already have divided both input coordinates. -/
theorem extract_all (pd : 0 < d) (dv : (d:Int)^3 ∣ norm X)
    (unit : ∀ p, Prime p → p ∣ d → ¬Div p X) :
    ∃ r l : E, norm r = d ∧ X = mul (third r) l ∧ ∀ p, Prime p → ¬Div p r := by
  suffices ∃ r l : E, norm r = d ∧ X = mul (third r) l by
    obtain ⟨r,l,n,e⟩ := this
    refine ⟨r,l,n,e,fun p hp bad => ?_⟩
    have m := bad.norm_sq
    rw [n,← Int.natCast_pow,Int.natCast_dvd_natCast] at m
    apply unit p hp (Nat.dvd_trans (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _) m)
    rw [e]
    exact div_mul (div_mul bad)
  induction d using Nat.strongRecOn generalizing X with
  | ind d ih =>
    by_cases one : d = 1
    · exact ⟨(1,0),X,by simp [norm,one],by simp [third,mul]⟩
    obtain ⟨p,hp,pd'⟩ := Representative.factor (show 1 < d by omega)
    have cd : (p:Int)^3 ∣ norm X := Int.dvd_trans
      (by rw [← Int.natCast_pow,← Int.natCast_pow,Int.natCast_dvd_natCast]
          exact (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mpr pd') dv
    have fd : (p:Int) ∣ norm X := Int.dvd_trans
      (by rw [Int.pow_succ]; exact Int.dvd_mul_left _ _) cd
    obtain ⟨a,Y,n,e⟩ := extract hp (first_unit hp fd (unit p hp pd')) cd
    obtain ⟨k,ek⟩ := pd'
    have pk := Nat.pos_of_mul_pos_left (show 0 < p*k by rwa [← ek])
    have lt : k < d := by
      rw [ek]; simpa using Nat.mul_lt_mul_of_pos_right hp.1 pk
    have yd : (k:Int)^3 ∣ norm Y := by
      have np : norm (third a) = (p:Int)^3 := by rw [third,norm_mul,norm_mul,n]; grind
      rw [e,norm_mul,np,ek,Int.natCast_mul,Int.mul_pow] at dv
      exact Int.dvd_of_mul_dvd_mul_left
        (Int.pow_ne_zero (show (p:Int) ≠ 0 by have := hp.1; omega)) dv
    have yu : ∀ q, Prime q → q ∣ k → ¬Div q Y := by
      intro q hq qk hy
      apply unit q hq (Nat.dvd_trans qk ⟨p,by rw [ek,Nat.mul_comm]⟩)
      rw [e,emul_comm]
      exact div_mul hy
    obtain ⟨b,l,m,f⟩ := ih k lt pk yd yu
    exact ⟨mul a b,l,by rw [norm_mul,n,m,ek,Int.natCast_mul],
      by rw [e,f,third_mul,emul_assoc]⟩

/-- Here the signed coefficient s is a divisor of the small cube sum.
All three coordinates are jointly primitive, even the first two alone. -/
theorem bad_curve (bad : ThinCopies.Bad h w) (big : ∀ p, Prime p → p ∣ w → 5 ≤ p) :
    ∃ u v s : Int, ∃ r l : E, ∃ c d : Nat,
      u.natAbs ≤ h ∧ v.natAbs ≤ h ∧ s*norm l = u^3+v^3 ∧ s*norm l ≠ 0 ∧
      c*d = w ∧ d^3 ≤ 3*(h+1)^2*w^2 ∧ norm r = d ∧
      (∀ p, Prime p → ¬Div p r) ∧ form l r = s*(c:Int)^3 ∧
      (∀ p, Prime p → p ∣ d → p%3 ≠ 2) := by
  obtain ⟨u,v,x,y,hu,hv,pm,bx,by',pr,eq⟩ := bad_signed bad
  have pw := Nat.lt_trans Nat.zero_lt_one bad.1
  obtain ⟨k⟩ := encode (m := (u^3+v^3).natAbs) pw big pr
    (by rw [eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast])
  have kd : k.d ∣ w := ⟨k.c,by rw [Nat.mul_comm,k.modulus]⟩
  have pd := Nat.pos_of_dvd_of_pos kd pw
  have dv : (k.d:Int)^3 ∣ norm (x,y) := by
    rw [← Int.natCast_pow,Int.ofNat_dvd_left]
    exact ⟨k.t,k.quadratic⟩
  obtain ⟨r,l,n,e,f⟩ := extract_all pd dv fun p hp dp div =>
    pr p hp (Nat.dvd_trans dp kd) (Int.ofNat_dvd_left.mp div.1) (Int.ofNat_dvd_left.mp div.2)
  have sl : (k.c:Int)^3 ∣ x+y := by
    rw [← Int.natCast_pow,Int.ofNat_dvd_left]
    exact ⟨k.s,k.linear⟩
  obtain ⟨s,hs⟩ := sl
  have fac : norm (x,y) = (k.d:Int)^3 * norm l := by
    rw [e,third,norm_mul,norm_mul,norm_mul,n]; grind
  have bal : s*norm l = u^3+v^3 := by
    apply Int.eq_of_mul_eq_mul_left (show (w:Int)^3 ≠ 0 from Int.pow_ne_zero (by omega))
    rw [← eq,show x^3+y^3 = (x+y)*norm (x,y) by simp only [norm]; grind,hs,fac,
      show (w:Int) = (k.c:Int)*k.d by rw [← Int.natCast_mul,k.modulus]]
    grind
  exact ⟨u,v,s,r,l,k.c,k.d,hu,hv,bal,by omega,k.modulus,(k.size pm bx by').1,n,f,
    by rw [form,← e,Int.mul_comm s]; exact hs,k.split⟩

def test (l : E) (s : Int) (r : E) :=
  12*s*norm l*form l r - 3*s^4

/-- No gcd splitting is necessary. Use the full signed sum as the
lattice modulus, after dropping its part supported on the norm. -/
theorem square (h : norm l * form l r = u^3+v^3) :
    test l (u+v) r = (3*(u+v)*(u-v))^2 := by
  rw [test,Int.mul_assoc (12*(u+v)),h]
  grind

theorem divisor {k : Nat} (h : norm l * form l r = u^3+v^3)
    (dv : k ∣ (u+v).natAbs) (co : k.Coprime (norm l).natAbs) :
    k ∣ (form l r).natAbs := by
  apply co.dvd_of_dvd_mul_left
  rw [← Int.natAbs_mul,h,show u^3+v^3 = (u+v)*norm (u,v) by simp only [norm]; grind,
    Int.natAbs_mul]
  exact Nat.dvd_trans dv (Nat.dvd_mul_right _ _)

theorem prime_test (bad : ThinCopies.Bad h p) (hp : Prime p) (big : 5 ≤ p)
    (rough : h < p) :
    ∃ u v : Int, ∃ l r : E, u.natAbs ≤ h ∧ v.natAbs ≤ h ∧ u+v ≠ 0 ∧
      norm r = p ∧ 0 < norm l ∧ p*(norm l).natAbs ≤ 3*(h+1)^2 ∧
      norm l * form l r = u^3+v^3 ∧ test l (u+v) r = (3*(u+v)*(u-v))^2 := by
  obtain ⟨u,v,x,y,hu,hv,pm,bx,by',pr,eq⟩ := bad_signed bad
  have n : x+y ≠ 0 := by
    intro e
    rw [show x^3+y^3 = 0 by grind] at eq
    exact Int.mul_ne_zero (Int.pow_ne_zero (by omega)) (by omega) eq.symm
  have short : (x+y).natAbs < p^3 := by
    have le := Int.natAbs_add_le x y
    have hh := Nat.mul_le_mul_right p (show h+1 ≤ p by omega)
    rw [Nat.pow_succ,Nat.pow_two]
    have := Nat.mul_le_mul_right (p*p) big
    have := Nat.mul_pos (show 0 < p by omega) (show 0 < p by omega)
    rw [Nat.mul_assoc]
    omega
  have unit : ¬ (p:Int) ∣ x := by
    intro dx
    have py : (p:Int) ∣ y^3 := by
      rw [show y^3 = (p:Int)*((p:Int)^2*(u^3+v^3))-x^3 by grind]
      exact Int.dvd_sub (Int.dvd_mul_right _ _)
        (by rw [Int.pow_succ]; exact Int.dvd_mul_of_dvd_right dx)
    rw [Int.ofNat_dvd_left,Int.natAbs_pow,Nat.pow_succ,Nat.pow_two] at py
    exact pr p hp (Nat.dvd_refl p) (Int.ofNat_dvd_left.mp dx)
      ((hp.split py).elim (fun k => (hp.split k).elim id id) id)
  obtain ⟨z⟩ := reduce hp big unit n short eq
  have bal : norm z.l * form z.l z.r = u^3+v^3 := by
    apply Int.eq_of_mul_eq_mul_left (show (p:Int)^3 ≠ 0 from Int.pow_ne_zero (by omega))
    rw [← eq,← Int.mul_assoc,← z.norm_left,form,← z.left]
    simp only [linSum,norm]
    grind
  have pos := norm_nn z.l
  have pl : 0 < norm z.l := by
    by_cases zero : norm z.l = 0
    · rw [zero,Int.zero_mul] at bal; omega
    omega
  have nz : u+v ≠ 0 := by
    intro h
    have : u^3+v^3 = 0 := by grind
    omega
  refine ⟨u,v,z.l,z.r,hu,hv,nz,z.pr,pl,?_,bal,square bal⟩
  have bound : (norm (x,y)).natAbs ≤ 3*((h+1)*p)^2 := by
    have l := Int.natAbs_add_le (x^2-x*y) (y^2)
    have m := Int.natAbs_sub_le (x^2) (x*y)
    rw [Int.natAbs_pow] at l
    rw [Int.natAbs_pow,Int.natAbs_mul] at m
    have := Nat.pow_le_pow_left bx 2
    have := Nat.pow_le_pow_left by' 2
    have := Nat.mul_le_mul bx by'
    rw [← Nat.pow_two] at this
    simp only [norm]
    omega
  rw [z.norm_left,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Nat.mul_pow] at bound
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) (show 0 < p by omega))
  rw [Nat.pow_succ p 2] at bound
  grind

private theorem agree (f g : Cubic) (e : Int)
    (h : ∀ t : Int, e*f.eval t 1 = g.eval t 1) : e^4*f.disc = g.disc := by
  apply Cubic.disc_eq
  intro x y
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h (-1)
  simp only [Cubic.eval] at h0 h1 h2 h3 ⊢
  have hd : e*f.d = g.d := by grind
  have ha : e*f.a = g.a := by grind
  have hb : e*f.b = g.b := by grind
  have hc : e*f.c = g.c := by grind
  grind

/-- This includes the quadratic case when form l a vanishes. Clearing
denominators allows any affine square over the rationals. -/
theorem nonsquare (detab : det a b ≠ 0) (nl : norm l ≠ 0) (ns : s ≠ 0)
    {k : Int} (nk : k ≠ 0) (A B : Int) :
    ¬∀ t : Int, k^2 * test l s (lin a b (t,1)) = (A*t+B)^2 := by
  intro h
  let g : Cubic := ⟨0,A^2,2*A*B,B^2+3*(k*s^2)^2⟩
  let e := k^2*12*s*norm l
  have eq : e^4*((leftForm l).pull a b).disc = g.disc := by
    apply agree
    intro t
    rw [Cubic.eval_pull,left_eval]
    have ht := h t
    simp only [test,Eisenstein.lin,add,smul] at ht
    simp only [e,g,Cubic.eval]
    grind
  have dg : g.disc = -12*(A^3*k*s^2)^2 := by simp only [Cubic.disc,g]; grind
  rw [Cubic.disc_pull,left_disc,dg] at eq
  have el : e ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero
    (Int.mul_ne_zero (Int.pow_ne_zero nk) (by decide)) ns) nl
  have ll : e^4*(det a b^6*(729*norm l^2)) = 729*(e^2*det a b^3*norm l)^2 := by grind
  rw [ll] at eq
  have nz := Int.mul_ne_zero (Int.mul_ne_zero (Int.pow_ne_zero el (m := 2))
    (Int.pow_ne_zero detab (m := 3))) nl
  have := Int.sq_nonneg (A^3*k*s^2)
  have := Int.sq_nonneg (e^2*det a b^3*norm l)
  have := Int.pow_ne_zero nz (m := 2)
  omega

end Erdos1206.PrefixTree.EscapeCurve
