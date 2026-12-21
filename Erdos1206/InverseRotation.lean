import Erdos1206.ExactSlopes
import Erdos1206.Labels

/-!
The second conic chart has an inverse rotation on every primitive
collision. No coprimality hypotheses on three auxiliary norm factors
are needed here. If k is the divisor in Form, stripping gcd(k,6) gives
a usable modulus K, including at the primes 2 and 3.
-/
namespace Erdos1206.Rotation
open Collisions

variable {w : Quad} {p q z x y C : Nat}

/-- The conic equation in the difference chart. -/
theorem difference_conic (he : w.a^3+w.b^3 = w.c^3+w.d^3)
    (hz : 0 < z) (hc : w.c = w.a+z*p) (hb : w.b = w.d+z*q)
    (hs : x = w.b+w.d) (ht : y = w.c+w.a) (hC : p^3 = q^3+C) :
    3*q*x^2 = 3*p*y^2+C*z^2 := by
  apply Nat.eq_of_mul_eq_mul_left hz
  rw [hc,hb] at he
  rw [hs,ht,hc,hb]
  grind

/-- The norm identity before reducing the rotation. -/
theorem inverse_norm (h : 3*q*x^2 = 3*p*y^2+C*z^2) (hC : p^3 = q^3+C) :
    (3*(q^2*x+p^2*y))^2 + 3*(C*z)^2 = p*q*(3*(p*x+q*y))^2 := by
  have hh := congrArg (3*C * ·) h
  grind

private theorem scale_content {t n : Nat} (pr : gcd w = 1)
    (a : t ∣ n*w.a) (b : t ∣ n*w.b) (c : t ∣ n*w.c) (d : t ∣ n*w.d) : t ∣ n := by
  have h := Nat.dvd_gcd (Nat.dvd_gcd a b) (Nat.dvd_gcd c d)
  unfold gcd at pr
  simp only [Nat.gcd_mul_left,pr,Nat.mul_one] at h
  exact h

private theorem reduce_inverse {X Y R : Nat} (hp : 0 < C) (hy : 0 < Y) (hr : 0 < R)
    (pr : gcd w = 1) (hq : 0 < q) (hl : q < p) (cop : p.Coprime q)
    (norm : X^2+3*Y^2 = p*q*R^2)
    (a : 6*C*w.a+q^2*R+3*p*Y = p*X)
    (b : 6*C*w.b = 6*C*w.d+6*q*Y)
    (c : 6*C*w.c = 6*C*w.a+6*p*Y)
    (d : 6*C*w.d+q*X+3*q*Y = p^2*R) :
    ∃ (f : Data) (k : Nat), Form f k w ∧ Reduced f ∧ NormEq f ∧
      0 < f.r ∧ f.p = p ∧ f.q = q ∧ Nat.gcd R Y * k = 6*C := by
  generalize he : Nat.gcd R Y = t
  have ht := he ▸ Nat.gcd_pos_of_pos_left Y hr
  obtain ⟨r,er⟩ : t ∣ R := he ▸ Nat.gcd_dvd_left _ _
  obtain ⟨s,es⟩ : t ∣ Y := he ▸ Nat.gcd_dvd_right _ _
  have tx : t ∣ X := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply (Nat.dvd_add_left (show t^2 ∣ 3*Y^2 from ⟨3*s^2,by rw [es]; grind⟩)).mp
    rw [norm,er]
    exact ⟨p*q*r^2,by grind⟩
  have tr : t ∣ R := ⟨_,er⟩
  have ty : t ∣ Y := ⟨_,es⟩
  have ta : t ∣ 6*C*w.a := by
    apply (Nat.dvd_add_left (Nat.dvd_trans tr (Nat.dvd_mul_left _ (q^2)))).mp
    apply (Nat.dvd_add_left (Nat.dvd_trans ty (Nat.dvd_mul_left _ (3*p)))).mp
    rw [a]; exact Nat.dvd_trans tx (Nat.dvd_mul_left _ _)
  have td : t ∣ 6*C*w.d := by
    apply (Nat.dvd_add_left (Nat.dvd_trans tx (Nat.dvd_mul_left _ q))).mp
    apply (Nat.dvd_add_left (Nat.dvd_trans ty (Nat.dvd_mul_left _ (3*q)))).mp
    rw [d]; exact Nat.dvd_trans tr (Nat.dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := scale_content pr ta
    (by rw [b]; exact Nat.dvd_add td (Nat.dvd_trans ty (Nat.dvd_mul_left _ _)))
    (by rw [c]; exact Nat.dvd_add ta (Nat.dvd_trans ty (Nat.dvd_mul_left _ _))) td
  obtain ⟨u,eu⟩ := tx
  have pos := Nat.pos_of_mul_pos_left (show 0 < t*k by rw [← hk]; omega)
  have rs : Nat.gcd s r = 1 := by
    rw [er,es,Nat.gcd_mul_left] at he
    rw [Nat.gcd_comm]
    exact Nat.eq_of_mul_eq_mul_left ht (by omega)
  refine ⟨⟨p,q,r,u,s⟩,k,⟨pos,?_,?_,?_,?_⟩,
    ⟨hq,hl,Nat.pos_of_mul_pos_left (es ▸ hy : 0 < t*s),cop,rs⟩,?_,
    Nat.pos_of_mul_pos_left (er ▸ hr : 0 < t*r),rfl,rfl,hk.symm⟩
  · rw [hk,er,es,eu] at a
    apply Nat.eq_of_mul_eq_mul_left ht
    dsimp; grind
  · rw [hk,es] at c
    apply Nat.eq_of_mul_eq_mul_left ht
    dsimp; grind
  · rw [hk,er,es,eu] at d
    apply Nat.eq_of_mul_eq_mul_left ht
    dsimp; grind
  · rw [hk,es] at b
    apply Nat.eq_of_mul_eq_mul_left ht
    dsimp; grind
  · rw [er,es,eu] at norm
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) ht)
    dsimp
    grind

/-- Existence in the converse direction to Form.good. Together with
Form.unique this gives a bijection after imposing ordering and content. -/
theorem inverse (hw : Good w.b w) (pr : gcd w = 1) :
    ∃ (f : Data) (k : Nat), Form f k w ∧ Reduced f ∧ NormEq f ∧ 0 < f.r ∧
      Nat.gcd (3*(f.p*(w.b+w.d)+f.q*(w.c+w.a)))
        ((f.p^3-f.q^3)*Nat.gcd (w.c-w.a) (w.b-w.d))*k = 6*(f.p^3-f.q^3) := by
  obtain ⟨_,hac,hcd,hdb,_,he⟩ := hw
  have hg := gap hac hcd hdb he
  generalize ez : Nat.gcd (w.c-w.a) (w.b-w.d) = z
  have hz : 0 < z := ez ▸ Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨p,hp⟩ : z ∣ w.c-w.a := ez ▸ Nat.gcd_dvd_left _ _
  obtain ⟨q,hq⟩ : z ∣ w.b-w.d := ez ▸ Nat.gcd_dvd_right _ _
  have hc : w.c = w.a+z*p := by omega
  have hb : w.b = w.d+z*q := by omega
  have hq' := Nat.pos_of_mul_pos_left (show 0 < z*q by omega)
  have hl := Nat.lt_of_mul_lt_mul_left (show z*q < z*p by omega)
  have cop : p.Coprime q := by
    rw [hp,hq,Nat.gcd_mul_left] at ez
    exact Nat.eq_of_mul_eq_mul_left hz (ez.trans (Nat.mul_one z).symm)
  let C := p^3-q^3
  have cp : 0 < C := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hl (by decide))
  have hC : p^3 = q^3+C := (Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_of_lt hl) 3)).symm
  have eq := difference_conic he hz hc hb rfl rfl hC
  have norm := inverse_norm eq hC
  have rp : 0 < 3*(p*(w.b+w.d)+q*(w.c+w.a)) :=
    Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _)
  suffices ∃ (f : Data) (k : Nat), Form f k w ∧ Reduced f ∧ NormEq f ∧
      0 < f.r ∧ f.p = p ∧ f.q = q ∧ Nat.gcd (3*(p*(w.b+w.d)+q*(w.c+w.a))) (C*z)*k = 6*C by
    obtain ⟨f,k,h,r,n,t,u,v,eq⟩ := this
    exact ⟨f,k,h,r,n,t,by rw [u,v]; exact eq⟩
  apply reduce_inverse cp (Nat.mul_pos cp hz) rp pr hq' hl cop norm
  all_goals
    clear norm rp eq he hp hq ez hg hac hcd hdb pr cop hl cp
    simp only [hc,hb]
    grind

end Erdos1206.Rotation

namespace Erdos1206.Rotation
variable {w : Collisions.Quad} {k : Nat} {f : Data}

def modulus (k : Nat) := k / Nat.gcd k 6

theorem modulus_bounds (hk : 0 < k) :
    0 < modulus k ∧ modulus k ∣ k ∧ k ≤ 6*modulus k := by
  have eq : k = Nat.gcd k 6 * modulus k := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k 6)).symm
  exact ⟨Nat.pos_of_mul_pos_left (eq ▸ hk : 0 < Nat.gcd k 6 * modulus k),
    ⟨Nat.gcd k 6,eq.trans (Nat.mul_comm _ _)⟩,Nat.le_trans (Nat.le_of_eq eq)
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right k 6)))⟩

private theorem strip {n : Nat} (hk : 0 < k) (h : k ∣ 6*n) : modulus k ∣ n := by
  have hg := Nat.gcd_pos_of_pos_left 6 hk
  apply Nat.dvd_of_mul_dvd_mul_left hg
  unfold modulus
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact Nat.dvd_gcd_mul_iff_dvd_mul.mpr h

theorem Form.modulus_dvd (form : Form f k w) (hf : Reduced f) :
    modulus k ∣ f.y ∧ modulus k ∣ f.p^3-f.q^3 := by
  have h := strip form.pos (form.content hf)
  exact Nat.dvd_gcd_iff.mp h

/-- Bézout gives a representative of x/y modulo n. -/
private theorem divide {x y n : Nat} (h : y.Coprime n) :
    ∃ r : Int, (n : Int) ∣ (x : Int)-r*y := by
  obtain ⟨a,b,e⟩ := Labels.bezout y n
  rw [show Nat.gcd y n = 1 from h] at e
  push_cast at e
  exact ⟨a*x,b*x,by grind⟩

private theorem cancel {m u : Nat} {x : Int} (cop : m.Coprime u)
    (h : (m : Int) ∣ x*u) : (m : Int) ∣ x := by
  rw [Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_natCast] at h
  exact Int.ofNat_dvd_left.mpr (cop.dvd_of_dvd_mul_right h)

/-- The labels are one cube root modulo K and one square root modulo R².
There is no loss from ineffective inversions at the small primes. -/
theorem Form.roots (form : Form f k w) (hf : Reduced f) (hn : NormEq f) :
    let K := modulus k
    K.Coprime f.p ∧ K.Coprime f.r ∧ K ∣ f.y ∧
    ∃ r s : Int, (K : Int) ∣ r^3-1 ∧ (f.r : Int)^2 ∣ s^2+3 ∧
      (K : Int) ∣ (f.x : Int)-r*f.p*f.r ∧ (f.r : Int)^2 ∣ (f.x : Int)-s*f.y := by
  let K := modulus k
  obtain ⟨hy,hc⟩ := form.modulus_dvd hf
  have eq : f.p^3 = f.p^3-f.q^3+f.q^3 :=
    (Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.le_of_lt hf.lt) 3)).symm
  have cp : K.Coprime f.p := by
    apply Nat.gcd_eq_one_iff.mpr
    intro t ht hp
    have d := Nat.dvd_trans ht hc
    have u : t ∣ f.p^3 := Nat.dvd_trans hp (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
    have v := (Nat.dvd_add_right d).mp (eq ▸ u : t ∣ f.p^3-f.q^3+f.q^3)
    exact Nat.gcd_eq_one_iff.mp ((show f.p.Coprime f.q from hf.slope).pow_right 3) t hp v
  have cq : K.Coprime f.q := by
    apply Nat.gcd_eq_one_iff.mpr
    intro t ht hq
    have v : t ∣ f.q^3 := Nat.dvd_trans hq (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
    have u : t ∣ f.p^3 := by rw [eq]; exact Nat.dvd_add (Nat.dvd_trans ht hc) v
    exact Nat.gcd_eq_one_iff.mp ((show f.p.Coprime f.q from hf.slope).pow_left 3) t u hq
  have cy : f.y.Coprime f.r := hf.cop
  obtain ⟨r,a,ha⟩ := divide (x := f.p) cq.symm
  obtain ⟨s,b,hb⟩ := divide (x := f.x) (cy.pow_right 2)
  change (f.p : Int)-r*f.q = K*a at ha
  push_cast at hb
  refine ⟨cp,cy.coprime_dvd_left hy,hy,r,s,?_,?_,?_,⟨b,hb⟩⟩
  · obtain ⟨t,ht⟩ := hc
    rw [ht] at eq
    have hi := congrArg (fun x : Nat => (x : Int)) eq
    push_cast at hi
    apply cancel (cq.pow_right 3)
    push_cast
    refine ⟨(t : Int)-a*((f.p : Int)^2+f.p*(r*f.q)+(r*f.q)^2),?_⟩
    change (f.p : Int)^3 = K*t+(f.q : Int)^3 at hi
    grind
  · rw [← Int.natCast_pow]
    apply cancel ((cy.symm.pow_left 2).pow_right 2)
    push_cast
    have hi := congrArg (fun x : Nat => (x : Int)) (show _ = _ from hn)
    push_cast at hi
    exact ⟨(f.p : Int)*f.q-b*(f.x+s*f.y),by grind⟩
  · apply cancel cq
    obtain ⟨t,ht⟩ := (modulus_bounds form.pos).2.1
    obtain ⟨u,hu⟩ := hy
    have hd := congrArg (fun x : Nat => (x : Int)) form.d
    rw [ht,hu] at hd
    push_cast at hd
    change (K : Int)*t*w.d+f.q*f.x+3*f.q*(K*u) = (f.p : Int)^2*f.r at hd
    refine ⟨a*f.p*f.r-t*w.d-3*f.q*u,?_⟩
    grind

end Erdos1206.Rotation
