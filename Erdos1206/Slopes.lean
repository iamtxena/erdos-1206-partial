import Erdos1206.Collisions
import Erdos1206.Spacing

/-!
Count collisions by the reduced slopes of the three conics. Normalize
the four symmetric parameters before choosing a chart. The largest of
gcd(u,k), gcd(v,k), gcd(w,k) is z with k ≤ 12 z³. On its chart set
p = (u+k)/z and h = k/z. Then h ≤ 12 z² and
3(p-h) X² = 3p Y² + (p³-(p-h)³) z².
-/

namespace Erdos1206.Slopes
open Collisions

def z (r : Param) := Nat.gcd r.u r.k
def content (r : Param) := Nat.gcd (z r) (Nat.gcd r.v r.w)
def Best (N : Nat) (r : Param) :=
  Shape N r ∧ Nat.gcd r.v r.k ≤ z r ∧ Nat.gcd r.w r.k ≤ z r
def Normalized (W : Nat) (r : Param) := Best W r ∧ content r = 1

def scale (d : Nat) (r : Param) : Param := ⟨d*r.u,d*r.v,d*r.w,d*r.k⟩

private theorem classify {N : Nat} {q : Quad} (h : Good N q) :
    Best N (first q) ∨ Best N (second q) ∨ Best N (third q) := by
  have he := symmetric h
  obtain ⟨ha,hac,hcd,hdb,hb,hc⟩ := h
  have := gap hac hcd hdb hc
  have h1 : Shape N (first q) := by
    refine ⟨?_,?_,?_,?_,?_,?_,he⟩ <;> simp only [first,params] <;> omega
  have h2 : Shape N (second q) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [second,params] at he ⊢ <;> first | omega | grind
  have h3 : Shape N (third q) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [third,params] at he ⊢ <;> first | omega | grind
  simp only [Best,h1,h2,h3,true_and]
  simp only [z,first,second,third]
  omega

variable {N W d : Nat} {r : Param}

-- Strip the joint gcd before using the symmetric cubic divisibility.
private theorem normalize (hr : Best N r) :
    ∃ d, (0 < d ∧ d ≤ 2*N) ∧ ∃ t, Normalized (2*N/d) t ∧ r = scale d t := by
  obtain ⟨⟨hk,hu,hub,hvw,hvb,hwb,he⟩,hv,hw⟩ := hr
  let d := content r
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hu)
  have hz : d ∣ z r := Nat.gcd_dvd_left _ _
  have hy : d ∣ Nat.gcd r.v r.w := Nat.gcd_dvd_right _ _
  obtain ⟨a,ha⟩ := Nat.dvd_trans hz (Nat.gcd_dvd_left _ _)
  obtain ⟨b,hb⟩ := Nat.dvd_trans hy (Nat.gcd_dvd_left _ _)
  obtain ⟨c,hc⟩ := Nat.dvd_trans hy (Nat.gcd_dvd_right _ _)
  obtain ⟨k,hk'⟩ := Nat.dvd_trans hz (Nat.gcd_dvd_right _ _)
  have hg : content r = d := rfl
  have hd' := Nat.le_of_dvd hk (show d ∣ r.k from ⟨_,hk'⟩)
  refine ⟨d,⟨hd,by omega⟩,⟨a,b,c,k⟩,?_,by cases r; simp_all [scale]⟩
  simp only [content,z,ha,hb,hc,hk',Nat.gcd_mul_left] at hv hw hg
  rw [ha,hk',← Nat.mul_add] at hub
  rw [hb,hk',← Nat.mul_add] at hvb
  rw [hc] at hwb
  rw [ha] at hu
  rw [hk'] at hk
  rw [hb,hc] at hvw
  have bound {x : Nat} (h : d*x ≤ 2*N) : x ≤ 2*(2*N/d) := by
    have := (Nat.le_div_iff_mul_le hd).mpr (show x*d ≤ 2*N by rwa [Nat.mul_comm])
    omega
  refine ⟨⟨⟨Nat.pos_of_mul_pos_left hk,Nat.pos_of_mul_pos_left hu,bound hub,
    Nat.le_of_mul_le_mul_left hvw hd,bound hvb,bound hwb,?_⟩,
    Nat.le_of_mul_le_mul_left hv hd,Nat.le_of_mul_le_mul_left hw hd⟩,
    Nat.eq_of_mul_eq_mul_left hd (by rw [Nat.mul_one]; exact hg)⟩
  rw [ha,hb,hc,hk'] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 3) hd)
  change d^3*(12*a*b*c + 6*k*(a*b+a*c+b*c)) = d^3*(k^3+3*k*(a^2+b^2+c^2))
  clear hv hw hg hub hvb hwb hu hk hvw
  grind

private theorem large (hr : Best W r) : r.k ≤ 12*(z r)^3 := by
  obtain ⟨⟨hk,_,_,_,_,_,he⟩,hv,hw⟩ := hr
  have hd : r.k ∣ 12*r.u*r.v*r.w := by
    have h2 : r.k ∣ 6*r.k*(r.u*r.v+r.u*r.w+r.v*r.w) :=
      Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
    apply (Nat.dvd_add_iff_left h2).mpr
    rw [he]
    exact ⟨r.k^2+3*(r.u^2+r.v^2+r.w^2),by grind⟩
  obtain ⟨x,c,hx,hc,he1⟩ := Nat.dvd_mul.mp hd
  obtain ⟨y,b,hy,hb,he2⟩ := Nat.dvd_mul.mp hx
  obtain ⟨i,a,hi,ha,he3⟩ := Nat.dvd_mul.mp hy
  subst x y
  have h1 : i ≤ 12 := Nat.le_of_dvd (by decide) hi
  have h2 : a ≤ z r := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk)
    (Nat.dvd_gcd ha (by rw [← he1]; exact ⟨i*b*c,by grind⟩))
  have h3 : b ≤ z r := Nat.le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk)
    (Nat.dvd_gcd hb (by rw [← he1]; exact ⟨i*a*c,by grind⟩))) hv
  have h4 : c ≤ z r := Nat.le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk)
    (Nat.dvd_gcd hc (by rw [← he1]; exact Nat.dvd_mul_left _ _))) hw
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  grind

def delta (p h : Nat) := p^3-(p-h)^3
def pt (r : Param) : Spacing.Point := ⟨r.v+r.w+r.k,r.w-r.v,z r⟩

structure Slope (W p h : Nat) (r : Param) : Prop where
  clean : Normalized W r
  hp : 0 < h
  lt : h < p
  cop : Nat.gcd p (p-h) = 1
  top : r.u+r.k = z r*p
  gap : r.k = z r*h
  small : h ≤ 12*(z r)^2

variable {p h : Nat}

theorem slope (hr : Normalized W r) : ∃ p h, Slope W p h r := by
  have h0 := large hr.1
  obtain ⟨hk,hu,_⟩ := hr.1.1
  have hz : 0 < z r := Nat.gcd_pos_of_pos_left _ hu
  obtain ⟨q,hq⟩ := show z r ∣ r.u from Nat.gcd_dvd_left _ _
  obtain ⟨h,hh⟩ := show z r ∣ r.k from Nat.gcd_dvd_right _ _
  have hc : Nat.gcd q h = 1 := Nat.eq_of_mul_eq_mul_left hz (by
    rw [← Nat.gcd_mul_left,← hq,← hh,Nat.mul_one]; rfl)
  have := Nat.pos_of_mul_pos_left (show 0 < z r*q by rwa [← hq])
  refine ⟨h+q,h,hr,Nat.pos_of_mul_pos_left (show 0 < z r*h by rwa [← hh]),by omega,
    ?_,by rw [Nat.mul_add,← hq,← hh,Nat.add_comm],hh,?_⟩
  · rw [show h+q-h = q by omega,Nat.gcd_add_self_left,Nat.gcd_comm]; exact hc
  · apply Nat.le_of_mul_le_mul_left _ hz
    rw [← hh,Nat.mul_left_comm,← Nat.pow_succ']
    exact h0

theorem Slope.eqn (hs : Slope W p h r) :
    Spacing.Eqn (3*(p-h)) p (delta p h) (pt r) := by
  obtain ⟨hk,hu,_,hv,_,_,he⟩ := hs.clean.1.1
  have hvw := Nat.sub_add_cancel hv
  have hu' : r.u = z r*(p-h) := by rw [Nat.mul_sub,← hs.top,← hs.gap]; omega
  have he' : 3*r.u*(r.v+r.w+r.k)^2+(r.u)^3 =
      3*(r.u+r.k)*(r.w-r.v)^2+(r.u+r.k)^3 := by grind
  have hz : 0 < z r := Nat.gcd_pos_of_pos_right _ hk
  apply Nat.eq_of_mul_eq_mul_left hz
  have hc := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le p h) 3)
  rw [hs.top,hu'] at he'
  simp only [pt,delta]
  clear he hu' hvw
  grind

theorem Slope.bounds (hs : Slope W p h r) :
    0 < z r ∧ z r*p ≤ 2*W ∧ Nat.gcd p (delta p h) = 1 ∧ p^2*h ≤ delta p h := by
  obtain ⟨hk,hu,hb,_⟩ := hs.clean.1.1
  have hhp := hs.hp
  have hlt := hs.lt
  have hx := Nat.sub_add_cancel (Nat.le_of_lt hlt)
  have hc := Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le p h) 3)
  refine ⟨Nat.gcd_pos_of_pos_right _ hk,by rw [← hs.top]; exact hb,?_,?_⟩
  · apply Nat.gcd_eq_one_iff.mpr
    intro m hm hd
    have he : m ∣ (p-h)^3 := by
      apply (Nat.dvd_add_iff_right hd).mpr
      unfold delta
      rw [hc]
      exact Nat.dvd_trans hm (by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _)
    have hmc : Nat.gcd m (p-h) = 1 := Nat.gcd_eq_one_iff.mpr fun t ht =>
      Nat.gcd_eq_one_iff.mp hs.cop t (Nat.dvd_trans ht hm)
    rw [Nat.pow_succ',Nat.pow_succ',Nat.pow_one] at he
    exact Nat.gcd_eq_one_iff.mp hmc m (Nat.dvd_refl _) (Binary.cancel hmc (Binary.cancel hmc he))
  · have h1 : p^2*h + h*(p-h)*(p+(p-h)) = delta p h := by
      unfold delta
      rw [← hx] at hc ⊢
      simp only [Nat.add_sub_cancel] at hc ⊢
      grind
    omega

private theorem proportional {a b : Spacing.Point} {A p C : Nat} (ha : Spacing.Eqn A p C a)
    (hb : Spacing.Eqn A p C b) (hA : 0 < A) (he : a.y*b.z = b.y*a.z) :
    a.x*b.z = b.x*a.z := by
  apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
  apply Nat.eq_of_mul_eq_mul_left hA
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc,← Nat.mul_assoc,ha,hb]
  have := congrArg (· ^ 2) he
  grind

private theorem scale_content (n : Nat) (r : Param) :
    content (scale n r) = n*content r := by
  simp only [scale,content,z,Nat.gcd_mul_left]

theorem inj {t : Param} (a : Slope W p h r) (b : Slope W p h t)
    (he : (pt r).y*(pt t).z = (pt t).y*(pt r).z) : r = t := by
  have hx := proportional a.eqn b.eqn (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt a.lt)) he
  have h1 := a.clean.1.1.2.2.2.1
  have h2 := b.clean.1.1.2.2.2.1
  have hv := Nat.sub_add_cancel h1
  have hw := Nat.sub_add_cancel h2
  have h3 := a.top
  have h4 := b.top
  have h5 := a.gap
  have h6 := b.gap
  simp only [pt] at he hx
  have hk : z t*r.k = z r*t.k := by rw [h5,h6,Nat.mul_left_comm]
  have hu : z t*r.u = z r*t.u := by
    have := congrArg (z t * ·) h3
    have := congrArg (z r * ·) h4
    grind
  have hy : z t*r.v = z r*t.v ∧ z t*r.w = z r*t.w := by
    have := congrArg (z t * ·) hv
    have := congrArg (z r * ·) hw
    grind
  have hs : scale (z t) r = scale (z r) t := by
    simp only [scale,Param.mk.injEq]
    exact ⟨hu,hy.1,hy.2,hk⟩
  have hz := congrArg content hs
  rw [scale_content,scale_content,a.clean.2,b.clean.2,Nat.mul_one,Nat.mul_one] at hz
  rw [hz] at hs
  have hp := a.bounds.1
  simp only [scale,Param.mk.injEq] at hs
  have ha := Nat.eq_of_mul_eq_mul_left hp hs.1
  have hb := Nat.eq_of_mul_eq_mul_left hp hs.2.1
  have hc := Nat.eq_of_mul_eq_mul_left hp hs.2.2.1
  have hd := Nat.eq_of_mul_eq_mul_left hp hs.2.2.2
  cases r; cases t; congr 1 <;> assumption

-- Index a collection by a dyadic scale, using the divisors of
-- 2^floor(log₂ L) to absorb the logarithmic loss.
def dyad (J x : Nat) := J ≤ x ∧ x < 2*J

private theorem dyadic {α : Type} {P : α → Prop} {B L T b : Nat}
    (ht : FewDivisors B T) (hl : L ≤ B)
    (f : α → Nat) (hf : ∀ a, P a → 0 < f a ∧ f a ≤ L)
    (hc : ∀ J, 0 < J → Count (fun a => P a ∧ dyad J (f a)) b) : Count P (T*b) := by
  by_cases h : L = 0
  · exact Count.empty fun a ha => by have := hf a ha; omega
  apply (ht (2^L.log2) (Nat.pow_pos (by decide)) (Nat.le_trans (Nat.log2_self_le h) hl)).index
    (fun J a => dyad J (f a))
  · intro a ha
    obtain ⟨hpos,hb⟩ := hf a ha
    have hv := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr (Nat.lt_of_le_of_lt hb Nat.lt_log2_self)
    have h1 := Nat.lt_log2_self (n := f a)
    rw [Nat.pow_succ'] at h1
    exact ⟨_,Nat.pow_dvd_pow _ (show (f a).log2 ≤ L.log2 by omega),
      Nat.log2_self_le (Nat.ne_of_gt hpos),h1⟩
  · exact fun J hJ => hc J (Nat.pos_of_dvd_of_pos hJ (Nat.pow_pos (by decide)))

def bound (L : Nat) := (2*L)^12

private theorem big {L : Nat} (hl : 0 < L) : 2*L ≤ bound L := by
  simpa [bound] using Nat.pow_le_pow_right (show 0 < 2*L by omega) (by decide : 1 ≤ 12)

variable {L T R : Nat}

private theorem fixed {P H J : Nat} (ht : FewDivisors (bound L) T) (hw : W ≤ L)
    (hP : 0 < P) (hH : 0 < H) (hJ : 0 < J) (hp : P ≤ p) (hh : H^2 ≤ h) :
    Count (fun r => Slope W p h r ∧ dyad J (z r)) (T*(T*(32*(2*W)/(P*H)+1))) := by
  by_cases hs : ∃ t, Slope W p h t
  case neg => exact Count.empty fun t h => hs ⟨t,h.1⟩
  obtain ⟨t,hs⟩ := hs
  obtain ⟨hz,hb,hc,hd⟩ := hs.bounds
  have h1 : p ≤ 2*L := Nat.le_trans (Nat.le_mul_of_pos_left p hz) (by omega)
  have h2 : (p*delta p h)^3 ≤ bound L := by
    have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul h1
      (Nat.le_trans (Nat.sub_le (p^3) ((p-h)^3)) (Nat.pow_le_pow_left h1 3))) 3
    unfold delta bound
    rw [← Nat.pow_succ',← Nat.pow_mul] at h3
    exact h3
  apply Spacing.rays (A := 3*(p-h)) ht h2 hJ (Nat.mul_pos hP hH)
    (by rw [Nat.mul_pow]; exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hp _) hh) hd)
    (by omega) hc pt
  · rintro a ⟨ha,hj⟩
    exact ⟨ha.eqn,hj.1,hj.2,Nat.le_trans (Nat.sub_le _ _) ha.clean.1.1.2.2.2.2.2.1⟩
  · exact fun _ ha _ hb => inj ha.1 hb.1

theorem limits {P H : Nat} (hs : Slope W p h r) (hp : P ≤ p) (hh : H^2 ≤ h)
    (hw : W ≤ L) (hr : 8*L ≤ R^3) : P*H ≤ 8*W ∧ H ≤ R := by
  have hz := hs.bounds.2.1
  have h1 : H ≤ 4*z r := by
    apply Nat.le_of_not_gt
    intro he
    have h2 := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
    rw [Nat.mul_pow] at h2
    have := hs.small
    omega
  have h2 := Nat.mul_le_mul hp h1
  have h3 : P*H ≤ 8*W := by grind
  have h4 := Nat.mul_le_mul (Nat.le_trans hh (Nat.le_of_lt hs.lt)) h1
  have h5 : H^3 ≤ R^3 := by grind
  exact ⟨h3,Nat.le_of_not_gt fun h => Nat.not_lt_of_ge h5 (Nat.pow_lt_pow_left h (by decide))⟩

private def num (r : Param) := (r.u+r.k)/z r
private def step (r : Param) := r.k/z r

private theorem canonical (hr : Normalized W r) : Slope W (num r) (step r) r := by
  obtain ⟨p,h,hs⟩ := slope hr
  unfold num step
  rw [hs.top,Nat.mul_div_cancel_left _ hs.bounds.1,hs.gap,Nat.mul_div_cancel_left _ hs.bounds.1]
  exact hs

private theorem root {n H : Nat} (hh : dyad H (Nat.sqrt n)) : H^2 ≤ n ∧ n < 4*H^2 := by
  have h1 := Nat.pow_le_pow_left hh.1 2
  have h2 := Nat.pow_le_pow_left (show (Nat.sqrt n).succ ≤ 2*H from hh.2) 2
  have h3 := Nat.sqrt_le n
  have h4 := Nat.lt_succ_sqrt n
  rw [Nat.mul_pow] at h2
  simp only [Nat.pow_two] at *
  omega

-- The number of slopes is bounded by 8PH². The spacing estimate
-- contributes at most 1 + 64W/(PH) bins per slope and divisor group.
private theorem box {P H J : Nat} (ht : FewDivisors (bound L) T) (hw : W ≤ L)
    (hr : 8*L ≤ R^3) (hP : 0 < P) (hH : 0 < H) (hJ : 0 < J) :
    Count (fun r => ((Normalized W r ∧ dyad P (num r)) ∧ dyad H (Nat.sqrt (step r))) ∧ dyad J (z r))
      (576*W*R*T^2) := by
  by_cases hl : P*H ≤ 8*W ∧ H ≤ R
  case neg =>
    exact Count.empty fun t h => hl (limits (canonical h.1.1.1) h.1.1.2.1 (root h.1.2).1 hw hr)
  have size : 2*P*(4*H^2*(T*(T*(32*(2*W)/(P*H)+1)))) ≤ 576*W*R*T^2 := by
    have h1 := Nat.mul_div_le (32*(2*W)) (P*H)
    have h2 : P*H*(32*(2*W)/(P*H)+1) ≤ 72*W := by
      rw [Nat.mul_add,Nat.mul_one]; omega
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h2) (Nat.mul_le_mul_right (T^2) hl.2)
    grind
  apply Count.le _ size
  apply (Count.interval (2*P)).index (fun p t => num t = p)
  · intro t h
    obtain ⟨h1,h2⟩ := h.1.1.2
    exact ⟨_,⟨by omega,by omega⟩,rfl⟩
  intro p _
  apply (Count.interval (4*H^2)).index (fun h t => step t = h)
  · intro t h
    exact ⟨_,⟨(canonical h.1.1.1.1).hp,Nat.le_of_lt (root h.1.1.2).2⟩,rfl⟩
  intro h _
  by_cases hp : P ≤ p
  case neg => exact Count.empty fun _ t => hp (t.1.2 ▸ t.1.1.1.1.2.1)
  by_cases hh : H^2 ≤ h
  case neg => exact Count.empty fun _ t => hh (t.2 ▸ (root t.1.1.1.2).1)
  apply (fixed ht hw hP hH hJ hp hh).mono
  rintro t ⟨⟨⟨⟨⟨ht,_⟩,_⟩,hj⟩,rfl⟩,rfl⟩
  exact ⟨canonical ht,hj⟩

private theorem primitive (ht : FewDivisors (bound L) T) (hl : 0 < L)
    (hw : W ≤ L) (hr : 8*L ≤ R^3) :
    Count (Normalized W) (T*(T*(T*(576*W*R*T^2)))) := by
  have h1 (t : Param) (h : Normalized W t) : 0 < num t ∧ num t ≤ 2*L := by
    have hs := canonical h
    obtain ⟨hz,hb,_⟩ := hs.bounds
    have := hs.lt
    have := Nat.le_mul_of_pos_left (num t) hz
    omega
  apply dyadic ht (big hl) num h1
  intro P hp
  apply dyadic ht (big hl) (fun t => Nat.sqrt (step t))
  · intro t h
    have h2 := (h1 t h.1).2
    have h3 := (canonical h.1).lt
    have h4 := (canonical h.1).hp
    have h5 := Nat.lt_succ_sqrt (step t)
    have h6 := Nat.sqrt_le (step t)
    have hs : 0 < Nat.sqrt (step t) := by
      by_cases h : Nat.sqrt (step t) = 0
      · rw [h] at h5; omega
      omega
    have := Nat.le_mul_of_pos_left (Nat.sqrt (step t)) hs
    omega
  intro H hh
  apply dyadic ht (big hl) z
  · intro t h
    have hs := canonical h.1.1
    have hz := hs.bounds.1
    have hu := Nat.le_of_dvd hs.clean.1.1.2.1 (show z t ∣ t.u from Nat.gcd_dvd_left _ _)
    have := hs.clean.1.1.2.2.1
    omega
  exact fun J hj => box ht hw hr hp hh hj

-- Within a dyadic block of contents d, use W = floor(2N/D)
-- for the normalized count. There are fewer than 2D dilation choices.
private theorem all (hn : 0 < N) (ht : FewDivisors (bound (2*N)) T)
    (hr : 8*(2*N) ≤ R^3) : Count (Best N) (2304*N*R*T^6) := by
  have hl : 0 < 2*N := by omega
  have hs (r : Param) : ∃ d, Best N r →
      (0 < d ∧ d ≤ 2*N) ∧ ∃ t, Normalized (2*N/d) t ∧ r = scale d t := by
    by_cases h : Best N r
    · obtain ⟨d,h⟩ := normalize h
      exact ⟨d,fun _ => h⟩
    exact ⟨0,fun h' => absurd h' h⟩
  let f (r : Param) := Classical.choose (hs r)
  have hf (r : Param) := Classical.choose_spec (hs r)
  apply Count.le (b := 2304*N*R*T^6) (a := T*(2304*N*R*T^5)) _ (by grind)
  apply dyadic ht (Nat.le_trans (show 2*N ≤ 2*(2*N) by omega) (big hl)) f
    (fun r h => (hf r h).1)
  intro D hd
  let W := 2*N/D
  have hw : W ≤ 2*N := Nat.div_le_self _ _
  have hsize : 2*D*(T*(T*(T*(576*W*R*T^2)))) ≤ 2304*N*R*T^5 := by
    have h1 : D*W ≤ 2*N := Nat.mul_div_le _ _
    have := Nat.mul_le_mul_right (1152*R*T^5) h1
    grind
  apply Count.le _ hsize
  apply (Count.interval (2*D)).index (fun d t => f t = d)
  · exact fun t h => ⟨_,⟨(hf t h.1).1.1,Nat.le_of_lt h.2.2⟩,rfl⟩
  intro d hd'
  obtain ⟨l,hlen,hcov⟩ := primitive ht hl hw hr
  refine ⟨l.map (scale d),by simpa,?_⟩
  rintro t ⟨⟨h,hj⟩,rfl⟩
  obtain ⟨u,hu,he⟩ := (hf t h).2
  refine List.mem_map.mpr ⟨u,hcov _ ?_,he.symm⟩
  obtain ⟨⟨⟨h1,h2,h3,h4,h5,h6,h7⟩,hv,hw⟩,hg⟩ := hu
  have h8 : 2*N/f t ≤ W := Nat.div_le_div_left hj.1 hd
  have h9 := Nat.mul_le_mul_left 2 h8
  exact ⟨⟨⟨h1,h2,Nat.le_trans h3 h9,h4,Nat.le_trans h5 h9,Nat.le_trans h6 h9,h7⟩,hv,hw⟩,hg⟩

/-- Uniform collision count, including all dilations and the diagonal c=d.
Here R is any upper bound for the cube root of 16N. -/
theorem count (hn : 0 < N) (ht : FewDivisors (bound (2*N)) T) (hr : 16*N ≤ R^3) :
    Count (Good N) (6912*N*R*T^6) := by
  have hc := all hn ht (R := R) (by omega)
  have a : Count (fun q => Good N q ∧ Best N (first q)) (2304*N*R*T^6) :=
    hc.pull first (fun _ h => h.2) (fun _ h _ h' => params_inj h.1 h'.1)
  have b : Count (fun q => Good N q ∧ Best N (second q)) (2304*N*R*T^6) := by
    apply hc.pull second (fun _ h => h.2)
    intro q h q' h' he
    apply params_inj h.1 h'.1
    simp only [second,params,Param.mk.injEq] at he ⊢
    exact ⟨he.2.2.1,he.1,he.2.1,he.2.2.2⟩
  have c : Count (fun q => Good N q ∧ Best N (third q)) (2304*N*R*T^6) := by
    apply hc.pull third (fun _ h => h.2)
    intro q h q' h' he
    apply params_inj h.1 h'.1
    simp only [third,params,Param.mk.injEq] at he ⊢
    exact ⟨he.2.2.1,he.2.1,he.1,he.2.2.2⟩
  apply ((a.union (b.union c)).le (show _ ≤ 6912*N*R*T^6 from by grind)).mono
  intro q h
  rcases classify h with h1 | h2 | h3
  · exact Or.inl ⟨h,h1⟩
  · exact Or.inr (Or.inl ⟨h,h2⟩)
  · exact Or.inr (Or.inr ⟨h,h3⟩)

end Erdos1206.Slopes
