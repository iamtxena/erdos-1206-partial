import Erdos1206.ProgressionHeight
import Erdos1206.Sieve
import Erdos1206.Rotation

/-!
For the gcd of the three base differences, the second parameter
cannot contain any prime of n to a higher exponent than in n.
At these steps D divides 4 and p exceeds n. Large n then costs only
one angular bin per polar class, even with no upper bound on J.
-/
namespace Erdos1206.ProgressionMaximal
open Collisions ProgressionCount ProgressionRays ProgressionHeight ProgressionAverage Sieve

def step (w : Quad) := Nat.gcd (w.b-w.a) (Nat.gcd (w.c-w.a) (w.d-w.a))

variable {N W K T V n J g p q C L R m u v l : Nat} {w : Quad}

private theorem of_prime {x : Nat} (hl : Prime l) (h : l ∣ x^2) : l ∣ x := by
  rw [Nat.pow_two] at h
  exact (hl.split h).elim id id

private theorem eqn (h : On N W n J (m,w)) :
    (coord (m,w)).x^2 = (coord (m,w)).y^2 + 2*n*(w.c+w.d) + 2*m^2*J := by
  have he := h.label.rem
  rw [h.diffs.1,h.diffs.2] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) h.pos)
  change (m,w).1^2 * _ = (m,w).1^2 * _
  grind

/-- At the even prime we need x ≡ y mod 4, not just mod 2. -/
private theorem halves {a x y s : Nat} (hn : 2 ∣ n) (hj : 4 ∣ J)
    (hx : 2 ∣ x) (hy : 2 ∣ y) (hs : s = 2*a+m*x+2*m^2*n)
    (he : x^2 = y^2+2*n*s+2*m^2*J) :
    ∃ X Y, x = 2*X ∧ y = 2*Y ∧ X%2 = Y%2 := by
  obtain ⟨X,rfl⟩ := hx
  obtain ⟨Y,rfl⟩ := hy
  obtain ⟨b,rfl⟩ := hn
  obtain ⟨c,rfl⟩ := hj
  have ee : X^2 = Y^2+2*(b*(a+m*X+2*m^2*b)+m^2*c) := by grind
  have sq (x : Nat) : x^2%2 = x%2 := by
    rw [Nat.pow_mod]
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  exact ⟨X,Y,rfl,rfl,by rw [← sq X,← sq Y]; omega⟩

private theorem extend (h : On N W n J (m,w)) (hl : Prime l)
    (hn : l ∣ n) (hx : l ∣ (coord (m,w)).x) (hy : l ∣ (coord (m,w)).y)
    (hj : l = 2 → 4 ∣ J) : m*l ∣ step w := by
  let x := (coord (m,w)).x
  let y := (coord (m,w)).y
  have hb : w.b-w.a = m*x := h.diffs.1
  have hd : w.d-w.c = m*y := h.diffs.2
  have hg : Good N w := h.good
  unfold Good at hg
  have gap : w.c+w.d = w.a+w.b+2*m^2*n := h.label.gap
  have ec : 2*(w.c-w.a)+m*y = m*x+2*m^2*n := by omega
  have dm : m*l ∣ m*x := Nat.mul_dvd_mul (Nat.dvd_refl _) hx
  have dn : m*l ∣ m*y := Nat.mul_dvd_mul (Nat.dvd_refl _) hy
  have dc : m*l ∣ w.c-w.a := by
    by_cases two : l = 2
    · subst l
      obtain ⟨X,Y,hX,hY,par⟩ := halves (x := x) (y := y) (m := m) (a := w.a)
        hn (hj rfl) hx hy (by omega : w.c+w.d = _) (eqn h)
      have e : w.c-w.a+m*Y = m*X+m^2*n := by
        rw [hX,hY] at ec
        grind
      have hh : w.c-w.a+m*(Y%2) + m*2*(Y/2) = m*(X%2)+m*2*(X/2)+m^2*n := by
        clear h hg hb hd hn hx hy hj hl dm dn hX hY par gap ec
        have := congrArg (m * ·) (Nat.mod_add_div X 2)
        have := congrArg (m * ·) (Nat.mod_add_div Y 2)
        grind
      rw [par] at hh
      have hh' : w.c-w.a+m*2*(Y/2) = m*2*(X/2)+m^2*n := by omega
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (m*2) (Y/2))).mpr
      rw [hh']
      apply Nat.dvd_add (Nat.dvd_mul_right _ _)
      rw [Nat.pow_two,Nat.mul_assoc]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.dvd_trans hn (Nat.dvd_mul_left _ _))
    have co : l.Coprime 2 := by
      apply Nat.gcd_eq_one_iff.mpr
      intro i hi ht
      rcases hl.2 i hi with a|a
      · exact a
      · rw [a] at ht
        have := Nat.le_of_dvd (show 0 < 2 by decide) ht
        have := hl.1
        omega
    obtain ⟨b,hb⟩ := hx
    obtain ⟨j,hj⟩ := hn
    obtain ⟨c,hc⟩ : m ∣ w.c-w.a := by
      refine ⟨w.c/m-w.a/m,?_⟩
      rw [Nat.mul_sub]
      have := Nat.mod_add_div w.c m
      have := Nat.mod_add_div w.a m
      have ha : w.a%m = w.c%m := h.red.2.2.1
      omega
    rw [hc]
    apply Nat.mul_dvd_mul (Nat.dvd_refl _)
    apply co.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (show l ∣ y from hy)).mpr
    refine ⟨b+2*m*j,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m from h.pos)
    change x = l*b at hb
    clear h hg gap hd hl two dm dn hy co
    rw [hb,hj,hc] at ec
    grind
  rw [step,hb]
  exact Nat.dvd_gcd dm (Nat.dvd_gcd dc (by
    rw [show w.d-w.a = (w.c-w.a)+m*y by omega]
    exact Nat.dvd_add dc dn))

/-- If n = gu and J = gv with (u,v)=1, then (n,v)=1 at the full
step. The 3 in the balance cancels even at primes dividing 3. -/
theorem coprime (h : On N W n J (m,w)) (hs : m = step w)
    (hn : 0 < n) (ng : n = g*u) (jg : J = g*v) (cop : u.Coprime v) :
    n.Coprime v := by
  have gp := Nat.pos_of_mul_pos_right (show 0 < g*u by omega)
  have he : 3*(w.a+w.b)*v = u*(4*n^2*m^2+3*(coord (m,w)).y^2) := by
    have := h.balance hn
    apply Nat.eq_of_mul_eq_mul_left gp
    grind
  by_cases hh : n.Coprime v
  · exact hh
  have pos := Nat.gcd_pos_of_pos_left v hn
  obtain ⟨l,⟨hl,dn,dv⟩,le⟩ := Divisors.least (P := fun l => 1 < l ∧ l ∣ n ∧ l ∣ v)
    ⟨_,by unfold Nat.Coprime at hh; omega,Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
  have pr : Prime l := by
    refine ⟨hl,fun d hd => ?_⟩
    by_cases small : d = 1
    · exact Or.inl small
    have := Nat.pos_of_dvd_of_pos hd (by omega)
    exact Or.inr (Nat.le_antisymm (Nat.le_of_dvd (by omega) hd)
      (le d ⟨by omega,Nat.dvd_trans hd dn,Nat.dvd_trans hd dv⟩))
  have cu := cop.symm.coprime_dvd_left dv
  have dg : l ∣ g := cu.dvd_of_dvd_mul_right (ng ▸ dn)
  have dj : l*l ∣ J := by rw [jg]; exact Nat.mul_dvd_mul dg dv
  have aux : v ∣ 4*n^2*m^2+3*(coord (m,w)).y^2 := cop.symm.dvd_of_dvd_mul_left
    (by rw [← he]; exact Nat.dvd_mul_left _ _)
  have dy : l ∣ (coord (m,w)).y^2 := by
    have d2 : l^2 ∣ 4*n^2*m^2 := Nat.dvd_trans (show l^2 ∣ n^2 by rw [Nat.pow_two,Nat.pow_two]; exact Nat.mul_dvd_mul dn dn)
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
    by_cases t : l = 3
    · subst l
      have du : u.Coprime 3 := cu.symm
      have ds : 3*3 ∣ 3*(w.a+w.b)*v := Nat.dvd_trans
        (Nat.mul_dvd_mul (Nat.dvd_mul_right _ _) dv) (Nat.dvd_refl _)
      rw [he] at ds
      have := (du.symm.mul_left du.symm).dvd_of_dvd_mul_left ds
      have dd := (Nat.dvd_add_iff_right d2).mpr this
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp dd
    have dl := (Nat.dvd_add_iff_right (Nat.dvd_trans
      (show l ∣ l^2 by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _) d2)).mpr (Nat.dvd_trans dv aux)
    rcases pr.split dl with ll|ll
    · have h3 : ∀ i, i < 4 → i ∣ 3 → i = 1 ∨ i = 3 := by decide
      have := h3 l (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) ll)) ll
      omega
    exact ll
  have dx : l ∣ (coord (m,w)).x^2 := by
    rw [eqn h]
    exact Nat.dvd_add (Nat.dvd_add dy (Nat.dvd_trans dn
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))))
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_trans dj (Nat.dvd_mul_left _ _)))
  have div := extend h pr dn (of_prime pr dx) (of_prime pr dy) (by intro e; subst l; exact dj)
  rw [← hs] at div
  have := Nat.le_of_dvd (show 0 < m from h.pos) div
  have := Nat.mul_lt_mul_of_pos_left hl (show 0 < m from h.pos)
  omega

/-- For the full step, g divides twice the first parameter. -/
theorem small_gcd (h : On N W n J (m,w)) (hs : m = step w) (hn : 0 < n) :
    Nat.gcd (J+2*n^2) J ∣ 2*n := by
  let d := Nat.gcd n J
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have nd : d*(n/d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have jd : d*(J/d) = J := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have co := coprime h hs hn nd.symm jd.symm (Nat.coprime_div_gcd_div_gcd hd)
  let g := Nat.gcd (J+2*n^2) J
  have gj : g ∣ J := Nat.gcd_dvd_right _ _
  have gn : g ∣ 2*n^2 := (Nat.dvd_add_iff_right gj).mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨a,b,ha,hb,e⟩ := Nat.dvd_mul.mp (show g ∣ d*(J/d) by rwa [jd])
  have b2 : b ∣ 2 := ((co.symm.coprime_dvd_left hb).pow_right 2).dvd_of_dvd_mul_right
    (Nat.dvd_trans (show b ∣ g by rw [← e]; exact Nat.dvd_mul_left _ _) gn)
  change g ∣ _
  rw [← e,Nat.mul_comm a]
  exact Nat.mul_dvd_mul b2 (Nat.dvd_trans ha (Nat.gcd_dvd_left _ _))

/-- Uniform in the set of A labels. The cost beyond the first bins is
O(N^(2/3) T^8), with K of order N^(1/3) and V of order N^(2/3). -/
theorem count {A : Nat} {P : Nat × Nat → Prop} (hN : 0 < N)
    (ht : FewDivisors (limit N) T) (hT : 0 < T)
    (hk : 1536*N ≤ K^3) (hv : 1536*N*K ≤ V^2) (hv' : V ≤ limit N)
    (test : Count P A) :
    Count (fun w => Good N w ∧ 0 < step w ∧ Reduced (step w) w ∧
      ∃ n J, 0 < n ∧ 0 < J ∧ P (n,J) ∧ Label (step w) n J w)
      (A*T^4 + V*T^8) := by
  apply (ProgressionHeight.count hN ht hT hv hv' test).pull (fun w => (step w,w))
  · rintro w ⟨hw,hm,red,n,J,hn,hj,hp,hl⟩
    have h := on_of_label hm hw red hl
    refine ⟨n,J,hn,hj,hp,?_,h⟩
    rcases Nat.le_total n K with he|he
    · exact Or.inl (Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2))
    exact Or.inr ⟨Nat.le_trans hk (Nat.pow_le_pow_left he 3),small_gcd h rfl hn⟩
  exact fun _ _ _ _ e => (Prod.mk.inj e).2

/-- An arbitrary centre for the second parameter. Include equality
with the centre as a single case per n. -/
def Near (f : Nat → Nat) (R : Nat) (i : Nat × Nat) :=
  0 < i.1 ∧ i.1 ≤ R ∧ Nat.lcm i.1 (i.2 - f i.1 + (f i.1 - i.2)) ≤ R

theorem near_labels {f : Nat → Nat} (ht : FewDivisors R T) :
    Count (Near f R) (R + R*(T*T)*2) := by
  have zero : Count (fun i : Nat × Nat => (0 < i.1 ∧ i.1 ≤ R) ∧ i.2 = f i.1) R :=
    (Count.interval R).pull Prod.fst (fun _ h => h.1)
      (fun _ h _ k e => Prod.ext e (by rw [h.2,k.2,e]))
  have nz : Count (fun i : Nat × Nat => ∃ j, ProgressionTail.Bounded R j ∧
      i.1 = j.1 ∧ (i.2 = f j.1+j.2 ∨ i.2+j.2 = f j.1)) (R*(T*T)*2) := by
    apply (ProgressionTail.labels ht).index (fun j i => i.1 = j.1 ∧
      (i.2 = f j.1+j.2 ∨ i.2+j.2 = f j.1))
    · exact fun _ h => h
    intro j _
    refine ⟨[(j.1,f j.1+j.2),(j.1,f j.1-j.2)],by simp,?_⟩
    rintro i ⟨_,hi,he⟩
    rcases he with a|a
    · exact List.mem_cons.mpr (Or.inl (Prod.ext hi a))
    · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Prod.ext hi
        (show i.2 = f j.1-j.2 by omega))))
  apply (zero.union nz).mono
  rintro i ⟨hn,hr,hb⟩
  by_cases he : i.2 = f i.1
  · exact Or.inl ⟨⟨hn,hr⟩,he⟩
  refine Or.inr ⟨(i.1,i.2-f i.1+(f i.1-i.2)),⟨hn,?_,hb⟩,rfl,?_⟩ <;> simp only <;> omega

theorem reduced (hw : Good N w) (prim : Rotation.gcd w = 1) :
    0 < step w ∧ Reduced (step w) w := by
  obtain ⟨_,ac,cd,db,_⟩ := hw
  have b : step w ∣ w.b-w.a := Nat.gcd_dvd_left _ _
  have c : step w ∣ w.c-w.a := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have d : step w ∣ w.d-w.a := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have residue {x : Nat} (h : w.a ≤ x) (hd : step w ∣ x-w.a) :
      w.a%step w = x%step w := by
    obtain ⟨r,hr⟩ := hd
    conv => rhs; rw [show x = w.a+step w*r by omega,Nat.add_mul_mod_self_left]
  refine ⟨Nat.pos_of_dvd_of_pos b (by omega),?_,residue (by omega) b,
    residue (by omega) c,residue (by omega) d⟩
  apply Nat.gcd_eq_one_iff.mpr
  intro l hl ha
  have all {x : Nat} (h : w.a ≤ x) (hd : step w ∣ x-w.a) : l ∣ x := by
    have := Nat.dvd_add ha (Nat.dvd_trans hl hd)
    rwa [Nat.add_sub_cancel' h] at this
  have h : l ∣ Rotation.gcd w := Nat.dvd_gcd (Nat.dvd_gcd ha (all (by omega) b))
    (Nat.dvd_gcd (all (by omega) c) (all (by omega) d))
  rw [prim] at h
  exact Nat.eq_one_of_dvd_one h

open ProgressionTail

/-- Label sets may vary arbitrarily with U. Each scale only needs a
cover for its own primitive rows. -/
def Sparse (t B : Nat) (P : Quad → Prop) :=
  ∀ U T : Nat, 0 < U → 0 < T → FewDivisors (limit ((2*U)^(3*t))) T →
  ∃ S : Nat × Nat → Prop, Count S (B*(2*U)^(3*t-2)*T^4) ∧
    ∀ w, Good ((2*U)^(3*t)) w → U^(3*t) ≤ w.b → P w →
      Rotation.gcd w = 1 ∧ ∃ n J, 0 < n ∧ 0 < J ∧ S (n,J) ∧ Label (step w) n J w

private theorem scale_numbers {t : Nat} (ht : 3 ≤ t) {X : Nat} (hx : 0 < X) :
    let N := X^(3*t)
    let K := 12*X^t
    let V := 136*X^(2*t)
    1536*N ≤ K^3 ∧ 1536*N*K ≤ V^2 ∧ V ≤ limit N ∧
      X^(3*t-2) ≤ limit N ∧ V ≤ 136*X^(3*t-2) := by
  dsimp only
  have he : X^(2*t) ≤ X^(3*t-2) := Nat.pow_le_pow_right hx (by omega)
  have he' : X^(3*t-2) ≤ (X^(3*t))^(4*3) := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hx (by omega)
  have e3 : (X^t)^3 = X^(3*t) := by rw [← Nat.pow_mul,Nat.mul_comm t]
  have e4 : (X^(2*t))^2 = X^(3*t)*X^t := by
    rw [← Nat.pow_mul,← Nat.pow_add,show 2*t*2 = 3*t+t by omega]
  unfold limit
  rw [Nat.mul_pow,Nat.mul_pow, Nat.mul_pow,← Nat.pow_mul (X^(3*t)),e3,e4]
  grind

/-- Tail of all dilations for any family described by sparse labels. -/
theorem summable {P : Quad → Prop} {B t : Nat} (ht : 3 ≤ t) (hs : Sparse t B P) :
    ∃ C : Nat, ∀ U N : Nat, 0 < U → ∃ l : List Quad,
      (∀ w, Good N w → U^(3*t) ≤ w.b → P w → w ∈ l) ∧ U*weight N l ≤ C*N := by
  apply summable_of_scales ht
  obtain ⟨C,hC⟩ := subpower ht
  refine ⟨(B+136)*C*2^(3*t-2),fun U hu => ?_⟩
  obtain ⟨T,hT,hk,ht'⟩ := hC U hu
  obtain ⟨S,hS,inc⟩ := hs U T hu hT ht'
  have h2 := Nat.mul_pos (by decide : 0 < 2) hu
  obtain ⟨a,b,c,_,e⟩ := scale_numbers ht h2
  refine ⟨_,(count (Nat.pow_pos h2) ht' hT a b c hS).mono ?_,?_⟩
  · rintro w ⟨hw,lo,hp⟩
    obtain ⟨pr,h⟩ := inc w hw lo hp
    have hr := reduced hw pr
    exact ⟨hw,hr.1,hr.2,h⟩
  have h1 := Nat.mul_le_mul_right (T^8) e
  have h3 := Nat.mul_le_mul_left ((B+136)*(2*U)^(3*t-2)) hk
  have h4 : U^(3*t) = U^(3*t-2)*U^2 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have h5 : B*(2*U)^(3*t-2)*T^4*T^4 + 136*(2*U)^(2*t)*T^8 ≤
      (B+136)*(2*U)^(3*t-2)*(C*U) := by grind
  apply Nat.le_trans (Nat.mul_le_mul_left U h5)
  rw [Nat.mul_pow,h4]
  grind

/-- A fixed power saving in the lcm with the distance to f(n).
For distance zero, the separate cutoff on n still applies. -/
def Shifted (f : Nat → Nat) (t : Nat) (w : Quad) :=
  Rotation.gcd w = 1 ∧ ∃ n J R, 0 < n ∧ 0 < J ∧ Label (step w) n J w ∧
    Near f R (n,J) ∧ R^(3*t) ≤ w.b^(3*t-2)

theorem shifted_sparse (f : Nat → Nat) {t : Nat} (ht : 3 ≤ t) : Sparse t 3 (Shifted f t) := by
  intro U T hu hT hdiv
  let R := (2*U)^(3*t-2)
  have hr : R ≤ limit ((2*U)^(3*t)) := (scale_numbers ht (Nat.mul_pos (by decide) hu)).2.2.2.1
  have he : FewDivisors R T := fun a ha hb => hdiv a ha (Nat.le_trans hb hr)
  refine ⟨Near f R,(near_labels he).le ?_,?_⟩
  · have := Nat.mul_le_mul_left R (Nat.pow_le_pow_right hT (by decide : 2 ≤ 4))
    have := Nat.le_mul_of_pos_right R (Nat.pow_pos (n := 4) hT)
    change R + R*(T*T)*2 ≤ 3*R*T^4
    grind
  rintro w hw _ ⟨pr,n,J,r,hn,hj,hl,⟨h0,h1,h2⟩,h3⟩
  have le : r ≤ R := by
    apply (Nat.pow_le_pow_iff_left (by omega : 3*t ≠ 0)).mp
    have := Nat.le_trans h3 (Nat.pow_le_pow_left hw.2.2.2.2.1 (3*t-2))
    rw [← Nat.pow_mul,Nat.mul_comm (3*t),Nat.pow_mul (2*U) (3*t-2)] at this
    exact this
  exact ⟨pr,n,J,hn,hj,⟨h0,Nat.le_trans h1 le,Nat.le_trans h2 le⟩,hl⟩

theorem dense (f : Nat → Nat) {t : Nat} (ht : 3 ≤ t) :
    Density.Dense (Density.Free (fun b => ∃ w, Good b w ∧ w.b = b ∧ Shifted f t w)) :=
  dense_of_summable (summable ht (shifted_sparse f ht))

end Erdos1206.ProgressionMaximal
