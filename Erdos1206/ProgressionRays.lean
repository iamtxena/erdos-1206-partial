import Erdos1206.Angular
import Erdos1206.ProgressionCount

/-!
Count directions on the conic of a fixed pair (n,J) as the step varies.
The first two reduced coefficients are coprime. The third may share
factors with either one. Angular spacing loses only the square root
of their common factor with the third coefficient.
-/
namespace Erdos1206.ProgressionRays
open Spacing Polar Collisions ProgressionCount

variable {p q C : Nat}

private theorem first_two (hp : q ≤ p) (hq : 0 < q) (u v : Point) :
    (↑(p*q) : Int) ∣ (↑(3*(q+p*q-p)*C) : Int)*u.z*v.z -
      (↑(3*q*u.x+3*p*u.y) : Int)*(↑(3*q*v.x+3*p*v.y) : Int) -
      (↑(3*(p-q)) : Int)*E p q C u v := by
  refine ⟨3*(C : Int)*u.z*v.z-9*((u.x : Int)+u.y)*(v.x+v.y : Int),?_⟩
  have hh : p ≤ q+p*q := Nat.le_trans (Nat.le_mul_of_pos_right _ hq) (Nat.le_add_left _ _)
  unfold E
  push_cast [Nat.le_of_lt hq,Int.natCast_sub hp,Int.natCast_sub hh]
  grind

/-- Make one polarization work modulo the entire third coefficient.
Strip factors in common with q until the remaining t is coprime to q.
Then pt²−q is a unit both on that remainder and on the stripped part. -/
theorem shear (hp : q ≤ p) (cop : p.Coprime q) (hc : 0 < C) :
    ∃ t, 0 < t ∧ t.Coprime q ∧ C.Coprime (p*t^2-q) := by
  induction C using Nat.strongRecOn with
  | ind C ih =>
    by_cases h : C.Coprime q
    · refine ⟨C,hc,h,Nat.gcd_eq_one_iff.mpr ?_⟩
      intro i hi hd
      have hh : q ≤ p*C^2 := Nat.le_trans hp (Nat.le_mul_of_pos_right _ (Nat.pow_pos hc))
      have he := Nat.dvd_sub (Nat.dvd_trans hi (show C ∣ p*C^2 from
        ⟨p*C,by grind⟩)) hd
      rw [Nat.sub_sub_self hh] at he
      exact Nat.gcd_eq_one_iff.mp h i hi he
    let d := Nat.gcd C q
    have big : 1 < d := by
      have := Nat.gcd_pos_of_pos_left q hc
      unfold Nat.Coprime at h
      unfold d
      omega
    obtain ⟨v,hv⟩ := (show d ∣ C from Nat.gcd_dvd_left _ _)
    have vp := Nat.pos_of_mul_pos_left (show 0 < d*v by omega)
    have vl : v < C := by have := Nat.mul_lt_mul_of_pos_right big vp; omega
    obtain ⟨t,ht,htq,hu⟩ := ih v vl vp
    have hh : q ≤ p*t^2 := Nat.le_trans hp (Nat.le_mul_of_pos_right _ (Nat.pow_pos ht))
    have co : q.Coprime (p*t^2-q) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_sub_self_right hh]
      exact (cop.mul_left (htq.pow_left 2)).symm
    exact ⟨t,ht,htq,hv.symm ▸ (co.coprime_dvd_left (show d ∣ q from
      Nat.gcd_dvd_right _ _)).mul_left hu⟩

private theorem sheared {t : Nat} (ht : q ≤ p*t^2) (u v : Point) :
    (C : Int) ∣ (↑(9*p*q) : Int)*↑(t*u.x+u.y)*↑(t*v.x+v.y)-
      (↑(3*q*u.x+3*t*p*u.y) : Int)*↑(3*q*v.x+3*t*p*v.y)-
      (↑(3*(p*t^2-q) : Nat) : Int)*E p q C u v := by
  refine ⟨3*((p : Int)*t^2-q)*u.z*v.z,?_⟩
  unfold E
  push_cast [Int.natCast_sub ht]
  grind

private theorem combine {t : Nat} (hp : q ≤ p) (cop : p.Coprime q)
    (ht : C.Coprime (p*t^2-q)) (e : Int)
    (h : (↑(p*q) : Int) ∣ 2*↑(3*(p-q))*e)
    (h1 : (C : Int) ∣ 2*↑(3*(p*t^2-q) : Nat)*e) :
    (↑(p*q*C) : Int) ∣ (↑(6*Nat.gcd (p*q) C) : Int)*e := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,
      Int.natAbs_natCast] at h h1
  have a : (p*q).Coprime (p-q) := by
    apply Nat.Coprime.mul_left
    · apply Nat.gcd_eq_one_iff.mpr
      intro i hi ht
      have hh := Nat.dvd_sub hi ht
      rw [Nat.sub_sub_self hp] at hh
      exact Nat.gcd_eq_one_iff.mp cop i hi hh
    · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_sub_self_right hp]
      exact cop.symm
  have aa : p*q ∣ 6*e.natAbs := a.dvd_of_dvd_mul_left
    (by rw [show (p-q)*(6*e.natAbs) = 2*(3*(p-q))*e.natAbs by grind]; exact h)
  have h3 : C ∣ 6*e.natAbs := ht.dvd_of_dvd_mul_left
    (by rw [show (p*t^2-q)*(6*e.natAbs) = 2*(3*(p*t^2-q))*e.natAbs by grind]; exact h1)
  have := Nat.mul_dvd_mul_left (Nat.gcd (p*q) C) (Nat.lcm_dvd aa h3)
  rwa [Nat.gcd_mul_lcm,← Nat.mul_assoc,Nat.mul_comm _ 6] at this

/-- A projective count even when the third coefficient is not coprime
to the other two. T bounds the divisor counts of (pq)³ and C³. -/
theorem rays {α : Type} {P : α → Prop} {T W L R : Nat}
    (hp : q ≤ p) (hq : 0 < q) (hc : 0 < C) (cop : p.Coprime q)
    (t1 : Count (fun i => i ∣ (p*q)^3) T) (t2 : Count (fun i => i ∣ C^3) T)
    (hl : 0 < L) (hL : 3*p*L^2 ≤ C) (hr : 0 < R)
    (hR : 4*(6*Nat.gcd (p*q) C)*W^2 ≤ (R*L*p)^2)
    (f : α → Point)
    (he : ∀ i, P i → Eqn (3*q) p C (f i) ∧ (f i).x ≤ W ∧ 0 < (f i).z)
    (hi : ∀ i, P i → ∀ j, P j → (f i).y*(f j).z = (f j).y*(f i).z → i = j) :
    Count P (T^4*R) := by
  let e (i j : α) := E p q C (f i) (f j)
  have diag (i : α) (h : P i) : e i i = 0 := by
    have h1 := congrArg (fun x : Nat => (x : Int)) (show _ = _ from (he i h).1)
    push_cast at h1
    unfold e E
    grind
  have hpp := Nat.lt_of_lt_of_le hq hp
  rw [show T^4*R = T*(T*(T*(T*R))) by grind]
  apply Polar.group t1 (Nat.mul_pos hpp hq) (fun i => (f i).z)
    (fun i => 3*q*(f i).x+3*p*(f i).y) e diag (fun i j => first_two hp hq (f i) (f j))
  intro A hA s
  obtain ⟨t,ht,_,hu⟩ := shear hp cop hc
  have hh : q ≤ p*t^2 := Nat.le_trans hp (Nat.le_mul_of_pos_right _ (Nat.pow_pos ht))
  apply Polar.group t2 hc (fun i => t*(f i).x+(f i).y)
    (fun i => 3*q*(f i).x+3*t*p*(f i).y) e (fun i h => diag i (hA i h))
    (fun i j => sheared hh (f i) (f j))
  intro B hB u
  have sub (i : α) (h : B i) := hA i (hB i h)
  have hk := Nat.mul_pos (by decide : 0 < 6) (Nat.gcd_pos_of_pos_right (p*q) hc)
  apply Angular.rays_scaled hk hpp hl hL hr hR f (fun i h => he i (sub i h)) _
    (fun i h j k => hi i (sub i h) j (sub j k))
  intro i h j k
  exact combine hp cop hu _ (s i (hB i h) j (hB j k)) (u i h j k)

/-- A collision together with one of its possible steps. -/
abbrev Entry := Nat × Quad

def coord (i : Entry) : Point :=
  ⟨(i.2.b-i.2.a)/i.1,(i.2.d-i.2.c)/i.1,i.1⟩

structure On (N W n J : Nat) (i : Entry) : Prop where
  pos : 0 < i.1
  bound : (coord i).x ≤ W
  good : Good N i.2
  red : Reduced i.1 i.2
  label : Label i.1 n J i.2

variable {N W n J g T L R : Nat} {i j : Entry}

private theorem diff {a b m : Nat} (h : a%m = b%m) (hl : a ≤ b) :
    b-a = m*((b-a)/m) := by
  have he : b-a = m*(b/m-a/m) := by
    rw [Nat.mul_sub]
    have := Nat.mod_add_div a m
    have := Nat.mod_add_div b m
    omega
  exact (Nat.mul_div_cancel' (show m ∣ b-a from ⟨_,he⟩)).symm

theorem On.diffs (h : On N W n J i) :
    i.2.b-i.2.a = i.1*(coord i).x ∧ i.2.d-i.2.c = i.1*(coord i).y := by
  obtain ⟨_,_,hac,hd⟩ := h.red
  have hg := h.good
  unfold Good at hg
  exact ⟨diff h.red.2.1 (by omega),diff (hac.symm.trans hd) (by omega)⟩

theorem On.eqn (h : On N W n J i) (hg : 0 < g) (hq : g*q = J) (hp : g*p = J+2*n^2)
    (hc : g*C = 8*n^4+12*J*n^2+6*J^2) : Eqn (3*q) p C (coord i) := by
  have h1 := h.label.conic
  rw [h.diffs.1,h.diffs.2,← hp,← hc] at h1
  rw [← hq] at h1
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hg (Nat.pow_pos (n := 2) h.pos))
  change g*i.1^2 * (3*q*(coord i).x^2) =
    g*i.1^2 * (3*p*(coord i).y^2 + C*i.1^2)
  grind

theorem On.balance (h : On N W n J i) (hn : 0 < n) :
    3*(i.2.a+i.2.b)*J = n*(4*n^2*i.1^2+3*(coord i).y^2) := by
  have h1 := h.label.conic
  rw [h.label.rem,h.label.gap,h.diffs.2] at h1
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 2) hn) (Nat.pow_pos (n := 2) h.pos))
  grind

/-- On one direction y/m the only free scale is a divisor of 6J. -/
theorem On.scale (h : On N W n J i) (hn : 0 < n) :
    Nat.gcd i.1 (coord i).y ∣ 6*J := by
  let m := i.1
  let s := i.2.a+i.2.b
  let y := (coord i).y
  have f : 3*s*J = n*(4*n^2*m^2+3*y^2) := h.balance hn
  let t := Nat.gcd m y
  have hm : t ∣ m := Nat.gcd_dvd_left _ _
  have hy : t ∣ y := Nat.gcd_dvd_right _ _
  have hd : t ∣ 3*s*J := by
    rw [f]
    apply Nat.dvd_trans _ (Nat.dvd_mul_left _ _)
    rw [Nat.pow_two m,Nat.pow_two y]
    exact Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_trans hm (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _))
      (Nat.dvd_trans (Nat.dvd_trans hy (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _))
  have hs : s = 2*i.2.a+m*(coord i).x := by
    have := h.diffs.1
    have hg := h.good
    unfold Good at hg
    unfold s m
    omega
  have hc : t.Coprime i.2.a := h.red.1.coprime_dvd_left hm
  apply hc.dvd_of_dvd_mul_right (m := 6*J)
  apply (Nat.dvd_add_iff_left (Nat.dvd_trans hm (Nat.dvd_mul_right _ (3*(coord i).x*J)))).mpr
  rw [show 6*J*i.2.a+m*(3*(coord i).x*J) = 3*s*J by rw [hs]; grind]
  exact hd

theorem On.unique (a : On N W n J i) (b : On N W n J j) (hn : 0 < n) (hj : 0 < J)
    (ht : Nat.gcd i.1 (coord i).y = Nat.gcd j.1 (coord j).y)
    (hd : (coord i).y*(coord j).z = (coord j).y*(coord i).z) : i = j := by
  have hm : i.1 = j.1 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (coord i).y a.pos)
    rw [ht,← Nat.gcd_mul_left,← ht,← Nat.gcd_mul_left]
    change (coord i).y*j.1 = (coord j).y*i.1 at hd
    rw [Nat.mul_comm i.1 j.1,Nat.mul_comm i.1 (coord j).y,← hd,Nat.mul_comm j.1 (coord i).y]
  have hy : (coord i).y = (coord j).y := by
    change (coord i).y*j.1 = (coord j).y*i.1 at hd
    rw [hm] at hd
    exact Nat.eq_of_mul_eq_mul_right b.pos hd
  have he : i.2.d-i.2.c = j.2.d-j.2.c := by rw [a.diffs.2,b.diffs.2,hm,hy]
  have hh : Label j.1 n J i.2 := hm ▸ a.label
  apply Prod.ext hm
  apply hh.injective b.label a.good b.good b.pos hn hj
  have hx : i.2.b-i.2.a = j.2.b-j.2.a := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 3) hj)
    rw [hh.conic,b.label.conic,he]
  simp only [point,hx,he]

/-- On a fixed ray the outer differences and both pair sums scale
as the square of the step. The reduced fractions a/m² then fix the step. -/
theorem On.ray_unique (a : On N W n J i) (b : On N W n J j) (hn : 0 < n) (hj : 0 < J)
    (hd : (coord i).y*(coord j).z = (coord j).y*(coord i).z) : i = j := by
  change (coord i).y*j.1 = (coord j).y*i.1 at hd
  have dy := congrArg (· ^ 2) hd
  have hs : (i.2.a+i.2.b)*j.1^2 = (j.2.a+j.2.b)*i.1^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 3) hj)
    have h1 := congrArg (· * j.1^2) (a.balance hn)
    have h2 := congrArg (· * i.1^2) (b.balance hn)
    grind
  have hx : (i.2.b-i.2.a)*j.1^2 = (j.2.b-j.2.a)*i.1^2 := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow,Nat.mul_pow,a.label.rem,b.label.rem,a.diffs.2,b.diffs.2,
      a.label.gap,b.label.gap]
    grind
  have ha : i.2.a*j.1^2 = j.2.a*i.1^2 := by
    have hi := a.good
    have hj' := b.good
    unfold Good at hi hj'
    rw [Nat.sub_mul,Nat.sub_mul] at hx
    rw [Nat.add_mul,Nat.add_mul] at hs
    have := Nat.mul_le_mul_right (j.1^2) (show i.2.a ≤ i.2.b by omega)
    have := Nat.mul_le_mul_right (i.1^2) (show j.2.a ≤ j.2.b by omega)
    omega
  have hm : i.1 = j.1 := by
    apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    apply Nat.dvd_antisymm
    · exact (a.red.1.pow_left 2).dvd_of_dvd_mul_left (by rw [ha]; exact Nat.dvd_mul_left _ _)
    · exact (b.red.1.pow_left 2).dvd_of_dvd_mul_left (by rw [← ha]; exact Nat.dvd_mul_left _ _)
  have hy : (coord i).y = (coord j).y := by
    rw [hm] at hd
    exact Nat.eq_of_mul_eq_mul_right b.pos hd
  exact a.unique b hn hj (by rw [hm,hy]) (by change _ * j.1 = _ * i.1; rw [hm,hy])

/-- Joint finite bound across all steps for fixed n,J. The p,q,C here
are obtained by dividing the three coefficients by g = gcd(J,2n²). -/
theorem joint (hn : 0 < n) (hj : 0 < J) (hg : 0 < g)
    (hq : g*q = J) (hp : g*p = J+2*n^2) (hc : g*C = 8*n^4+12*J*n^2+6*J^2)
    (cop : p.Coprime q)
    (t1 : Count (fun i => i ∣ (p*q)^3) T) (t2 : Count (fun i => i ∣ C^3) T)
    (hl : 0 < L) (hL : 3*p*L^2 ≤ C) (hr : 0 < R)
    (hR : 4*(6*Nat.gcd (p*q) C)*W^2 ≤ (R*L*p)^2) :
    Count (On N W n J) (T^4*R) := by
  have le : q ≤ p := Nat.le_of_mul_le_mul_left (by omega : g*q ≤ g*p) hg
  have qpos := Nat.pos_of_mul_pos_left (show 0 < g*q by omega)
  have cpos := Nat.pos_of_mul_pos_left (show 0 < g*C by
    rw [hc]; exact Nat.add_pos_right _ (Nat.mul_pos (by decide) (Nat.pow_pos hj)))
  apply rays le qpos cpos cop t1 t2 hl hL hr hR coord
  · exact fun _ h => ⟨h.eqn hg hq hp hc,h.bound,h.pos⟩
  exact fun _ h _ k => h.ray_unique k hn hj

end Erdos1206.ProgressionRays
