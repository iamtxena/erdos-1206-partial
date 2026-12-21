import Erdos1206.Local

/-!
Collisions on arbitrarily short fixed multiplicative intervals in any
fixed residue class. Use a rational slope p/q close to 1 in the conic
construction, then dilate. The two parameters p,q can both be 1 mod D.
-/
namespace Erdos1206.Narrow
open Collisions

private theorem identity {A B C E z w L p q : Nat}
    (hz : z^2 ≥ w^2) (hr : q^3*z = p^3*w)
    (ha : A + 3*(z^2-w^2) + 6*z*L = L^2) (hc : C = A+12*z*L)
    (he : E + 6*w*L = L^2 + 3*(z^2-w^2)) (hb : B = E+12*w*L) :
    (q*A)^3+(p*B)^3 = (q*C)^3+(p*E)^3 := by
  let H := 3*(z^2-w^2)
  have hh : H + 3*w^2 = 3*z^2 := by
    have := Nat.sub_add_cancel hz
    unfold H
    grind
  let F := 36*L*((L^2+H)^2+12*w^2*L^2)
  change A + H + 6*z*L = L^2 at ha
  change E + 6*w*L = L^2 + H at he
  have ha' : C^3 = A^3+z*F := by unfold F; grind
  have hb' : B^3 = E^3+w*F := by unfold F; grind
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,ha',hb']
  grind

private theorem separate {A B C E p q D W U : Nat} (hp : p = q+D)
    (ha : W ≤ A+U) (hb : B ≤ W+U) (hc : C ≤ W+U) (he : W ≤ E+U)
    (hu : (p+q)*U ≤ D*W) : q*C ≤ p*E ∧ p*B ≤ q*A + 2*D*W := by
  subst p
  have h1 := Nat.mul_le_mul_left q hc
  have h2 := Nat.mul_le_mul_left (q+D) he
  have h3 := Nat.mul_le_mul_left (q+D) hb
  have h4 := Nat.mul_le_mul_left q ha
  constructor <;> grind

private theorem bounds {A B C E z w L p q R D : Nat}
    (hd : 0 < D) (hq : q = 4*R*D+1) (hp : p = q+D)
    (hw : 0 < w) (hzw : w ≤ z) (hl : 100*(4*R+1)*z < L)
    (ha : A + 3*(z^2-w^2) + 6*z*L = L^2) (hc : C = A+12*z*L)
    (he : E + 6*w*L = L^2 + 3*(z^2-w^2)) (hb : B = E+12*w*L) :
    0 < q*A ∧ q*A < q*C ∧ q*C ≤ p*E ∧ p*E < p*B ∧ R*(p*B) ≤ (R+1)*(q*A) := by
  have hz : 0 < z := by omega
  have hL : 0 < L := by omega
  have hq' : 0 < q := by omega
  have hp' : 0 < p := by omega
  have h1 := Nat.le_mul_of_pos_left z (Nat.succ_pos (4*R))
  have hzL : 100*z < L := by grind
  have hz2 : z^2 ≤ z*L := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  have hwL := Nat.mul_le_mul_right L hzw
  have hs := Nat.sub_le (z^2) (w^2)
  have h2 := Nat.mul_le_mul_right L (Nat.le_of_lt hzL)
  have h3 := Nat.pow_pos (n := 2) hL
  have ha1 : L^2 ≤ A+9*z*L := by grind
  have ha2 : L^2 ≤ 2*A := by grind
  have hc1 : C ≤ L^2+9*z*L := by grind
  have he1 : L^2 ≤ E+9*z*L := by grind
  have hb1 : B ≤ L^2+9*z*L := by grind
  have hcost : (p+q)*(9*z*L) ≤ D*L^2 := by
    have h4 : 9*(p+q) ≤ D*(100*(4*R+1)) := by grind
    have h5 := Nat.mul_le_mul_right (z*L) h4
    have h6 := Nat.mul_le_mul_left D (Nat.mul_le_mul_right L (Nat.le_of_lt hl))
    grind
  obtain ⟨hm,h4⟩ := separate hp ha1 hb1 hc1 he1 hcost
  refine ⟨Nat.mul_pos hq' (by omega),Nat.mul_lt_mul_of_pos_left ?_ hq',?_,
    Nat.mul_lt_mul_of_pos_left ?_ hp',?_⟩
  · have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 12) hz) hL
    omega
  · exact hm
  · have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 12) hw) hL
    omega
  · have h5 := Nat.mul_le_mul_left R h4
    have h6 := Nat.mul_le_mul_left (R*2*D) ha2
    have h7 := Nat.mul_le_mul_right A (show 4*R*D ≤ q by omega)
    grind

def Same (D s : Nat) (u : Quad) :=
  u.a % D = s % D ∧ u.b % D = s % D ∧ u.c % D = s % D ∧ u.d % D = s % D

private theorem residue {A B C E z w L p q D : Nat}
    (hq : q%D = 1%D) (hp : p%D = 1%D)
    (hw : D ∣ w) (hz : D ∣ z) (hl : L%D = 1%D)
    (ha : A + 3*(z^2-w^2) + 6*z*L = L^2) (hc : C = A+12*z*L)
    (he : E + 6*w*L = L^2 + 3*(z^2-w^2)) (hb : B = E+12*w*L) :
    Same D 1 ⟨q*A,p*B,q*C,p*E⟩ := by
  have plus (t u : Nat) (h : D ∣ u) : (t+u)%D = t%D := by
    obtain ⟨i,rfl⟩ := h
    exact Nat.add_mul_mod_self_left _ _ _
  have mul {x y : Nat} (h : x%D = 1%D) (h' : y%D = 1%D) : x*y%D = 1%D := by
    rw [Nat.mul_mod,h,h',← Nat.mul_mod,Nat.one_mul]
  have dvd (a b : Nat) (h : D ∣ b) : D ∣ a*b*L :=
    Nat.dvd_trans (Nat.dvd_trans h (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  have hh : D ∣ 3*(z^2-w^2) := by
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.dvd_trans (Nat.dvd_sub (Nat.dvd_trans hz (Nat.dvd_mul_right _ _))
      (Nat.dvd_trans hw (Nat.dvd_mul_right _ _))) (Nat.dvd_mul_left _ _)
  have hl' : L^2%D = 1%D := by rw [Nat.pow_two]; exact mul hl hl
  have ha' : A%D = 1%D := by
    rw [← plus A _ hh,← plus _ _ (dvd 6 z hz),ha,hl']
  have he' : E%D = 1%D := by rw [← plus E _ (dvd 6 w hw),he,plus _ _ hh,hl']
  exact ⟨mul hq ha',mul hp (by rw [hb,plus _ _ (dvd 12 w hw),he']),
    mul hq (by rw [hc,plus _ _ (dvd 12 z hz),ha']),mul hp he'⟩

/-- A collision as close to the diagonal as desired, with all four
bases congruent to 1 modulo D. -/
theorem seed (D R : Nat) (hd : 0 < D) :
    ∃ u : Quad, Good u.b u ∧ R*u.b ≤ (R+1)*u.a ∧ Same D 1 u := by
  let q := 4*R*D+1
  let p := q+D
  let w := q^3*D
  let z := p^3*D
  let L := 100*(4*R+1)*z+1
  let A := L^2 - (3*(z^2-w^2)+6*z*L)
  let C := A+12*z*L
  let E := L^2+3*(z^2-w^2)-6*w*L
  let B := E+12*w*L
  have hw : 0 < w := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hd
  have hzw : w ≤ z := Nat.mul_le_mul_right D (Nat.pow_le_pow_left (by unfold p; omega) 3)
  have hl : 100*(4*R+1)*z < L := Nat.lt_succ_self _
  have h1 := Nat.le_mul_of_pos_left z (Nat.succ_pos (4*R))
  have hzL : 100*z < L := by grind
  have h2 := Nat.mul_le_mul_right L (Nat.le_of_lt hzL)
  have h3 := Nat.mul_le_mul_right L hzw
  have h4 : z^2 ≤ z*L := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  have h5 := Nat.sub_le (z^2) (w^2)
  have ha : A + 3*(z^2-w^2) + 6*z*L = L^2 := by
    rw [Nat.add_assoc]
    exact Nat.sub_add_cancel (by grind)
  have he : E + 6*w*L = L^2 + 3*(z^2-w^2) := Nat.sub_add_cancel (by grind)
  obtain ⟨hpos,hac,hce,heb,hb⟩ := bounds (p := p) (q := q) (B := B) (C := C)
    hd rfl rfl hw hzw hl ha rfl he rfl
  have hq : q%D = 1%D := by unfold q; rw [Nat.add_comm,Nat.add_mul_mod_self_right]
  have hp : p%D = 1%D := by unfold p; rw [Nat.add_mod_right,hq]
  have hld : L%D = 1%D := by
    unfold L z
    rw [← Nat.mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_right]
  refine ⟨⟨q*A,p*B,q*C,p*E⟩,⟨hpos,hac,hce,heb,Nat.le_refl _,?_⟩,hb,
    residue hq hp (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _) hld ha rfl he rfl⟩
  exact identity (Nat.pow_le_pow_left hzw 2) (by unfold z w; grind) ha rfl he rfl

def dil (t : Nat) (u : Quad) : Quad := ⟨t*u.a,t*u.b,t*u.c,t*u.d⟩

private theorem scale {D s t : Nat} {u : Quad} (ht : t%D = s%D) (hu : Same D 1 u) :
    Same D s (dil t u) := by
  have aux {x : Nat} (h : x%D = 1%D) : t*x%D = s%D := by
    rw [Nat.mul_mod,h,← Nat.mul_mod,Nat.mul_one,ht]
  exact ⟨aux hu.1,aux hu.2.1,aux hu.2.2.1,aux hu.2.2.2⟩

/-- Linearly many collisions in (N,N+N/R], with every endpoint in
the prescribed residue class. All are monochromatic for any colouring
invariant under multiplication by numbers congruent to 1 modulo D. -/
theorem many (D R s : Nat) (hd : 0 < D) :
    ∃ C, 0 < C ∧ ∃ v : Quad, Good v.b v ∧ ∀ N K : Nat, C*K ≤ N → ∀ g, Local.Invariant D g →
      Blocks.Many (fun u : Quad => Good u.b u ∧ N < u.a ∧ R*u.b ≤ (R+1)*N ∧ Same D s u ∧
        g u.a = g u.b ∧ g u.c = g u.b ∧ g u.d = g u.b ∧ ∃ t, u = dil t v) K := by
  obtain ⟨u,⟨ha,hac,hcd,hdb,_,he⟩,hr,hu⟩ := seed D (2*R) hd
  let C := (2*R+1)*(D+s)*u.a
  have haD := Nat.mul_pos hd ha
  refine ⟨C,Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by omega)) ha,
    u,⟨ha,hac,hcd,hdb,Nat.le_refl _,he⟩,fun N K hN g hg => ?_⟩
  let t (i : Nat) := (N/(D*u.a)+i)*D+s
  have hi : Blocks.Many (fun i => 0 < i ∧ i ≤ K) K :=
    ⟨List.range' 1 K,List.nodup_range',by simp,fun _ h => by have := List.mem_range'_1.mp h; omega⟩
  apply hi.map (fun i => dil (t i) u)
  · rintro i ⟨hi,hk⟩
    have ht : 0 < t i := by
      have := Nat.mul_pos (Nat.add_pos_right (N/(D*u.a)) hi) hd
      unfold t
      omega
    have hs : (t i)%D = s%D := by unfold t; rw [Nat.add_comm,Nat.add_mul_mod_self_right]
    have hlo : N < t i*u.a := by
      have := Nat.lt_mul_div_succ N haD
      have h1 := Nat.mul_le_mul_left (D*u.a) (show N/(D*u.a)+1 ≤ N/(D*u.a)+i by omega)
      have h2 := Nat.mul_le_mul_right u.a (Nat.le_add_right ((N/(D*u.a)+i)*D) s)
      unfold t
      grind
    have hhi : R*(t i*u.b) ≤ (R+1)*N := by
      have h1 : t i*u.a ≤ N+(D+s)*K*u.a := by
        have h1 := Nat.div_mul_le_self N (D*u.a)
        have h2 := Nat.mul_le_mul_right (D*u.a) hk
        have h3 := Nat.le_mul_of_pos_right (s*u.a) (show 0 < K by omega)
        unfold t
        grind
      have h2 := Nat.mul_le_mul_left (2*R+1) h1
      have h3 := Nat.mul_le_mul_left (t i) hr
      unfold C at hN
      grind
    have hc := hg _ _ ht ha hu.1
    have hb := hg _ u.b ht (by omega) hu.2.1
    refine ⟨⟨Nat.mul_pos ht ha,Nat.mul_lt_mul_of_pos_left hac ht,Nat.mul_le_mul_left _ hcd,
      Nat.mul_lt_mul_of_pos_left hdb ht,Nat.le_refl _,?_⟩,hlo,hhi,scale hs hu,
      hc.trans hb.symm,(hg _ _ ht (by omega) hu.2.2.1).trans hb.symm,
      (hg _ _ ht (by omega) hu.2.2.2).trans hb.symm,t i,rfl⟩
    simp only [dil,Nat.mul_pow,← Nat.mul_add,he]
  · intro i _ j _ he
    have h1 := Nat.eq_of_mul_eq_mul_right ha (congrArg Quad.a he : t i*u.a = t j*u.a)
    unfold t at h1
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel h1))

end Erdos1206.Narrow
