import Erdos1206.CubeRoots
import Erdos1206.Representative

/-!
Prime powers in the slope moment estimate. For a unit target, reduction
modulo ℓ separates all cube roots modulo ℓ^a unless ℓ = 3. At 3 it is
instead the last base-three digit that separates them.
-/
namespace Erdos1206.CubeRoots
open Sieve

variable {l a x y q d : Nat}

private theorem diff : (d : Int) ∣ (x : Int) - y ↔ x % d = y % d := by
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.natCast_emod, ← Int.natCast_emod, Int.natCast_inj]

private theorem cancel (hl : Prime l) {u v : Int} (hu : ¬ (l : Int) ∣ u)
    (h : (↑(l^a) : Int) ∣ v*u) : (↑(l^a) : Int) ∣ v := by
  rw [Int.ofNat_dvd_left] at hu ⊢
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  have hc : l.Coprime u.natAbs := by
    apply Nat.gcd_eq_one_iff.mpr
    intro t ht hd
    exact (hl.2 t ht).resolve_right (fun e => hu (e ▸ hd))
  exact (hc.pow_left a).dvd_of_dvd_mul_right h

private theorem unit_cube (hl : Prime l) (hx : ¬ l ∣ x) : ¬ (l : Int) ∣ (x : Int)^3 := by
  rw [← Int.natCast_pow, Int.natCast_dvd_natCast, Nat.pow_succ, Nat.pow_two]
  intro h
  exact hx ((hl.split h).elim (fun k => (hl.split k).elim id id) id)

private theorem down (ha : 0 < a) : l ∣ l^a := by
  simpa using Nat.pow_dvd_pow l (show 1 ≤ a from ha)

private theorem unit_of_cube (hl : Prime l) (ha : 0 < a) (hq : ¬ l ∣ q)
    (h : x^3 % (l^a) = q^3 % (l^a)) : ¬ l ∣ x := by
  intro hx
  have he := Int.dvd_trans (Int.natCast_dvd_natCast.mpr (down ha)) (diff.mpr h)
  push_cast at he
  have hd : (l : Int) ∣ (x : Int)^3 := by
    rw [Int.pow_succ]
    exact Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx)
  exact unit_cube hl hq (by simpa only [Int.sub_sub_self] using Int.dvd_sub hd he)

private theorem three : Prime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  have hp := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 3)
  have hn : d ≠ 2 := by rintro rfl; revert hd; decide
  omega

/-- Injectivity of lifting on each simple residue, with no existence
assumption about the other roots. -/
theorem lift_unique (hl : Prime l) (hne : l ≠ 3) (hy : ¬ l ∣ y)
    (h : x^3 % l^a = y^3 % l^a) (hm : x % l = y % l) : x % l^a = y % l^a := by
  obtain ⟨t,ht⟩ := diff.mpr hm
  have hd := diff.mpr h
  push_cast at hd
  rw [show (x : Int)^3 - (y : Int)^3 =
    ((x : Int) - y) * (3*(y : Int)^2 + l*t*((x : Int) + 2*y)) by grind] at hd
  apply diff.mp
  apply cancel hl _ hd
  intro hb
  have hh := Int.dvd_sub hb (Int.dvd_mul_of_dvd_left (c := (x : Int) + 2*y)
    (Int.dvd_mul_right (l : Int) t))
  rw [Int.add_sub_cancel, ← Int.natCast_pow, show (3 : Int) = ↑(3 : Nat) from rfl,
    ← Int.natCast_mul, Int.natCast_dvd_natCast] at hh
  have sy := (hl.split hh).resolve_left (fun h3 => hne (hl.eq three h3))
  rw [Nat.pow_two] at sy
  exact hy ((hl.split sy).elim id id)

private theorem mod3 (x : Nat) : x^3 % 3 = x % 3 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 3)
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with e|e|e <;> rw [e] <;> decide

/-- At 3, a unit cube congruence loses at most one digit. -/
theorem lift_three (hy : ¬ 3 ∣ y) (h : x^3 % 3^(a+1) = y^3 % 3^(a+1)) :
    x % 3^a = y % 3^a := by
  have e := congrArg (· % 3) h
  rw [Nat.mod_mod_of_dvd _ (down (Nat.succ_pos a)), Nat.mod_mod_of_dvd _ (down (Nat.succ_pos a)),
    mod3, mod3] at e
  obtain ⟨t,ht⟩ := diff.mpr e
  have hd := diff.mpr h
  rw [Nat.pow_succ', Int.natCast_mul] at hd
  push_cast at hd ht
  rw [show (x : Int)^3 - (y : Int)^3 =
    3 * (((x : Int) - y) * ((y : Int)^2 + 3*(y*t + t^2))) by grind] at hd
  have hd' := Int.dvd_of_mul_dvd_mul_left (by decide : (3 : Int) ≠ 0) hd
  rw [← Int.natCast_pow] at hd'
  apply diff.mp
  apply cancel three _ hd'
  intro hb
  have hh := Int.dvd_sub hb (Int.dvd_mul_right 3 ((y : Int)*t+t^2))
  rw [Int.add_sub_cancel, Int.natCast_dvd_natCast, Nat.pow_two] at hh
  exact hy ((three.split hh).elim id id)

private theorem rangeCount (n : Nat) : Count (fun i => i < n) n :=
  ⟨List.range n, by simp, fun _ h => List.mem_range.mpr h⟩

/-- At most three roots of any given unit cube modulo any prime power. -/
theorem power_fibre (hl : Prime l) (hq : ¬ l ∣ q) (a : Nat) :
    Count (fun x => x < l^a ∧ x^3 % l^a = q^3 % l^a) 3 := by
  cases a with
  | zero => exact ((rangeCount 1).le (by decide : 1 ≤ 3)).mono fun _ h => by simpa using h.1
  | succ a =>
    by_cases h3 : l = 3
    · subst l
      apply (rangeCount 3).pull (fun x => x/3^a)
      · intro x hx
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 3)), ← Nat.pow_succ']
        exact hx.1
      · intro x hx y hy e
        have ex := lift_three hq hx.2
        have ey := lift_three hq hy.2
        have h1 := Nat.div_add_mod x (3^a)
        rw [e, ex, ← ey, Nat.div_add_mod] at h1
        exact h1.symm
    apply (cube_fibre hl q).pull (fun x => x % l)
    · intro x hx
      refine ⟨Nat.mod_lt _ (by have := hl.1; omega), ?_⟩
      have e := congrArg (· % l) hx.2
      rw [Nat.mod_mod_of_dvd _ (down (Nat.succ_pos a)), Nat.mod_mod_of_dvd _ (down (Nat.succ_pos a))] at e
      rwa [← Nat.pow_mod]
    · intro x hx y hy e
      have he := lift_unique hl h3 (unit_of_cube hl (Nat.succ_pos a) hq hy.2)
        (hx.2.trans hy.2.symm) e
      rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at he

/-- The projectively primitive part of the polynomial divisibility event. -/
def Local (d x y : Nat) : Prop :=
  d.Coprime (Nat.gcd x y) ∧ (d : Int) ∣ (x : Int)*y*((x : Int)^3 - (y : Int)^3)

def Residues (d : Nat) (r : Nat × Nat) : Prop :=
  r.1 < d ∧ r.2 < d ∧ Local d r.1 r.2

private theorem axis (hl : Prime l) (hx : l ∣ x) (hy : ¬ l ∣ y)
    (h : (↑(l^a) : Int) ∣ (x : Int)*y*((x : Int)^3 - (y : Int)^3)) : l^a ∣ x := by
  have hn : ¬ (l : Int) ∣ (x : Int)^3 - (y : Int)^3 := by
    intro he
    have hd : (l : Int) ∣ (x : Int)^3 := by
      rw [Int.pow_succ]
      exact Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx)
    exact unit_cube hl hy (by simpa only [Int.sub_sub_self] using Int.dvd_sub hd he)
  exact Int.natCast_dvd_natCast.mp (cancel hl
    (fun hd => hy (Int.natCast_dvd_natCast.mp hd)) (cancel hl hn h))

theorem power_cases (hl : Prime l) (ha : 0 < a) (h : Local (l^a) x y) :
    l^a ∣ x ∨ l^a ∣ y ∨ (¬ l ∣ y) ∧ x^3 % l^a = y^3 % l^a := by
  have prim (hx : l ∣ x) (hy : l ∣ y) : False := by
    have e := Nat.gcd_eq_one_iff.mp h.1 l (down ha) (Nat.dvd_gcd hx hy)
    have := hl.1
    omega
  by_cases hx : l ∣ x
  · exact Or.inl (axis hl hx (prim hx) h.2)
  by_cases hy : l ∣ y
  · right; left
    apply axis hl hy hx
    rw [show (y : Int)*x*((y : Int)^3 - (x : Int)^3) =
      -((x : Int)*y*((x : Int)^3 - (y : Int)^3)) by grind]
    exact Int.dvd_neg.mpr h.2
  right; right
  refine ⟨hy, diff.mp ?_⟩
  have hh := h.2
  rw [Int.mul_comm] at hh
  push_cast
  apply cancel hl _ hh
  rw [← Int.natCast_mul, Int.natCast_dvd_natCast]
  exact fun hd => (hl.split hd).elim hx hy

/-- The uniform local estimate from (29), including the ramified prime. -/
theorem power_count (hl : Prime l) (ha : 0 < a) : Count (Residues (l^a)) (5*l^a) := by
  let m := l^a
  have A : Count (fun r : Nat × Nat => r.1 = 0 ∧ r.2 < m) m :=
    (rangeCount m).pull Prod.snd (fun _ h => h.2)
      (fun _ h _ k e => Prod.ext (h.1.trans k.1.symm) e)
  have B : Count (fun r : Nat × Nat => r.1 < m ∧ r.2 = 0) m :=
    (rangeCount m).pull Prod.fst (fun _ h => h.1)
      (fun _ h _ k e => Prod.ext e (h.2.trans k.2.symm))
  have C : Count (fun r : Nat × Nat =>
      r.1 < m ∧ r.2 < m ∧ (¬ l ∣ r.2) ∧ r.1^3 % m = r.2^3 % m) (m*3) := by
    apply ((rangeCount m).mono (P' := fun i => i < m ∧ ¬ l ∣ i) (fun _ h => h.1)).index
      (fun i (r : Nat × Nat) => r.2 = i)
    · exact fun r h => ⟨_,⟨h.2.1,h.2.2.1⟩,rfl⟩
    intro i hi
    apply (power_fibre hl hi.2 a).pull Prod.fst
    · rintro r ⟨⟨hr,_,_,he⟩,rfl⟩; exact ⟨hr,he⟩
    · exact fun _ h _ k e => Prod.ext e (h.2.trans k.2.symm)
  apply (((A.union B).union C).le (show m+m+m*3 ≤ 5*m by omega)).mono
  rintro r ⟨hx,hy,h⟩
  rcases power_cases hl ha h with d|d|d
  · exact Or.inl (Or.inl ⟨(Nat.mod_eq_of_lt hx).symm.trans (Nat.mod_eq_zero_of_dvd d),hy⟩)
  · exact Or.inl (Or.inr ⟨hx,(Nat.mod_eq_of_lt hy).symm.trans (Nat.mod_eq_zero_of_dvd d)⟩)
  · exact Or.inr ⟨hx,hy,d⟩

private theorem polynomial :
    (d : Int) ∣ (x : Int)*y*((x : Int)^3-(y : Int)^3) ↔
      x*y*x^3 % d = x*y*y^3 % d := by
  rw [← diff]
  push_cast
  rw [Int.mul_sub]

/-- Restricting to a factor and reducing preserves both tests. -/
theorem Local.reduce {m : Nat} (h : Local m x y) (hd : 0 < d) (hm : d ∣ m) :
    Residues d (x%d,y%d) := by
  refine ⟨Nat.mod_lt _ hd, Nat.mod_lt _ hd, ?_, ?_⟩
  · apply Nat.gcd_eq_one_iff.mpr
    intro k hk hk'
    obtain ⟨kx,ky⟩ := Nat.dvd_gcd_iff.mp hk'
    exact Nat.gcd_eq_one_iff.mp h.1 k (Nat.dvd_trans hk hm)
      (Nat.dvd_gcd ((Nat.dvd_mod_iff hk).mp kx) ((Nat.dvd_mod_iff hk).mp ky))
  · have hh := polynomial.mp (Int.dvd_trans (Int.natCast_dvd_natCast.mpr hm) h.2)
    apply polynomial.mpr
    have reduce (u : Nat) :
        x % d * (y % d) * (u % d)^3 % d = x*y*u^3 % d := by
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod x y, ← Nat.mul_mod]
    exact (reduce x).trans (hh.trans (reduce y).symm)

private theorem crt_eq {m n : Nat} (h : m.Coprime n) (hx : x < m*n) (hy : y < m*n)
    (e : x%m = y%m) (f : x%n = y%n) : x = y := by
  have he := diff.mpr e
  have hf := diff.mpr f
  rw [Int.ofNat_dvd_left] at he hf
  have eq := diff.mp (Int.ofNat_dvd_left.mpr (h.mul_dvd_of_dvd_of_dvd he hf))
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at eq

theorem product_count {m n b c : Nat} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    (A : Count (Residues m) b) (B : Count (Residues n) c) :
    Count (Residues (m*n)) (b*c) := by
  apply A.index (fun i (r : Nat × Nat) => (r.1%m,r.2%m) = i)
  · exact fun _ hr => ⟨_,hr.2.2.reduce hm (Nat.dvd_mul_right _ _),rfl⟩
  intro i _
  apply B.pull (fun r => (r.1%n,r.2%n))
  · exact fun _ hr => hr.1.2.2.reduce hn (Nat.dvd_mul_left _ _)
  intro x hx y hy e
  obtain ⟨u,v⟩ := Prod.mk.inj (hx.2.trans hy.2.symm)
  obtain ⟨s,t⟩ := Prod.mk.inj e
  exact Prod.ext (crt_eq h hx.1.1 hy.1.1 u s) (crt_eq h hx.1.2.1 hy.1.2.1 v t)

/-- Take ps to list the distinct prime divisors of d. Extra entries are allowed. -/
theorem residue_count (hd : 0 < d) (ps : List Nat)
    (hps : ∀ l, Prime l → l ∣ d → l ∈ ps) :
    Count (Residues d) (5^ps.length*d) := by
  induction d using Nat.strongRecOn generalizing ps with
  | ind d ih =>
    by_cases h : d = 1
    · subst d
      have h1 : Count (Residues 1) 1 := by
        apply Count.single
        rintro x ⟨hx,hy,_⟩ y ⟨hx',hy',_⟩
        exact Prod.ext (by omega) (by omega)
      exact h1.le (by rw [Nat.mul_one]; exact Nat.pow_pos (by decide))
    obtain ⟨p,hp,hpd⟩ := Representative.factor (show 1 < d by omega)
    obtain ⟨e,n,he,hn,hpn⟩ := Divisors.extract p hp.1 d hd
    have he0 : 0 < e := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp only [Nat.pow_zero,Nat.one_mul] at he
      exact hpn (he ▸ hpd)
    have hnd : n ∣ d := ⟨p^e, by rw [he,Nat.mul_comm]⟩
    have lt : n < d := Nat.lt_of_le_of_ne (Nat.le_of_dvd hd hnd) (fun f => hpn (f ▸ hpd))
    have hc : p.Coprime n := by
      apply Nat.gcd_eq_one_iff.mpr
      exact fun t ht htn => (hp.2 t ht).resolve_right (fun k => hpn (k ▸ htn))
    have hn' := ih n lt hn (ps.erase p) (by
      intro l hl hln
      have ne : l ≠ p := fun f => hpn (f ▸ hln)
      exact (List.mem_erase_of_ne ne).mpr (hps l hl (Nat.dvd_trans hln hnd)))
    have hh := product_count (Nat.pow_pos (show 0 < p by have := hp.1; omega)) hn
      (hc.pow_left e) (power_count hp he0) hn'
    have hm := hps p hp hpd
    have plen : (ps.erase p).length+1 = ps.length := by
      rw [List.length_erase_of_mem hm]
      have := List.length_pos_of_mem hm
      omega
    rw [he, ← plen,Nat.pow_succ, show 5^(ps.erase p).length*5*(p^e*n) =
        5*p^e*(5^(ps.erase p).length*n) by grind]
    exact hh

/-- A dyadic rectangle in (p,h) with q = p-h, in the coordinates of (28). -/
def SlopeBox (P H d : Nat) (r : Nat × Nat) : Prop :=
  P ≤ r.1 ∧ r.1 < 2*P ∧ H ≤ r.2 ∧ r.2 < 2*H ∧ r.2 < r.1 ∧
  Local d r.1 (r.1-r.2)

private theorem position {B : Nat} (hx : B ≤ x) (hy : B ≤ y) (e : x%d = y%d)
    (k : (x-B)/d = (y-B)/d) : x = y := by
  have g : (x-B)%d = (y-B)%d := by
    apply diff.mp
    rw [Int.natCast_sub hx,Int.natCast_sub hy,show (x : Int)-B-(y-B) = (x : Int)-y by omega]
    exact diff.mpr e
  have h := Nat.div_add_mod (x-B) d
  rw [g,k,Nat.div_add_mod] at h
  omega

/-- Finite form of the input to the divisor expansion in (29). The cover
size times d is at most 4·5^ω(d)·P·H when d ≤ min(P,H). -/
theorem box_count {P H : Nat} (hd : 0 < d) (hp : d ≤ P) (hh : d ≤ H)
    (ps : List Nat) (hps : ∀ l, Prime l → l ∣ d → l ∈ ps) :
    ∃ b, Count (SlopeBox P H d) b ∧ d*b ≤ 4*5^ps.length*P*H := by
  refine ⟨5^ps.length*d*((P/d+1)*(H/d+1)), ?_, ?_⟩
  · apply (residue_count hd ps hps).index
      (fun i (r : Nat × Nat) => (r.1%d,(r.1-r.2)%d) = i)
    · exact fun _ h => ⟨_,h.2.2.2.2.2.reduce hd (Nat.dvd_refl d),rfl⟩
    intro i _
    apply (rangeCount (P/d+1)).index (fun j (r : Nat × Nat) => (r.1-P)/d = j)
    · rintro x ⟨⟨_,h,_⟩,_⟩
      exact ⟨_,Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)),rfl⟩
    intro j _
    apply (rangeCount (H/d+1)).pull (fun r => (r.2-H)/d)
    · rintro x ⟨⟨⟨_,_,_,h,_⟩,_⟩,_⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    rintro ⟨p,h⟩ ⟨⟨⟨hp',_,hh',_,hlt,_⟩,ex⟩,ix⟩ ⟨q,k⟩ ⟨⟨⟨hq,_,hk,_,klt,_⟩,ey⟩,iy⟩ e
    simp only at *
    obtain ⟨u,v⟩ := Prod.mk.inj (ex.trans ey.symm)
    have pq := position hp' hq u (ix.trans iy.symm)
    subst q
    have gh : h%d = k%d := by
      have g := diff.mpr v.symm
      rw [Int.natCast_sub (Nat.le_of_lt klt),Int.natCast_sub (Nat.le_of_lt hlt),
        show (p : Int)-k-(p-h) = (h : Int)-k by omega] at g
      exact diff.mp g
    exact Prod.ext rfl (position hh' hk gh e)
  · have step {M : Nat} (h : d ≤ M) : d*(M/d+1) ≤ 2*M := by
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.mul_div_le M d
      omega
    have b := Nat.mul_le_mul_left (5^ps.length) (Nat.mul_le_mul (step hp) (step hh))
    grind

end Erdos1206.CubeRoots
