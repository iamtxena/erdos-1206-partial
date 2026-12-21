import Erdos1206.Angular
import Erdos1206.Sieve

/-!
Round 26. Unified label costs for the two diagonal coefficients in
`Angular.count`. `NormCost m T` says: for any family with
m ∣ 3x²+z², the polar congruence m ∣ 2(3xx'+zz') can be imposed at the
cost of a factor T. It is multiplicative over coprime factors, holds for
the old `Cost`, and costs a *single* label at any power of a prime ℓ for
which −3 is not a square mod ℓ (descent). Thus split, inert and
binary (2, 3) prime-power labels can be mixed prime by prime.
-/
namespace Erdos1206.Labels
open Sieve

def NormCost (m T : Nat) : Prop :=
  ∀ {α : Type} {P : α → Prop} {B : Nat} (x z : α → Nat),
    (∀ i, P i → (m : Int) ∣ 3*(x i : Int)^2+(z i : Int)^2) →
    (∀ Q : α → Prop, (∀ i, Q i → P i) →
      (∀ i, Q i → ∀ j, Q j → (m : Int) ∣ 2*(3*(x i : Int)*x j+(z i : Int)*z j)) →
      Count Q B) → Count P (T*B)

theorem of_cost {m T : Nat} (h : Angular.Cost m T) (hm : 0 < m) : NormCost m T :=
  fun x z hz hc => Angular.norm_cover h hm x z hz hc

theorem one : NormCost 1 1 := by
  intro α P B x z _ hc
  rw [Nat.one_mul]
  exact hc P (fun _ h => h) (fun _ _ _ _ => Int.one_dvd _)

theorem mono {m T T' : Nat} (h : NormCost m T) (hT : T ≤ T') : NormCost m T' :=
  fun x z hz hc => (h x z hz hc).le (Nat.mul_le_mul_right _ hT)

private theorem int_cop {a b : Nat} (hc : a.Coprime b) {v : Int}
    (ha : (a : Int) ∣ v) (hb : (b : Int) ∣ v) : (↑(a*b) : Int) ∣ v := by
  rw [Int.ofNat_dvd_left] at ha hb ⊢
  exact hc.mul_dvd_of_dvd_of_dvd ha hb

/-- Coprime factors multiply their costs. -/
theorem mul {m₁ m₂ T₁ T₂ : Nat} (hc : m₁.Coprime m₂)
    (h₁ : NormCost m₁ T₁) (h₂ : NormCost m₂ T₂) : NormCost (m₁*m₂) (T₁*T₂) := by
  intro α P B x z hz hcount
  rw [Nat.mul_assoc]
  apply h₁ x z
  · intro i hi
    exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right _ _)) (hz i hi)
  intro Q hQ s₁
  apply h₂ x z
  · intro i hi
    exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left _ _)) (hz i (hQ i hi))
  intro S hS s₂
  apply hcount S (fun i h => hQ i (hS i h))
  intro i hi j hj
  exact int_cop hc (s₁ i (hS i hi) j (hS j hj)) (s₂ i hi j hj)

/-- Bézout over the naturals with integer coefficients. -/
theorem bezout (a b : Nat) : ∃ s t : Int, s*a + t*b = (Nat.gcd a b : Int) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 m n _ ih =>
    obtain ⟨s,t,h⟩ := ih
    rw [Nat.gcd_rec m n]
    refine ⟨t - s*(n/m : Nat), s, ?_⟩
    have hd := Nat.mod_add_div n m
    have hd' : ((n % m : Nat) : Int) + (m : Int)*((n/m : Nat) : Int) = n := by exact_mod_cast hd
    rw [← h, ← hd']
    grind

/-- If −3 is not a square mod the prime ℓ, then ℓ ∣ 3x²+z² forces ℓ ∣ x, z. -/
theorem inert_step {l x z : Nat} (hl : Prime l) (hn : ∀ r : Int, ¬ (l : Int) ∣ r^2+3)
    (h : l ∣ 3*x^2+z^2) : l ∣ x ∧ l ∣ z := by
  have hx : l ∣ x := by
    apply Classical.byContradiction
    intro hx
    have hg : Nat.gcd x l = 1 := by
      rcases hl.2 _ (Nat.gcd_dvd_right x l) with e | e
      · exact e
      · exact False.elim (hx (e ▸ Nat.gcd_dvd_left x l))
    obtain ⟨s,t,hb⟩ := bezout x l
    rw [hg] at hb
    apply hn (s*z)
    obtain ⟨c,hc⟩ := h
    have hc' : 3*(x : Int)^2+(z : Int)^2 = l*c := by exact_mod_cast hc
    refine ⟨s^2*c + 3*t*(s*x+1), ?_⟩
    have hsx : s*(x : Int) = 1 - t*l := by omega
    have e1 : (s*z)^2+3 = s^2*(3*(x : Int)^2+(z : Int)^2) - 3*((s*x)^2-1) := by grind
    rw [e1, hc', hsx]
    grind
  refine ⟨hx, ?_⟩
  have h3 : l ∣ 3*x^2 := Nat.dvd_trans hx ⟨3*x, by grind⟩
  have hz2 : l ∣ z*z := by
    have := (Nat.dvd_add_right h3).mp h
    rwa [Nat.pow_two] at this
  exact (hl.split hz2).elim id id

/-- Descent: ℓ^a ∣ 3x²+z² gives ℓ^⌈a/2⌉ ∣ x and z. -/
theorem descent {l : Nat} (hl : Prime l) (hn : ∀ r : Int, ¬ (l : Int) ∣ r^2+3) :
    ∀ a x z : Nat, l^a ∣ 3*x^2+z^2 → l^((a+1)/2) ∣ x ∧ l^((a+1)/2) ∣ z
  | 0, _, _, _ => ⟨by simp, by simp⟩
  | 1, x, z, h => by
      have := inert_step hl hn (by simpa using h)
      simpa using this
  | a+2, x, z, h => by
      have h1 : l ∣ 3*x^2+z^2 :=
        Nat.dvd_trans (by simpa using Nat.pow_dvd_pow l (show 1 ≤ a+2 by omega)) h
      obtain ⟨⟨x₁,rfl⟩,⟨z₁,rfl⟩⟩ := inert_step hl hn h1
      have hl0 : 0 < l^2 := Nat.pow_pos (by have := hl.1; omega)
      have h2 : l^a ∣ 3*x₁^2+z₁^2 := by
        have e : 3*(l*x₁)^2+(l*z₁)^2 = l^2*(3*x₁^2+z₁^2) := by grind
        rw [e, show l^(a+2) = l^2*l^a by grind] at h
        exact Nat.dvd_of_mul_dvd_mul_left hl0 h
      obtain ⟨d1,d2⟩ := descent hl hn a x₁ z₁ h2
      have e : (a+2+1)/2 = (a+1)/2+1 := by omega
      rw [e, Nat.pow_succ, Nat.mul_comm (l^((a+1)/2)) l]
      exact ⟨Nat.mul_dvd_mul_left l d1, Nat.mul_dvd_mul_left l d2⟩

/-- At any power of an inert prime (−3 a nonsquare), a single label. -/
theorem inert {l a : Nat} (hl : Prime l) (hn : ∀ r : Int, ¬ (l : Int) ∣ r^2+3) :
    NormCost (l^a) 1 := by
  intro α P B x z hz hc
  rw [Nat.one_mul]
  have nat (i : α) (hi : P i) : l^a ∣ 3*x i^2+z i^2 := by
    have := hz i hi
    rw [Int.ofNat_dvd_left] at this
    exact_mod_cast this
  apply hc P (fun _ h => h)
  intro i hi j hj
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := descent hl hn a _ _ (nat i hi)
  obtain ⟨u',hu'⟩ := (descent hl hn a _ _ (nat j hj)).1
  obtain ⟨v',hv'⟩ := (descent hl hn a _ _ (nat j hj)).2
  have hle : l^a ∣ l^((a+1)/2)*l^((a+1)/2) := by
    rw [← Nat.pow_add]; exact Nat.pow_dvd_pow l (by omega)
  have hpair : l^a ∣ 3*x i*x j + z i*z j := by
    rw [hu,hv,hu',hv']
    apply Nat.dvd_trans hle
    exact ⟨3*u*u'+v*v', by grind⟩
  have : (↑(l^a) : Int) ∣ 3*(x i : Int)*x j+(z i : Int)*z j := by
    rw [Int.ofNat_dvd_left]; exact_mod_cast hpair
  exact Int.dvd_mul_of_dvd_right this

section
open Spacing Polar Angular
variable {p q C L R W : Nat}

/-- `Angular.count` with the unified costs: each diagonal coefficient may
mix split roots of −3, single inert labels and binary labels prime by prime
(combine with `mul`, `inert`, `of_cost`). -/
theorem count {α : Type} {P : α → Prop} {T U V : Nat}
    (hp : 0 < p) (_hq : 0 < q) (hc : 0 < C) (hC : p^3 = q^3+C)
    (cop : p.Coprime q) (cp : p.Coprime C) (cq : q.Coprime C)
    (tp : NormCost p T) (tq : NormCost q U) (tc : Count (fun i => i ∣ C) V)
    (hl : 0 < L) (hL : 3*p*L^2 ≤ C) (hr : 0 < R) (hR : 24*W^2 ≤ (R*L*p)^2)
    (f : α → Point)
    (he : ∀ i, P i → Eqn (3*q) p C (f i) ∧ (f i).x ≤ W ∧ 0 < (f i).z)
    (hi : ∀ i, P i → ∀ j, P j → (f i).y*(f j).z = (f j).y*(f i).z → i = j) :
    Count P (T*(U*(V*R))) := by
  have hd : (p : Int)^3 = (q : Int)^3 + C := by exact_mod_cast hC
  have diag (i : α) (h : P i) :
      (q : Int)*(3*((f i).x : Int)^2+(↑(q*(f i).z) : Int)^2) =
      (p : Int)*(3*((f i).y : Int)^2+(↑(p*(f i).z) : Int)^2) := by
    have hu := congrArg (fun x : Nat => (x : Int)) (show _ = _ from (he i h).1)
    push_cast at hu ⊢
    grind
  apply tp (fun i => (f i).x) (fun i => q*(f i).z)
  · intro i hi
    have h := diag i hi
    have hv : (p : Int) ∣ (q : Int)*(3*((f i).x : Int)^2+(↑(q*(f i).z) : Int)^2) := ⟨_,h⟩
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at hv
    exact Int.ofNat_dvd_left.mpr (cop.dvd_of_dvd_mul_left hv)
  intro Q s h1
  apply tq (fun i => (f i).y) (fun i => p*(f i).z)
  · intro i hi
    have h := diag i (s i hi)
    have hv : (q : Int) ∣ (p : Int)*(3*((f i).y : Int)^2+(↑(p*(f i).z) : Int)^2) := ⟨_,h.symm⟩
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at hv
    exact Int.ofNat_dvd_left.mpr (cop.symm.dvd_of_dvd_mul_left hv)
  intro S t h2
  apply delta_cover tc hc hC cq.symm f (fun i h => (he i (s i (t i h))).1)
  intro A a h3
  have sub (i : α) (h : A i) := s i (t i (a i h))
  apply rays hp hl hL hr hR f (fun i h => he i (sub i h)) _
    (fun i h j k => hi i (sub i h) j (sub j k))
  intro i h j k
  obtain ⟨b,hb⟩ := h1 i (t i (a i h)) j (t j (a j k))
  obtain ⟨d,hdec⟩ := h2 i (a i h) j (a j k)
  push_cast at hb hdec
  have d1 : (p : Int) ∣ 6*E p q C (f i) (f j) := by
    refine ⟨3*q*b-6*(3*((f i).y : Int)*(f j).y+(p : Int)^2*(f i).z*(f j).z),?_⟩
    unfold E
    grind
  have d2 : (q : Int) ∣ 6*E p q C (f i) (f j) := by
    refine ⟨6*(3*((f i).x : Int)*(f j).x+(q : Int)^2*(f i).z*(f j).z)-3*p*d,?_⟩
    unfold E
    grind
  exact Int.ofNat_dvd_left.mpr ((cp.mul_left cq).mul_dvd_of_dvd_of_dvd
    (cop.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp d1) (Int.ofNat_dvd_left.mp d2))
    (Int.ofNat_dvd_left.mp (h3 i h j k)))

end

end Erdos1206.Labels
