import Erdos1206.Finite

/-!
Grouping solutions of S² ≡ D X² (mod M). Two divisor choices suffice
to force M to divide 2(D X X' - S S') within each group. Neither D nor
X needs to be a unit. The reference point need not be primitive.
-/
namespace Erdos1206.Binary

theorem cancel {m x y : Nat} (h : Nat.gcd m x = 1) (hd : m ∣ x*y) : m ∣ y := by
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
  have := Nat.gcd_eq_one_iff.mp h a (he ▸ Nat.dvd_mul_right a b) ha
  rw [this,Nat.one_mul] at he
  rwa [← he]

private theorem mixed {M h x : Nat} {b : Int} (hm : 0 < M) (he : Nat.gcd M x = h)
    (hb : (h : Int) ∣ b) (hd : ((M*h^2 : Nat) : Int) ∣ (x : Int)^2*b) : (M : Int) ∣ b := by
  have hx : h ∣ x := he ▸ Nat.gcd_dvd_right _ _
  have hv : h ∣ M := he ▸ Nat.gcd_dvd_left _ _
  have hp := Nat.pos_of_dvd_of_pos hv hm
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hb ⊢
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,← Int.natCast_pow,Int.natAbs_mul,
    Int.natAbs_natCast] at hd
  have hc : Nat.gcd (M/h) (x/h) = 1 := by rw [Nat.gcd_div hv hx,he,Nat.div_self hp]
  obtain ⟨t,ht⟩ := hb
  have h1 : M/h ∣ t := by
    apply cancel hc
    apply cancel hc
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n := 2) hp)
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [← Nat.mul_assoc h (h^2),Nat.mul_right_comm h, Nat.mul_div_cancel' hv,
      show h*(h^2*(x/h*(x/h*t))) = (h*(x/h))^2*(h*t) by grind,
      Nat.mul_div_cancel' hx,← ht]
    exact hd
  rw [ht]
  have := Nat.mul_dvd_mul (Nat.dvd_refl h) h1
  rwa [Nat.mul_div_cancel' hv] at this

private theorem square_product {h a b : Nat} (ha : h ∣ a^2) (hb : h ∣ b^2) : h ∣ a*b := by
  apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow,Nat.pow_two h]
  exact Nat.mul_dvd_mul ha hb

private theorem transfer {a x y : Int} (h : a ∣ x) (e : x = y) : a ∣ y := e ▸ h

def Tag (M h X S d x s : Nat) :=
  (d : Int) ∣ (X : Int)*s-S*x ∧ ((M*h^2/d : Nat) : Int) ∣ (X : Int)*s+S*x

private theorem tag {M h D X S x s : Nat} (hM : 0 < M) (h0 : 0 < h)
    (hX : h ∣ X) (hx : h ∣ x)
    (ho : (M : Int) ∣ D*(X : Int)^2-(S : Int)^2)
    (hu : (M : Int) ∣ D*(x : Int)^2-(s : Int)^2) :
    ∃ d, d ∣ M*h^2 ∧ Tag M h X S d x s := by
  have dv {y : Nat} (hy : h ∣ y) : (h : Int)^2 ∣ (y : Int)^2 := by
    rw [← Int.natCast_pow,← Int.natCast_pow,Int.natCast_dvd_natCast]
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hy
  have he : ((M*h^2 : Nat) : Int) ∣ ((X : Int)*s-S*x)*((X : Int)*s+S*x) := by
    rw [Int.natCast_mul,Int.natCast_pow]
    apply transfer (Int.dvd_sub (Int.mul_dvd_mul ho (dv hx)) (Int.mul_dvd_mul hu (dv hX)))
    grind
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul] at he
  obtain ⟨d,e,hd,he,hde⟩ := Nat.dvd_mul.mp he
  have hdm : d ∣ M*h^2 := ⟨e,hde.symm⟩
  have hp := Nat.pos_of_dvd_of_pos hdm (Nat.mul_pos hM (Nat.pow_pos h0))
  refine ⟨d,hdm,?_,?_⟩
  · rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]; exact hd
  · rw [← hde,Nat.mul_div_cancel_left _ hp,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact he

private theorem same {M h d D X S x s y t : Nat} (hm : 0 < M)
    (hX : Nat.gcd M X = h) (hd : d ∣ M*h^2) (hx : h ∣ x) (hy : h ∣ y)
    (ho : (M : Int) ∣ D*(X : Int)^2-(S : Int)^2)
    (hu : (M : Int) ∣ D*(x : Int)^2-(s : Int)^2)
    (hv : (M : Int) ∣ D*(y : Int)^2-(t : Int)^2)
    (hs : Tag M h X S d x s) (ht : Tag M h X S d y t) :
    (M : Int) ∣ 2*(D*(x : Int)*y-(s : Int)*t) := by
  have hM : h ∣ M := hX ▸ Nat.gcd_dvd_left _ _
  have sq {a b : Nat} (ha : h ∣ a) (hb : (M : Int) ∣ D*(a : Int)^2-(b : Int)^2) :
      h ∣ b^2 := by
    have hh := Int.dvd_trans (Int.natCast_dvd_natCast.mpr hM) hb
    have ha' := Int.dvd_mul_of_dvd_right (b := (D : Int))
      (Int.dvd_mul_of_dvd_right (b := (a : Int)) (Int.natCast_dvd_natCast.mpr ha))
    rw [show (a : Int)*a = (a : Int)^2 by grind] at ha'
    have hh' := Int.dvd_sub ha' hh
    rw [Int.sub_sub_self,← Int.natCast_pow,Int.natCast_dvd_natCast] at hh'
    exact hh'
  apply mixed hm hX
  · apply Int.dvd_mul_of_dvd_right
    apply Int.dvd_sub
    · exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx))
    · rw [← Int.natCast_mul,Int.natCast_dvd_natCast]
      exact square_product (sq hx hu) (sq hy hv)
  · have h1 := Int.mul_dvd_mul hs.1 ht.2
    have h2 := Int.mul_dvd_mul ht.1 hs.2
    rw [← Int.natCast_mul,Nat.mul_div_cancel' hd] at h1 h2
    have h3 := Int.mul_dvd_mul ho (Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul hx hy))
    rw [← Int.natCast_mul,← Nat.pow_two,Int.natCast_mul] at h3
    have h4 := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := 2) h3) (Int.dvd_add h1 h2)
    rw [← Int.natCast_mul,Int.natCast_mul x y] at h4
    apply transfer h4
    grind

/-- Only divisors of M³ are used. M can be a selected part of the
modulus, with few prime factors even when M is large. -/
theorem cover_local {α : Type} {P : α → Prop} {T M D b : Nat}
    (ht : Count (fun i => i ∣ M^3) T) (hm : 0 < M)
    (x s : α → Nat) (he : ∀ i, P i → (M : Int) ∣ D*(x i : Int)^2-(s i : Int)^2)
    (hc : ∀ Q : α → Prop, (∀ i, Q i → P i) →
      (∀ i, Q i → ∀ j, Q j → (M : Int) ∣ 2*(D*(x i : Int)*x j-(s i : Int)*s j)) →
      Count Q b) : Count P (T*(T*b)) := by
  have sub (n : Nat) (hn : n ∣ M^3) : Count (fun i => i ∣ n) T :=
    ht.mono fun _ h => Nat.dvd_trans h hn
  have hm3 : M ∣ M^3 := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _
  apply (sub M hm3).index (fun h i => Nat.gcd M (x i) = h)
  · exact fun i _ => ⟨_,Nat.gcd_dvd_left _ _,rfl⟩
  intro h hh
  have hp := Nat.pos_of_dvd_of_pos hh hm
  have hh3 : M*h^2 ∣ M^3 := by
    rw [show M^3 = M*M^2 by grind]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hh)
  by_cases ho : ∃ o, P o ∧ Nat.gcd M (x o) = h
  case neg => exact Count.empty fun i hi => ho ⟨i,hi⟩
  obtain ⟨o,ho,hg⟩ := ho
  have dv {i : α} (hi : Nat.gcd M (x i) = h) : h ∣ x i := hi ▸ Nat.gcd_dvd_right _ _
  apply (sub _ hh3).index
    (fun d i => Tag M h (x o) (s o) d (x i) (s i))
  · exact fun i hi => tag hm hp (dv hg) (dv hi.2) (he o ho) (he i hi.1)
  intro d hd
  apply hc _ (fun _ hi => hi.1.1)
  exact fun i hi j hj => same hm hg hd (dv hi.1.2) (dv hj.1.2)
    (he o ho) (he i hi.1.1) (he j hj.1.1) hi.2 hj.2

theorem cover {α : Type} {P : α → Prop} {B T M D b : Nat}
    (ht : FewDivisors B T) (hm : 0 < M) (hb : M^3 ≤ B)
    (x s : α → Nat) (he : ∀ i, P i → (M : Int) ∣ D*(x i : Int)^2-(s i : Int)^2)
    (hc : ∀ Q : α → Prop, (∀ i, Q i → P i) →
      (∀ i, Q i → ∀ j, Q j → (M : Int) ∣ 2*(D*(x i : Int)*x j-(s i : Int)*s j)) →
      Count Q b) : Count P (T*(T*b)) := by
  exact cover_local (ht _ (Nat.pow_pos hm) hb) hm x s he hc

end Erdos1206.Binary
