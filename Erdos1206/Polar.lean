import Erdos1206.Slopes

/-!
For a fixed reduced slope p/q use parts of all three pairwise coprime
integers p, q and C = p³-q³. Binary congruence labels force their product
to divide six times the polar form between any two points in one class.
If this product is large, each class has just one normalized point.
-/
namespace Erdos1206.Polar
open Spacing Slopes Collisions

variable {α : Type} {P : α → Prop} {m T D b L : Nat}

/-- A binary congruence whose polarization gives L times the desired
form modulo m. The diagonal premise for the form is exact. -/
theorem group (ht : Count (fun i => i ∣ m^3) T) (hm : 0 < m)
    (x s : α → Nat) (E : α → α → Int) (he : ∀ i, P i → E i i = 0)
    (rel : ∀ i j, (m : Int) ∣ D*(x i : Int)*x j-(s i : Int)*s j-L*E i j)
    (hc : ∀ Q : α → Prop, (∀ i, Q i → P i) →
      (∀ i, Q i → ∀ j, Q j → (m : Int) ∣ 2*L*E i j) → Count Q b) :
    Count P (T*(T*b)) := by
  apply Binary.cover_local (D := D) ht hm x s
  · intro i hi
    have := rel i i
    rw [he i hi,Int.mul_zero,Int.sub_zero] at this
    rwa [show (x i : Int)^2 = x i*(x i : Int) by grind,
      show (s i : Int)^2 = s i*(s i : Int) by grind,← Int.mul_assoc]
  intro Q hQ same
  apply hc Q hQ
  intro i hi j hj
  have g := Int.dvd_sub (same i hi j hj) (Int.dvd_mul_of_dvd_right (b := 2) (rel i j))
  obtain ⟨k,hk⟩ := g
  refine ⟨k,?_⟩
  grind

def E (p q C : Nat) (u v : Point) : Int :=
  3*(q : Int)*u.x*v.x-3*(p : Int)*u.y*v.y-(C : Int)*u.z*v.z

variable {p q C a c U V : Nat}

private theorem first (ha : a ∣ p) (u v : Point) :
    (a : Int) ∣ (↑(3*q*C) : Int)*u.x*v.x-(↑(C*u.z) : Int)*(C*v.z : Nat)-C*E p q C u v := by
  obtain ⟨k,rfl⟩ := ha
  refine ⟨3*(k : Int)*C*u.y*v.y,?_⟩
  unfold E
  push_cast
  grind

private theorem second (hb : b ∣ q) (hq : 0 < q) (u v : Point) :
    (b : Int) ∣ (↑((q-1)*3*p*C) : Int)*u.y*v.y-(↑(C*u.z) : Int)*(C*v.z : Nat)-C*E p q C u v := by
  obtain ⟨k,hk⟩ := hb
  refine ⟨3*(k : Int)*C*(p*(u.y : Int)*v.y-(u.x : Int)*v.x),?_⟩
  unfold E
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.natCast_sub hq]
  push_cast
  rw [hk]
  push_cast
  grind

private theorem third (hc : c ∣ C) (u v : Point) :
    (c : Int) ∣ (↑(3*q*(3*p)) : Int)*u.x*v.x-(↑(3*p*u.y) : Int)*(3*p*v.y : Nat)-
      (↑(3*p) : Int)*E p q C u v := by
  obtain ⟨k,rfl⟩ := hc
  refine ⟨3*(p : Int)*k*u.z*v.z,?_⟩
  unfold E
  push_cast
  grind

private theorem positive {u v : Point} (hp : 0 < p) (hC : 0 < C)
    (hu : Eqn (3*q) p C u) (hv : Eqn (3*q) p C v)
    {d : Nat} (hd : u.y*v.z = v.y*u.z+d) (hpos : 0 < d) :
    ∃ e : Nat, 0 < e ∧ E p q C u v = e ∧ e ≤ 3*q*u.x*v.x := by
  let i := 3*q*u.x*v.x
  let j := 3*p*u.y*v.y+C*u.z*v.z
  have he : i^2 = j^2 + 3*(p*C)*d^2 := by
    have h1 : i^2 = (3*p*u.y^2+C*u.z^2)*(3*p*v.y^2+C*v.z^2) := by
      unfold i
      rw [show (3*q*u.x*v.x)^2 = 3*q*u.x^2*(3*q*v.x^2) by grind,hu,hv]
    have h2 := congrArg (· ^ 2) hd
    rw [h1]
    unfold j
    grind
  have := Nat.mul_pos (Nat.mul_pos (show 0 < 3 by decide) (Nat.mul_pos hp hC))
    (Nat.pow_pos (n := 2) hpos)
  have hj : j < i := Nat.lt_of_not_ge fun h => by have := Nat.pow_le_pow_left h 2; omega
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
  refine ⟨e,by omega,?_,show e ≤ i by omega⟩
  have eq := congrArg (fun x : Nat => (x : Int)) he'
  unfold i j at eq
  unfold E
  push_cast at eq
  grind

private theorem combine {e : Nat} (hab : a.Coprime b) (hac : a.Coprime C) (hbc : b.Coprime C)
    (hcp : c.Coprime p) (hc : c ∣ C)
    (ha : (a : Int) ∣ 2*C*(e : Int)) (hb : (b : Int) ∣ 2*C*(e : Int))
    (hd : (c : Int) ∣ 2*(↑(3*p) : Int)*(e : Int)) :
    a*b*c ∣ 6*e := by
  have ab := hac.mul_left hbc
  apply (ab.coprime_dvd_right hc).mul_dvd_of_dvd_of_dvd
  · have hh : a*b ∣ 2*C*e := hab.mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd_natCast.mp (by push_cast; exact ha))
      (Int.natCast_dvd_natCast.mp (by push_cast; exact hb))
    rw [show 2*C*e = C*(2*e) by grind] at hh
    exact Nat.dvd_trans (ab.dvd_of_dvd_mul_left hh) ⟨3,by grind⟩
  · apply hcp.dvd_of_dvd_mul_left
    rw [show p*(6*e) = 2*(3*p)*e by grind,← Int.natCast_dvd_natCast]
    push_cast at hd ⊢
    exact hd

/-- Fixed-conic count with arbitrary submoduli, using all three
coefficients. The parametrization need only separate projective rays. -/
theorem count {W : Nat}
    (hp : 0 < p) (hq : 0 < q) (hC : 0 < C)
    (hpq : p.Coprime q) (hpC : p.Coprime C) (hqC : q.Coprime C)
    (ha : a ∣ p) (hb : b ∣ q) (hc : c ∣ C)
    (ta : Count (fun i => i ∣ a^3) T) (tb : Count (fun i => i ∣ b^3) U)
    (tc : Count (fun i => i ∣ c^3) V) (big : 18*q*W^2 < a*b*c)
    (f : α → Point)
    (he : ∀ i, P i → Eqn (3*q) p C (f i) ∧ (f i).x ≤ W)
    (hi : ∀ i, P i → ∀ j, P j → (f i).y*(f j).z = (f j).y*(f i).z → i = j) :
    Count P (T^2*U^2*V^2) := by
  let e (i j : α) := E p q C (f i) (f j)
  have diag (i : α) (h : P i) : e i i = 0 := by
    have h1 := congrArg (fun x : Nat => (x : Int)) (show _ = _ from (he i h).1)
    push_cast at h1
    unfold e E
    grind
  rw [show T^2*U^2*V^2 = T*(T*(U*(U*(V*(V*1))))) by grind]
  apply group ta (Nat.pos_of_dvd_of_pos ha hp) (fun i => (f i).x) (fun i => C*(f i).z)
    e diag (fun i j => first ha (f i) (f j))
  intro Q hQ s
  apply group tb (Nat.pos_of_dvd_of_pos hb hq) (fun i => (f i).y) (fun i => C*(f i).z)
    e (fun i h => diag i (hQ i h)) (fun i j => second hb hq (f i) (f j))
  intro R hR t
  apply group tc (Nat.pos_of_dvd_of_pos hc hC) (fun i => (f i).x) (fun i => 3*p*(f i).y)
    e (fun i h => diag i (hQ i (hR i h))) (fun i j => third hc (f i) (f j))
  intro S hS u
  have sub (i : α) (h : S i) := hQ i (hR i (hS i h))
  have le (i : α) (h : S i) (j : α) (k : S j) : (f i).y*(f j).z ≤ (f j).y*(f i).z := by
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    obtain ⟨hi',wi⟩ := he i (sub i h)
    obtain ⟨hj',wj⟩ := he j (sub j k)
    obtain ⟨n,hn,hn',bound⟩ := positive hp hC hi' hj' hd (by omega)
    have a1 := s i (hR i (hS i h)) j (hR j (hS j k))
    have b1 := t i (hS i h) j (hS j k)
    have c1 := u i h j k
    unfold e at a1 b1 c1
    rw [hn'] at a1 b1 c1
    have dv := combine ((hpq.coprime_dvd_left ha).coprime_dvd_right hb)
      (hpC.coprime_dvd_left ha) (hqC.coprime_dvd_left hb) (hpC.symm.coprime_dvd_left hc)
      hc a1 b1 c1
    have hl := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 6) hn) dv
    have hu := Nat.mul_le_mul (Nat.mul_le_mul_left (3*q) wi) wj
    rw [show 18*q*W^2 = 6*(3*q*W*W) by grind] at big
    omega
  exact Count.single fun i h j k => hi i (sub i h) j (sub j k)
    (Nat.le_antisymm (le i h j k) (le j k i h))

theorem coprime_delta {h : Nat} (cop : p.Coprime (p-h)) :
    (p-h).Coprime (delta p h) := by
  apply Nat.gcd_eq_one_iff.mpr
  intro t ht hd
  have dv : t ∣ p^3 := by
    have h3 := Nat.dvd_trans ht (show p-h ∣ (p-h)^3 by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _)
    have h4 := Nat.dvd_add hd h3
    unfold delta at h4
    rwa [Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)] at h4
  exact Nat.gcd_eq_one_iff.mp (cop.pow_left 3) t dv ht

/-- No dyadic loss from grouping z in this regime. W is the height
parameter of Normalized. The three divisor counts are completely local. -/
theorem slope_count {W h : Nat}
    (ha : a ∣ p) (hb : b ∣ p-h) (hc : c ∣ delta p h)
    (ta : Count (fun i => i ∣ a^3) T) (tb : Count (fun i => i ∣ b^3) U)
    (tc : Count (fun i => i ∣ c^3) V) (big : 18*(p-h)*(4*W)^2 < a*b*c) :
    Count (Slope W p h) (T^2*U^2*V^2) := by
  by_cases hs : ∃ r, Slope W p h r
  case neg => exact Count.empty fun t h => hs ⟨t,h⟩
  obtain ⟨r,hr⟩ := hs
  have hp := Nat.lt_trans hr.hp hr.lt
  have hC := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hp) hr.hp) hr.bounds.2.2.2
  apply count hp (Nat.sub_pos_of_lt hr.lt) hC hr.cop hr.bounds.2.2.1
    (coprime_delta hr.cop) ha hb hc ta tb tc big pt
  · intro t h
    obtain ⟨_,_,_,_,hv,hw,_⟩ := h.clean.1.1
    exact ⟨h.eqn,by simp only [pt]; omega⟩
  exact fun _ h _ h' => Slopes.inj h h'

end Erdos1206.Polar
