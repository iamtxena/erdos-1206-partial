import Erdos1206.Polar

/-!
Count rays on 3q x² = 3p y² + C z² with x ≤ W. Within a label
pqC divides six times the polar form. Using y/(y+Lz) instead of y/z
avoids a sum over z scales. Take L of order √(C/(3p)).
-/
namespace Erdos1206.Angular
open Spacing Polar
variable {p q C L R W : Nat} {u v : Point}

/-- With labels from all three coefficients, a homogeneous determinant bound. -/
theorem apart_scaled {K : Nat} (hK : 0 < K) (hp : 0 < p) (hC : 0 < C)
    (hu : Eqn (3*q) p C u) (hv : Eqn (3*q) p C v)
    (hs : (↑(p*q*C) : Int) ∣ (K : Int)*E p q C u v)
    {d : Nat} (hd : u.y*v.z = v.y*u.z+d) (hpos : 0 < d) :
    q^2*(u.x*v.x) ≤ K*d^2 := by
  let a := 3*q*u.x*v.x
  let b := 3*p*u.y*v.y+C*u.z*v.z
  have he : a^2 = b^2 + 3*(p*C)*d^2 := by
    have h1 : a^2 = (3*p*u.y^2+C*u.z^2)*(3*p*v.y^2+C*v.z^2) := by
      unfold a
      rw [show (3*q*u.x*v.x)^2 = 3*q*u.x^2*(3*q*v.x^2) by grind,hu,hv]
    have h2 := congrArg (· ^ 2) hd
    rw [h1]
    unfold b
    grind
  have ht := Nat.mul_pos (Nat.mul_pos (show 0 < 3 by decide) (Nat.mul_pos hp hC))
    (Nat.pow_pos (n := 2) hpos)
  have hj : b < a := Nat.lt_of_not_ge fun h => by have := Nat.pow_le_pow_left h 2; omega
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
  have heq : E p q C u v = e := by
    have eq := congrArg (fun x : Nat => (x : Int)) he'
    unfold a b at eq
    unfold E
    push_cast at eq
    grind
  rw [heq] at hs
  have hs : p*q*C ∣ K*e := Int.natCast_dvd_natCast.mp (by push_cast at hs ⊢; exact hs)
  have hm := Nat.le_of_dvd (Nat.mul_pos hK (show 0 < e by omega)) hs
  have h1 := Nat.mul_le_mul hm (Nat.le_add_right a b)
  have h2 : e*(a+b) = 3*(p*C)*d^2 := by rw [he'] at he ⊢; grind
  rw [Nat.mul_assoc K,h2] at h1
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3) (Nat.mul_pos hp hC))
  unfold a at h1
  grind

theorem apart (hp : 0 < p) (hC : 0 < C)
    (hu : Eqn (3*q) p C u) (hv : Eqn (3*q) p C v)
    (hs : (↑(p*q*C) : Int) ∣ 6*E p q C u v)
    {d : Nat} (hd : u.y*v.z = v.y*u.z+d) (hpos : 0 < d) :
    q^2*(u.x*v.x) ≤ 6*d^2 :=
  apart_scaled (K := 6) (by decide) hp hC hu hv hs hd hpos

def den (L : Nat) (u : Point) := u.y+L*u.z
def bin (R L : Nat) (u : Point) := R*u.y / den L u

theorem norm (hL : 3*p*L^2 ≤ C) (h : Eqn (3*q) p C u) :
    p*(den L u)^2 ≤ 2*q*u.x^2 := by
  have aux (a b : Nat) : (a+b)^2 ≤ 2*(a^2+b^2) := by
    rcases Nat.le_total a b with h | h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      grind
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      grind
  have h1 := Nat.mul_le_mul_left (3*p) (aux u.y (L*u.z))
  have h2 := Nat.mul_le_mul_right (u.z^2) hL
  unfold den
  unfold Eqn at h
  grind

private theorem close {d : Nat} (hu : 0 < den L u) (hv : 0 < den L v)
    (hd : u.y*v.z = v.y*u.z+d) (he : bin R L u = bin R L v) :
    R*L*d < den L u * den L v := by
  have ht := Nat.lt_mul_div_succ (R*u.y) hu
  unfold bin at he
  rw [he] at ht
  have h1 := Nat.mul_lt_mul_of_pos_right ht hv
  have h2 := Nat.mul_le_mul_left (den L u) (Nat.mul_div_le (R*v.y) (den L v))
  have h3 : u.y * den L v = v.y * den L u + L*d := by
    unfold den
    grind
  have := congrArg (R * ·) h3
  grind

private theorem ordered {K : Nat} (hK : 0 < K) (hp : 0 < p) (hl : 0 < L)
    (hL : 3*p*L^2 ≤ C) (hR : 4*K*W^2 ≤ (R*L*p)^2)
    (hu : Eqn (3*q) p C u) (hv : Eqn (3*q) p C v)
    (xu : u.x ≤ W) (xv : v.x ≤ W) (zu : 0 < u.z) (zv : 0 < v.z)
    (hs : (↑(p*q*C) : Int) ∣ (K : Int)*E p q C u v) (he : bin R L u = bin R L v) :
    u.y*v.z ≤ v.y*u.z := by
  apply Nat.le_of_not_gt
  intro ht
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ht)
  have hc := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) hp) (Nat.pow_pos hl)) hL
  have gap := apart_scaled hK hp hc hu hv hs hd (by omega)
  have du : 0 < den L u := Nat.add_pos_right _ (Nat.mul_pos hl zu)
  have dv : 0 < den L v := Nat.add_pos_right _ (Nat.mul_pos hl zv)
  have near := Nat.pow_lt_pow_left (n := 2) (close du dv hd he) (by decide)
  have nrm := Nat.mul_le_mul (norm hL hu) (norm hL hv)
  have high : (R*L*p)^2*d^2 < 4*q^2*(u.x*v.x)^2 := by
    have := Nat.mul_lt_mul_of_pos_left near (Nat.pow_pos (n := 2) hp)
    grind
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul xu xv)) gap
  have bound' := Nat.mul_le_mul_right (d^2) hR
  grind

theorem rays_scaled {K : Nat} (hK : 0 < K) {α : Type} {P : α → Prop} (hp : 0 < p) (hl : 0 < L)
    (hL : 3*p*L^2 ≤ C) (hr : 0 < R) (hR : 4*K*W^2 ≤ (R*L*p)^2)
    (f : α → Point)
    (he : ∀ i, P i → Eqn (3*q) p C (f i) ∧ (f i).x ≤ W ∧ 0 < (f i).z)
    (hs : ∀ i, P i → ∀ j, P j → (↑(p*q*C) : Int) ∣ (K : Int)*E p q C (f i) (f j))
    (hi : ∀ i, P i → ∀ j, P j → (f i).y*(f j).z = (f j).y*(f i).z → i = j) :
    Count P R := by
  apply (Count.interval R).pull (fun i => bin R L (f i)+1)
  · intro i h
    have hd := Nat.mul_pos hl (he i h).2.2
    have hd' : 0 < den L (f i) := Nat.add_pos_right _ hd
    have hb : (f i).y < den L (f i) := by unfold den; omega
    have ht : R*(f i).y / den L (f i) < R := by
      apply (Nat.div_lt_iff_lt_mul hd').mpr
      exact Nat.mul_lt_mul_of_pos_left hb hr
    exact ⟨Nat.succ_pos _,ht⟩
  · intro i h j k eq
    obtain ⟨hu,xu,zu⟩ := he i h
    obtain ⟨hv,xv,zv⟩ := he j k
    exact hi i h j k (Nat.le_antisymm
      (ordered hK hp hl hL hR hu hv xu xv zu zv (hs i h j k) (Nat.succ.inj eq))
      (ordered hK hp hl hL hR hv hu xv xu zv zu (hs j k i h) (Nat.succ.inj eq.symm)))

theorem rays {α : Type} {P : α → Prop} (hp : 0 < p) (hl : 0 < L)
    (hL : 3*p*L^2 ≤ C) (hr : 0 < R) (hR : 24*W^2 ≤ (R*L*p)^2)
    (f : α → Point)
    (he : ∀ i, P i → Eqn (3*q) p C (f i) ∧ (f i).x ≤ W ∧ 0 < (f i).z)
    (hs : ∀ i, P i → ∀ j, P j → (↑(p*q*C) : Int) ∣ 6*E p q C (f i) (f j))
    (hi : ∀ i, P i → ∀ j, P j → (f i).y*(f j).z = (f j).y*(f i).z → i = j) :
    Count P R :=
  rays_scaled (K := 6) (by decide) hp hl hL hr hR f he hs hi

/-- If the diagonal form splits, one divisor label suffices to control
the mixed polar form, including at nonunit vectors. -/
theorem split_cover {α : Type} {P : α → Prop} {m T B : Nat}
    (ht : Count (fun i => i ∣ m) T) (hm : 0 < m)
    (l r : α → Int) (e : α → α → Int)
    (hz : ∀ i, P i → (m : Int) ∣ l i * r i)
    (mix : ∀ i j, P i → P j → (m : Int) ∣ l i * r j + r i * l j - e i j)
    (hc : ∀ Q : α → Prop, (∀ i, Q i → P i) →
      (∀ i, Q i → ∀ j, Q j → (m : Int) ∣ e i j) → Count Q B) :
    Count P (T*B) := by
  apply ht.index (fun d i => (d : Int) ∣ l i ∧ (↑(m/d) : Int) ∣ r i)
  · intro i hi
    have h := hz i hi
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul] at h
    obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp h
    have hd : a ∣ m := ⟨b,hab.symm⟩
    have hp := Nat.pos_of_dvd_of_pos hd hm
    refine ⟨a,hd,Int.ofNat_dvd_left.mpr ha,?_⟩
    rw [← hab,Nat.mul_div_cancel_left _ hp]
    exact Int.ofNat_dvd_left.mpr hb
  intro d hd
  apply hc _ (fun _ h => h.1)
  intro i hi j hj
  have h1 := Int.mul_dvd_mul hi.2.1 hj.2.2
  have h2 := Int.mul_dvd_mul hj.2.1 hi.2.2
  rw [← Int.natCast_mul,Nat.mul_div_cancel' hd] at h1 h2
  rw [Int.mul_comm] at h2
  have h3 := Int.dvd_sub (Int.dvd_add h1 h2) (mix i j hi.1 hj.1)
  rwa [Int.sub_sub_self] at h3

def minus (p q : Nat) (u : Point) : Int := 3*((q : Int)^2*u.x - (p : Int)^2*u.y)
def plus (p q : Nat) (u : Point) : Int := 3*((q : Int)^2*u.x + (p : Int)^2*u.y)

/-- A single label over the *whole* coefficient C, including 2 and 3.
The root here comes from (p/q)^3 = 1 mod C. -/
theorem delta_cover {α : Type} {P : α → Prop} {T B : Nat}
    (ht : Count (fun i => i ∣ C) T) (hc : 0 < C) (hC : p^3 = q^3+C)
    (cop : C.Coprime q) (f : α → Point)
    (he : ∀ i, P i → Eqn (3*q) p C (f i))
    (sub : ∀ Q : α → Prop, (∀ i, Q i → P i) →
      (∀ i, Q i → ∀ j, Q j → (C : Int) ∣ 6*E p q C (f i) (f j)) → Count Q B) :
    Count P (T*B) := by
  have hd : (p : Int)^3 = (q : Int)^3 + C := by exact_mod_cast hC
  apply split_cover ht hc (fun i => minus p q (f i)) (fun i => plus p q (f i))
    (fun i j => (q : Int)^3 * (6*E p q C (f i) (f j)))
  · intro i hi
    have hu := congrArg (fun x : Nat => (x : Int)) (show _ = _ from he i hi)
    push_cast at hu
    refine ⟨3*(q : Int)^3*(f i).z^2-9*p*(f i).y^2,?_⟩
    unfold minus plus
    grind
  · intro i j _ _
    refine ⟨6*(q : Int)^3*(f i).z*(f j).z-18*p*(f i).y*(f j).y,?_⟩
    unfold minus plus E
    grind
  · intro Q hQ same
    apply sub Q hQ
    intro i hi j hj
    have d := same i hi j hj
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at d
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact (cop.pow_right 3).dvd_of_dvd_mul_left d

/-- For either of the first two coefficients we can use a root of
−3 if available, or the general binary congruence labels. -/
def Cost (m T : Nat) : Prop :=
  ((∃ r : Int, (m : Int) ∣ r^2+3) ∧ Count (fun i => i ∣ m) T) ∨
  (∃ t, Count (fun i => i ∣ m^3) t ∧ t*t ≤ T)

theorem norm_cover {α : Type} {P : α → Prop} {m T B : Nat}
    (ht : Cost m T) (hm : 0 < m) (x z : α → Nat)
    (hz : ∀ i, P i → (m : Int) ∣ 3*(x i : Int)^2+(z i : Int)^2)
    (hc : ∀ Q : α → Prop, (∀ i, Q i → P i) →
      (∀ i, Q i → ∀ j, Q j → (m : Int) ∣ 2*(3*(x i : Int)*x j+(z i : Int)*z j)) →
      Count Q B) : Count P (T*B) := by
  rcases ht with ⟨⟨r,dr⟩,ht⟩|⟨t,ht,hle⟩
  · apply split_cover ht hm (fun i => (z i : Int)-r*x i) (fun i => (z i : Int)+r*x i)
      (fun i j => 2*(3*(x i : Int)*x j+(z i : Int)*z j)) _ _ hc
    · intro i hi
      obtain ⟨a,ha⟩ := dr
      obtain ⟨b,hb⟩ := hz i hi
      refine ⟨b-a*(x i : Int)^2,?_⟩
      grind
    · intro i j _ _
      obtain ⟨a,ha⟩ := dr
      refine ⟨-2*a*x i*x j,?_⟩
      grind
  · apply Count.le (a := t*(t*B)) _ (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hle)
    apply Binary.cover_local (D := 3*(m-1)) ht hm x z
    · intro i hi
      obtain ⟨a,ha⟩ := hz i hi
      refine ⟨3*(x i : Int)^2-a,?_⟩
      rw [Int.natCast_mul,Int.natCast_sub hm]
      push_cast
      grind
    intro Q sub same
    apply hc Q sub
    intro i hi j hj
    obtain ⟨a,ha⟩ := same i hi j hj
    refine ⟨6*(x i : Int)*x j-a,?_⟩
    rw [Int.natCast_mul,Int.natCast_sub hm] at ha
    push_cast at ha
    grind

/-- Fixed chart estimate, with no restriction on the size of z.
When −3 splits modulo p and q, the three label costs can be τ(p),
τ(q), τ(C). No squarefreeness of the coefficients is required. -/
theorem count {α : Type} {P : α → Prop} {T U V : Nat}
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < C) (hC : p^3 = q^3+C)
    (cop : p.Coprime q) (cp : p.Coprime C) (cq : q.Coprime C)
    (tp : Cost p T) (tq : Cost q U) (tc : Count (fun i => i ∣ C) V)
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
  apply norm_cover tp hp (fun i => (f i).x) (fun i => q*(f i).z)
  · intro i hi
    have h := diag i hi
    have hv : (p : Int) ∣ (q : Int)*(3*((f i).x : Int)^2+(↑(q*(f i).z) : Int)^2) := ⟨_,h⟩
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at hv
    exact Int.ofNat_dvd_left.mpr (cop.dvd_of_dvd_mul_left hv)
  intro Q s h1
  apply norm_cover tq hq (fun i => (f i).y) (fun i => p*(f i).z)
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

open Slopes

theorem slope_count {h T U V : Nat}
    (tp : Cost p T) (tq : Cost (p-h) U)
    (tc : Count (fun i => i ∣ delta p h) V)
    (hl : 0 < L) (hL : 3*p*L^2 ≤ delta p h) (hr : 0 < R)
    (hR : 24*(4*W)^2 ≤ (R*L*p)^2) :
    Count (Slope W p h) (T*(U*(V*R))) := by
  by_cases hs : ∃ r, Slope W p h r
  case neg => exact Count.empty fun t h => hs ⟨t,h⟩
  obtain ⟨r,hp⟩ := hs
  have pos := Nat.lt_trans hp.hp hp.lt
  have hc := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos pos) hp.hp) hp.bounds.2.2.2
  have hh : p^3 = (p-h)^3+delta p h :=
    (Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)).symm
  apply count pos (Nat.sub_pos_of_lt hp.lt) hc hh hp.cop hp.bounds.2.2.1
    (coprime_delta hp.cop) tp tq tc hl hL hr hR pt
  · intro t h
    obtain ⟨_,_,_,_,hv,hw,_⟩ := h.clean.1.1
    exact ⟨h.eqn,by simp only [pt]; omega,h.bounds.1⟩
  exact fun _ h _ h' => Slopes.inj h h'

end Erdos1206.Angular
