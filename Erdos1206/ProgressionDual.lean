import Erdos1206.ProgressionScores

/-!
For fixed gap k and differences X,Y the two pair sums s,s+k
can be replaced by the second root of a quadratic. The second
root divided by k is J/(2n²), independently of the reduced step.
Its denominator is exactly k gcd(s,k) / gcd(X,Y,k)².
-/

namespace Erdos1206.ProgressionDual
open Collisions ProgressionRays ProgressionCount

variable {s k X Y t x y r h q m n J N W : Nat}

private theorem three : Sieve.Prime 3 := by
  refine ⟨by decide,fun t h => ?_⟩
  have sm : ∀ i, i < 4 → i ∣ 3 → i = 1 ∨ i = 3 := by decide
  exact sm _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)) h

/-- Homogeneous descent. This includes imprimitive inputs and needs
no parity or sign conditions on the four underlying bases. -/
theorem three_dvd (ht : 0 < t)
    (e : s^3 + 3*s*(t*x)^2 = (s+t*r)^3 + 3*(s+t*r)*(t*y)^2) : 3 ∣ r := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    by_cases hr : 3 ∣ r
    · exact hr
    have f : 3*s*t*x^2 =
        3*(s+t*r)*t*y^2 + 3*s*r*(s+t*r) + t^2*r^3 := by
      apply Nat.eq_of_mul_eq_mul_left ht
      grind
    have dt : 3 ∣ t := by
      have aux : 3 ∣ t^2*r^3 := by
        apply (Nat.dvd_add_iff_right (show 3 ∣ 3*(s+t*r)*t*y^2 + 3*s*r*(s+t*r) from
          ⟨(s+t*r)*t*y^2+s*r*(s+t*r),by grind⟩)).mpr
        rw [← f]
        exact ⟨s*t*x^2,by grind⟩
      rw [Nat.pow_two,Nat.pow_succ r 2,Nat.pow_two] at aux
      rcases three.split aux with a|a
      · exact (three.split a).elim id id
      exact False.elim (hr ((three.split a).elim (fun b => (three.split b).elim id id) id))
    obtain ⟨v,rfl⟩ := dt
    have ds : 3 ∣ s := by
      have key : 3*(s*v*x^2) = s*s*r +
          3*((s+3*v*r)*v*y^2+s*r*v*r+v^2*r^3) := by grind
      have aux := (Nat.dvd_add_iff_left (Nat.dvd_mul_right 3
        ((s+3*v*r)*v*y^2+s*r*v*r+v^2*r^3))).mpr
          (show 3 ∣ _ from key ▸ Nat.dvd_mul_right 3 (s*v*x^2))
      exact (three.split ((three.split aux).resolve_right hr)).elim id id
    obtain ⟨u,rfl⟩ := ds
    apply ih v (by omega) (s := u) (by omega)
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
    grind

def common (k X Y : Nat) := Nat.gcd k (Nat.gcd X Y)

theorem triple (hk : 0 < k)
    (e : s^3 + 3*s*X^2 = (s+k)^3 + 3*(s+k)*Y^2) :
    3*common k X Y ∣ k := by
  let t := common k X Y
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hk
  obtain ⟨r,er⟩ : t ∣ k := Nat.gcd_dvd_left _ _
  obtain ⟨x,ex⟩ : t ∣ X := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  obtain ⟨y,ey⟩ : t ∣ Y := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  rw [ex,ey,er] at e
  obtain ⟨a,ea⟩ := three_dvd ht e
  exact ⟨a,show k = 3*t*a by rw [er,ea]; grind⟩

/-- The factor 3 in the two norm identities causes no loss. -/
theorem norm_gcd (hk : 0 < k)
    (e : s^3 + 3*s*X^2 = (s+k)^3 + 3*(s+k)*Y^2) :
    Nat.gcd (k^2) (Nat.gcd (X^2+k^2/3) (Y^2+k^2/3)) = (common k X Y)^2 := by
  let t := common k X Y
  have eq : Nat.gcd (k^2) (Nat.gcd (X^2) (Y^2)) = t^2 := by
    rw [ProgressionScores.gcd_sq, ProgressionScores.gcd_sq]; rfl
  have td : 3*t^2 ∣ k^2/3 := by
    obtain ⟨a,ea⟩ := triple hk e
    change k = 3*t*a at ea
    rw [show k^2 = 3*(3*t^2*a^2) by rw [ea]; grind,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact Nat.dvd_mul_right _ _
  have small : t^2 ∣ k^2/3 := Nat.dvd_trans (Nat.dvd_mul_left _ _) td
  refine Nat.dvd_antisymm ?_ ?_
  · let D := Nat.gcd (k^2) (Nat.gcd (X^2+k^2/3) (Y^2+k^2/3))
    have dk : D ∣ k^2 := Nat.gcd_dvd_left _ _
    have dx : D ∣ X^2+k^2/3 := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have dy : D ∣ Y^2+k^2/3 := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have dd : D ∣ 3*(k^2/3) := by
      have d3 := Nat.dvd_trans (Nat.dvd_mul_right _ _) (triple hk e)
      rw [Nat.mul_div_cancel' (Nat.dvd_trans d3 (show k ∣ k^2 by
        rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _))]
      exact dk
    have times {a : Nat} (ha : D ∣ a + k^2/3) : D ∣ 3*a :=
      (Nat.dvd_add_iff_left dd).mpr (by rw [← Nat.mul_add]; exact Nat.dvd_trans ha (Nat.dvd_mul_left _ _))
    have d := Nat.dvd_gcd (Nat.dvd_trans dk (Nat.dvd_mul_left _ 3))
      (Nat.dvd_gcd (times dx) (times dy))
    rw [Nat.gcd_mul_left,Nat.gcd_mul_left,eq] at d
    have dz := Nat.dvd_trans d td
    change D ∣ t^2
    rw [← eq]
    exact Nat.dvd_gcd dk (Nat.dvd_gcd ((Nat.dvd_add_iff_left dz).mpr dx)
      ((Nat.dvd_add_iff_left dz).mpr dy))
  · change t^2 ∣ _
    rw [← eq]
    rw [← eq] at small
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.dvd_add
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) small) (Nat.dvd_add
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) small))

/-- For q/h in lowest terms, the three gcds from clearing the two
norm identities cancel exactly, even at 2 and 3. -/
theorem denominator (hk : 0 < k)
    (e : s^3 + 3*s*X^2 = (s+k)^3 + 3*(s+k)*Y^2)
    (co : q.Coprime h) (f : h*(Y^2+k^2/3) = k*s*q)
    (g : h*(X^2+k^2/3) = k*(s+k)*(q+h)) :
    h*(common k X Y)^2 = k*Nat.gcd s k := by
  rw [← norm_gcd hk e,← Nat.gcd_mul_left h,← Nat.gcd_mul_left h,g,f]
  apply Nat.dvd_antisymm
  · let D := Nat.gcd (h*k^2) (Nat.gcd (k*(s+k)*(q+h)) (k*s*q))
    have d1 : D ∣ h*k^2 := Nat.gcd_dvd_left _ _
    have d2 : D ∣ k*(s+k)*(q+h) := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have d3 : D ∣ k*s*q := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    -- Eliminate the mixed term, then use coprimality with q².
    have dh : D ∣ k*s*h+k^2*q := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_add d1 d3)).mpr
      rw [show h*k^2+k*s*q+(k*s*h+k^2*q) = k*(s+k)*(q+h) by grind]
      exact d2
    have d4 : D ∣ k^2 := by
      have dq : D ∣ k^2*q^2 := by
        apply (Nat.dvd_add_iff_right (Nat.dvd_trans d3 (Nat.dvd_mul_right _ h))).mpr
        rw [show k*s*q*h+k^2*q^2 = (k*s*h+k^2*q)*q by grind]
        exact Nat.dvd_trans dh (Nat.dvd_mul_right _ _)
      have := Nat.dvd_gcd d1 dq
      rwa [Nat.mul_comm h,Nat.gcd_mul_left,(co.symm.pow_right 2).gcd_eq_one,Nat.mul_one] at this
    have d5 : D ∣ k*s*h := (Nat.dvd_add_iff_left
      (Nat.dvd_trans d4 (Nat.dvd_mul_right _ _))).mpr dh
    have d6 := Nat.dvd_gcd d3 d5
    rw [Nat.gcd_mul_left,co.gcd_eq_one,Nat.mul_one] at d6
    rw [Nat.pow_two] at d4
    rw [← Nat.gcd_mul_left k]
    exact Nat.dvd_gcd d6 d4
  · have dk : k*Nat.gcd s k ∣ k^2 := by
      rw [Nat.pow_two]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.gcd_dvd_right _ _)
    have ds := Nat.mul_dvd_mul (Nat.dvd_refl k) (Nat.gcd_dvd_left s k)
    have d : k*Nat.gcd s k ∣ k*(s+k) := by
      rw [Nat.mul_add,← Nat.pow_two]; exact Nat.dvd_add ds dk
    exact Nat.dvd_gcd (Nat.dvd_trans dk (Nat.dvd_mul_left _ _)) (Nat.dvd_gcd
      (Nat.dvd_trans d (Nat.dvd_mul_right _ _)) (Nat.dvd_trans ds (Nat.dvd_mul_right _ _)))

/-- Normalize the pair sums by G, and the two differences by t.
The identities are symmetric in (Q,D) and (q,h). -/
structure Pair (Q D q h x y r : Nat) : Prop where
  old : Q.Coprime D
  new : q.Coprime h
  gap : D*h = r^2
  outer : 3*x^2+r^2 = 3*(Q+D)*(q+h)
  inner : 3*y^2+r^2 = 3*Q*q

variable {Q D G : Nat}

theorem Pair.flip (a : Pair Q D q h x y r) : Pair q h Q D x y r :=
  ⟨a.new,a.old,by rw [Nat.mul_comm,a.gap],by rw [a.outer]; grind,by rw [a.inner]; grind⟩

/-- Either projection satisfies the original equation after clearing
denominators. The second projection may represent signed bases. -/
theorem Pair.equation (a : Pair Q D q h x y r) :
    (r*Q)^3 + 3*(r*Q)*(D*x)^2 =
      (r*Q+r*D)^3 + 3*(r*Q+r*D)*(D*y)^2 := by
  obtain ⟨_,_,f,g,j⟩ := a
  grind

/-- Factor the outer and inner norms simultaneously. -/
theorem pair (hk : 0 < k)
    (e : s^3 + 3*s*X^2 = (s+k)^3 + 3*(s+k)*Y^2)
    (co : q.Coprime h) (f : h*(Y^2+k^2/3) = k*s*q)
    (g : h*(X^2+k^2/3) = k*(s+k)*(q+h))
    (hG : G = Nat.gcd s k) (ht : t = common k X Y)
    (hs : s = G*Q) (hd : k = G*D)
    (hr : k = t*r) (hx : X = t*x) (hy : Y = t*y) :
    Pair Q D q h x y r := by
  have gp : 0 < G := by rw [hG]; exact Nat.gcd_pos_of_pos_right _ hk
  have tp : 0 < t := by rw [ht]; exact Nat.gcd_pos_of_pos_left _ hk
  have den := denominator hk e co f g
  rw [← hG,← ht] at den
  have hp := Nat.pos_of_mul_pos_right (show 0 < h*t^2 by rw [den]; exact Nat.mul_pos hk gp)
  have old : Q.Coprime D := by
    apply Nat.eq_of_mul_eq_mul_left gp
    change G * Nat.gcd Q D = G * 1
    rw [← Nat.gcd_mul_left,← hs,← hd,← hG,Nat.mul_one]
  have three_k := Nat.dvd_trans (Nat.dvd_mul_right _ _) (triple hk e)
  have eq3 := Nat.mul_div_cancel' (Nat.dvd_trans three_k
    (show k ∣ k^2 by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _))
  refine ⟨old,co,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) tp)
    rw [show t^2*(D*h) = (h*t^2)*D by grind,den,Nat.mul_assoc,← hd,← Nat.mul_pow,← hr]
    exact (Nat.pow_two k).symm
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp (Nat.pow_pos (n := 2) tp))
    rw [show h*t^2*(3*x^2+r^2) = 3*(h*(X^2+k^2/3)) by
      rw [Nat.mul_left_comm 3 h,Nat.mul_add 3,eq3,hx,hr]; grind,g,den]
    rw [show k*G*(3*(Q+D)*(q+h)) = k*(G*Q+G*D)*(q+h)*3 by grind only,← hs,← hd,Nat.mul_comm 3]
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp (Nat.pow_pos (n := 2) tp))
    rw [show h*t^2*(3*y^2+r^2) = 3*(h*(Y^2+k^2/3)) by
      rw [Nat.mul_left_comm 3 h,Nat.mul_add 3,eq3,hy,hr]; grind,f,den]
    rw [show k*G*(3*Q*q) = k*(G*Q)*q*3 by grind only,← hs,Nat.mul_comm 3]

/-- The arithmetic coordinates of a row. The second root q/h
is formed directly from the progression label at *any* reduced step. -/
theorem of_label {w : Quad} (a : On N W n J (m,w)) (hn : 0 < n)
    (hk : k = 2*m^2*n) (co : q.Coprime h) (he : h*J = 2*n^2*q) :
    let s := w.a+w.b
    let X := w.b-w.a
    let Y := w.d-w.c
    let G := Nat.gcd s k
    let t := common k X Y
    h*t^2 = k*G ∧ Pair (s/G) (k/G) q h (X/t) (Y/t) (k/t) := by
  let s := w.a+w.b
  let X := w.b-w.a
  let Y := w.d-w.c
  let G := Nat.gcd s k
  let t := common k X Y
  have hm : 0 < m := a.pos
  have kp : 0 < k := by rw [hk]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm)) hn
  have hg : Good N w := a.good
  have gap : w.c+w.d = s+k := by rw [hk]; exact a.label.gap
  have e : s^3+3*s*X^2 = (s+k)^3+3*(s+k)*Y^2 := by
    have cubes {a b : Nat} (h : a ≤ b) :
        (a+b)^3+3*(a+b)*(b-a)^2 = 4*(a^3+b^3) := by
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]; grind
    unfold X Y
    rw [← gap]
    unfold s
    unfold Good at hg
    rw [cubes (by omega : w.a ≤ w.b),cubes hg.2.2.1,hg.2.2.2.2.2]
  have d3 := Nat.dvd_trans (Nat.dvd_mul_right _ _) (triple kp e)
  have eq3 := Nat.mul_div_cancel' (Nat.dvd_trans d3
    (show k ∣ k^2 by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _))
  have bal : 3*s*J = n*(4*n^2*m^2+3*(coord (m,w)).y^2) := a.balance hn
  have ey : Y = m*(coord (m,w)).y := a.diffs.2
  have ex : X^2 = Y^2+2*m^2*n*(s+k)+2*m^4*J := by
    rw [← gap]; exact a.label.rem
  have f : h*(Y^2+k^2/3) = k*s*q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 3) hn)
    rw [Nat.mul_left_comm (3*n) h,show 3*n*(Y^2+k^2/3) =
        m^2*(3*s*J) by rw [bal,ey,Nat.mul_comm 3 n,Nat.mul_assoc n,Nat.mul_add 3,eq3,hk]; grind]
    rw [show h*(m^2*(3*s*J)) = m^2*(3*s*(h*J)) by grind,he,hk]
    grind
  have g : h*(X^2+k^2/3) = k*(s+k)*(q+h) := by
    rw [ex,show Y^2+2*m^2*n*(s+k)+2*m^4*J+k^2/3 =
        Y^2+k^2/3+(k*(s+k)+2*m^4*J) by rw [hk]; grind,Nat.mul_add h,f]
    rw [show h*(k*(s+k)+2*m^4*J) = h*k*(s+k)+2*m^4*(h*J) by grind,he,hk]
    grind
  exact ⟨denominator kp e co f g, pair kp e co f g rfl rfl
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left s k)).symm
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right s k)).symm
    (Nat.mul_div_cancel' (show t ∣ k from Nat.gcd_dvd_left _ _)).symm
    (Nat.mul_div_cancel' (show t ∣ X from Nat.dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.gcd_dvd_left _ _))).symm
    (Nat.mul_div_cancel' (show t ∣ Y from Nat.dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.gcd_dvd_right _ _))).symm⟩

open SlopeProduct

/-- p = q+h, the larger numerator in the new projection. -/
def top (s k Y : Nat) := num (Y^2+k^2/3+k*s) (k*s)

def weighted (s k X Y : Nat) := (common k X Y)^2 * top s k Y

/-- Product of old and new slope numerators with the cancelled square. -/
theorem weighted_eq (hs : 0 < s) (hk : 0 < k)
    (e : s^3 + 3*s*X^2 = (s+k)^3 + 3*(s+k)*Y^2) :
    weighted s k X Y * num (s+k) s = X^2+k^2/3 := by
  let A := Y^2+k^2/3
  let B := k*s
  let d := Nat.gcd A B
  let q := A/d
  let h := B/d
  have bp : 0 < B := Nat.mul_pos hk hs
  have dp : 0 < d := Nat.gcd_pos_of_pos_right _ bp
  have co : q.Coprime h := Nat.coprime_div_gcd_div_gcd dp
  have dq : d*q = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have dh : d*h = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hp := Nat.pos_of_mul_pos_left (show 0 < d*h by rwa [dh])
  have f : h*(Y^2+k^2/3) = k*s*q := by
    change h*A = B*q
    rw [← dq,← dh]; ac_rfl
  have g : h*(X^2+k^2/3) = k*(s+k)*(q+h) := by
    have d3 := Nat.dvd_trans (Nat.dvd_mul_right _ _) (triple hk e)
    have eq3 := Nat.mul_div_cancel' (Nat.dvd_trans d3
      (show k ∣ k^2 by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _))
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 3) hs)
    have aux := congrArg (h * ·) e
    have aux' := congrArg (3*(s+k) * ·) f
    have aux'' := congrArg (h*k * ·) eq3
    grind
  have top_eq : top s k Y = q+h := by
    change (A+B)/Nat.gcd (A+B) B = q+h
    rw [Nat.gcd_add_self_left]
    change (A+B)/d = _
    rw [← dq,← dh,← Nat.mul_add,Nat.mul_div_cancel_left _ dp]
  have rest : Nat.gcd s k * num (s+k) s = s+k := by
    have := restore_num (s+k) s
    rwa [Nat.add_comm s k,Nat.gcd_add_self_left,Nat.gcd_comm k,Nat.add_comm k s] at this
  unfold weighted
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [top_eq,g,← Nat.mul_assoc,← Nat.mul_assoc,denominator hk e co f g]
  rw [show k*Nat.gcd s k*(q+h)*num (s+k) s = k*(Nat.gcd s k*num (s+k) s)*(q+h) by
    ac_rfl,rest]

def tripleTop (w : Quad) :=
  let k := w.c+w.d-(w.a+w.b)
  weighted (w.a+w.b) k (w.b-w.a) (w.d-w.c) *
    weighted (w.b-w.d) k (w.b+w.d) (w.c+w.a) *
    weighted (w.b-w.c) k (w.b+w.c) (w.d+w.a)

private theorem sums {a b : Nat} (h : a ≤ b) :
    (a+b)^3+3*(a+b)*(b-a)^2 = 4*(a^3+b^3) ∧
    (b-a)^3+3*(b-a)*(b+a)^2+4*a^3 = 4*b^3 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  grind

/-- All three signed arrangements, with the original slope product
on the left. No primitivity needed for this identity. -/
theorem product_eq {w : Quad} (hw : Good N w) :
    let k := w.c+w.d-(w.a+w.b)
    tripleTop w *
      (num (w.c+w.d) (w.a+w.b)*num (w.c-w.a) (w.b-w.d)*num (w.d-w.a) (w.b-w.c)) =
    ((w.b-w.a)^2+k^2/3)*((w.b+w.d)^2+k^2/3)*((w.b+w.c)^2+k^2/3) := by
  obtain ⟨ha,ac,cd,db,_,he⟩ := hw
  let k := w.c+w.d-(w.a+w.b)
  have := Collisions.gap ac cd db he
  have kp : 0 < k := by unfold k; omega
  have eq1 : w.a+w.b+k = w.c+w.d := by unfold k; omega
  have eq2 : w.b-w.d+k = w.c-w.a := by omega
  have eq3 : w.b-w.c+k = w.d-w.a := by omega
  have h1 := weighted_eq (X := w.b-w.a) (Y := w.d-w.c) (by omega : 0 < w.a+w.b) kp
    (by rw [eq1,(sums (by omega : w.a ≤ w.b)).1,(sums cd).1,he])
  have h2 := weighted_eq (X := w.b+w.d) (Y := w.c+w.a) (by omega : 0 < w.b-w.d) kp
    (by rw [eq2]; have := (sums (Nat.le_of_lt db)).2; have := (sums (Nat.le_of_lt ac)).2; omega)
  have h3 := weighted_eq (X := w.b+w.c) (Y := w.d+w.a) (by omega : 0 < w.b-w.c) kp
    (by rw [eq3]; have := (sums (by omega : w.c ≤ w.b)).2
        have := (sums (by omega : w.a ≤ w.d)).2; omega)
  rw [eq1] at h1
  rw [eq2] at h2
  rw [eq3] at h3
  dsimp only [tripleTop]
  rw [← h1,← h2,← h3]
  ac_rfl

/-- In particular some dual numerator p is at most 3 b^(4/3).
The square of each common difference divisor is retained. -/
theorem product_bound {w : Quad} (hw : Good N w) (prim : Rotation.gcd w = 1) :
    tripleTop w ≤ 26*w.b^4 := by
  have e := product_eq hw
  obtain ⟨_,ac,cd,db,_,he⟩ := hw
  have bp : 0 < w.b := by omega
  have low := Nat.mul_le_mul_left (tripleTop w) (Nat.le_of_lt (product_lower ac cd db he prim))
  dsimp only at e
  rw [e] at low
  let k := w.c+w.d-(w.a+w.b)
  have sm := Nat.pow_le_pow_left (by unfold k; omega : k ≤ w.b) 2
  have first : 3*((w.b-w.a)^2+k^2/3) ≤ 4*w.b^2 := by
    have := Nat.pow_le_pow_left (Nat.sub_le w.b w.a) 2
    omega
  have other (a : Nat) (ha : a ≤ w.b) : 3*((w.b+a)^2+k^2/3) ≤ 13*w.b^2 := by
    have := Nat.pow_le_pow_left (by omega : w.b+a ≤ 2*w.b) 2
    rw [Nat.mul_pow] at this
    omega
  have aux := Nat.mul_le_mul (Nat.mul_le_mul first (other _ (Nat.le_of_lt db)))
    (other _ (Nat.le_trans cd (Nat.le_of_lt db)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) bp)
  have bound : 27*(tripleTop w*w.b^2) ≤ 676*w.b^6 := by
    have lo := Nat.mul_le_mul_left 27 low
    change 27*(tripleTop w*w.b^2) ≤ 27*(((w.b-w.a)^2+k^2/3)*
      ((w.b+w.d)^2+k^2/3)*((w.b+w.c)^2+k^2/3)) at lo
    exact Nat.le_trans lo (by clear lo low e; grind)
  rw [Nat.mul_assoc,← Nat.pow_add,show 4+2=6 by decide]
  omega

end Erdos1206.ProgressionDual
