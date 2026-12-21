import Erdos1206.SliceTail

/-!
A bounded differences estimate with integer weights for (340).
For independent S,S' and r = p/q ≥ 1 we bound E r^(f(S)-f(S')).
The one-bit factor for Bernoulli retention b/(a+b) is
1 + ab/(a+b)^2 (r^L + r^(-L) - 2).
The proof uses the two exponential moments together at each split.
-/
namespace Erdos1206.Concentration
noncomputable section
open Classical Partition
variable {α : Type}

def weighted (a b : Nat) : List α → (List α → Nat) → Nat
  | [], f => f []
  | x::V, f => a*weighted a b V f + b*weighted a b V (fun A => f (x::A))

def Changes (L : Nat) (f : List α → Nat) := ∀ (U : List α) (x : α) (A : List α),
  f (U++x::A) ≤ f (U++A)+L ∧ f (U++A) ≤ f (U++x::A)+L

def tilt (p q H i : Nat) := p^i*q^(H-i)

theorem weighted_le (a b : Nat) (V : List α) {f g : List α → Nat} {u v : Nat}
    (h : ∀ A, u*f A ≤ v*g A) :
    u*weighted a b V f ≤ v*weighted a b V g := by
  induction V generalizing f g with
  | nil => exact h []
  | cons x V ih =>
    rw [weighted,weighted,Nat.mul_add,Nat.mul_add v,Nat.mul_left_comm u a,
      Nat.mul_left_comm v a,Nat.mul_left_comm u b,Nat.mul_left_comm v b]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih h))
      (Nat.mul_le_mul_left _ (ih (f := fun A => f (x::A)) (g := fun A => g (x::A))
        fun A => h (x::A)))

theorem tilt_step {p q H i j L : Nat} (le : q ≤ p) (hi : i ≤ H) (hj : j ≤ H)
    (diff : i ≤ j+L) :
    q^L * tilt p q H i ≤ p^L * tilt p q H j := by
  have h := power_compare (n := H+L) le diff (by omega)
  rw [show H+L-i = L+(H-i) by omega, show H+L-(j+L) = H-j by omega,
    Nat.pow_add,Nat.pow_add] at h
  unfold tilt
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

private theorem cross_bound {u v A B C D : Nat}
    (left : v*B ≤ u*A) (right : v*D ≤ u*C) :
    u*v*(A*D+B*C) ≤ u^2*(A*C)+v^2*(B*D) := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le left
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le right
  have h : u*v*(A*D+B*C)+i*j = u^2*(A*C)+v^2*(B*D) := by
    calc
      _ = (u*A)*(v*D)+(v*B)*(u*C)+i*j := by grind
      _ = (u*A)*(u*C)+(v*B)*(v*D) := by rw [hi,hj]; grind
      _ = _ := by grind
  omega

def stepFactor (a b u v : Nat) := (a^2+b^2)*(u*v)+a*b*(u^2+v^2)

private theorem step_bound {a b u v A B C D w t : Nat}
    (left : v*B ≤ u*A) (right : v*D ≤ u*C)
    (h0 : A*C*w ≤ t) (h1 : B*D*w ≤ t) :
    (a*A+b*B)*(a*C+b*D)*(w*(u*v)) ≤ t * stepFactor a b u v := by
  have h := Nat.mul_le_mul_left (a*b*w) (cross_bound left right)
  have f := Nat.mul_le_mul_left (a^2*(u*v)+a*b*u^2) h0
  have g := Nat.mul_le_mul_left (b^2*(u*v)+a*b*v^2) h1
  unfold stepFactor
  grind

/-- Symmetrized bounded differences for any bounded integer statistic. -/
theorem difference_moment (a b : Nat) {p q H L : Nat} (le : q ≤ p)
    (V : List α) (f : List α → Nat) (cap : ∀ A, f A ≤ H) (ch : Changes L f) :
    weighted a b V (fun S => tilt p q H (f S)) *
      weighted a b V (fun S => tilt p q H (H-f S)) * (p^L*q^L)^V.length ≤
    (p*q)^H * (stepFactor a b (p^L) (q^L))^V.length := by
  induction V generalizing f with
  | nil =>
    simp only [weighted,tilt,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.mul_pow,
      Nat.sub_sub_self (cap [])]
    rw [Nat.mul_mul_mul_comm,← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le (cap []),
      Nat.sub_add_cancel (cap [])]
    exact Nat.le_refl _
  | cons x V ih =>
    have ch' : Changes L (fun A => f (x::A)) := fun U y A => ch (x::U) y A
    have d (A : List α) : f (x::A) ≤ f A+L ∧ f A ≤ f (x::A)+L := ch [] x A
    have h := weighted_le a b V (f := fun A => tilt p q H (f (x::A)))
      (g := fun A => tilt p q H (f A)) fun A => tilt_step le (cap _) (cap _) (d A).1
    have g := weighted_le a b V (f := fun A => tilt p q H (H-f (x::A)))
      (g := fun A => tilt p q H (H-f A)) (u := q^L) (v := p^L) fun A =>
        tilt_step le (Nat.sub_le _ _) (Nat.sub_le _ _) (by have := (d A).2; omega)
    rw [weighted,weighted,List.length_cons,Nat.pow_succ,Nat.pow_succ (n := stepFactor _ _ _ _),
      ← Nat.mul_assoc ((p*q)^H)]
    exact step_bound h g (ih f cap ch) (ih _ (fun A => cap (x::A)) ch')

theorem event_lower (a b : Nat) (V : List α) (g : Event α)
    (f : List α → Nat) (k : Nat) (h : ∀ A, g A → k ≤ f A) :
    mass a b V g * k ≤ weighted a b V f := by
  induction V generalizing g f with
  | nil =>
    simp only [mass,weighted]
    split
    · simpa using h [] ‹_›
    · simp
  | cons x V ih =>
    rw [mass,weighted,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc b]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ _ h))
      (Nat.mul_le_mul_left _ (ih (fun A => g (x::A)) (fun A => f (x::A)) fun A => h (x::A)))

/-- Two sets of values separated by d. Cancel the common factor (pq)^H
so the estimate is independent of the range H. -/
theorem difference_tail (a b : Nat) {p q H L : Nat} (le : q ≤ p) (pos : 0 < q)
    (V : List α) (f : List α → Nat) (cap : ∀ A, f A ≤ H) (ch : Changes L f)
    (t d : Nat) (room : t+d ≤ H) :
    mass a b V (fun A => f A ≤ t) * mass a b V (fun A => t+d ≤ f A) *
        (p^d*(p^L*q^L)^V.length) ≤
      q^d * (stepFactor a b (p^L) (q^L))^V.length := by
  have up := event_lower a b V (fun A => t+d ≤ f A) (fun A => tilt p q H (f A))
    (tilt p q H (t+d)) fun A h => power_compare le h (cap A)
  have dn := event_lower a b V (fun A => f A ≤ t) (fun A => tilt p q H (H-f A))
    (tilt p q H (H-t)) fun A h => power_compare le (Nat.sub_le_sub_left h H) (Nat.sub_le _ _)
  have eq : tilt p q H (t+d) * tilt p q H (H-t) * q^d = p^d*(p*q)^H := by
    unfold tilt
    rw [Nat.sub_sub_self (by omega : t ≤ H),Nat.mul_mul_mul_comm,
      ← Nat.pow_add,← Nat.pow_add,Nat.mul_assoc,← Nat.pow_add,
      show t+d+(H-t) = d+H by omega,show H-(t+d)+t+d = H by omega,
      Nat.pow_add,Nat.mul_pow,Nat.mul_assoc]
  have h := Nat.mul_le_mul_right (q^d) (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul up dn)) (difference_moment a b le V f cap ch))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := H)
    (Nat.mul_pos (Nat.lt_of_lt_of_le pos le) pos))
  rw [Nat.mul_mul_mul_comm (mass _ _ _ _) (tilt _ _ _ _) (mass _ _ _ _) (tilt _ _ _ _),
    Nat.mul_right_comm (_ * (_ * _)) ((p^L*q^L)^V.length),
    Nat.mul_assoc _ (_ * _) (q^d),eq] at h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

/-- A lower bound for the mass below a threshold just above the mean. -/
theorem below_mean (a b : Nat) (V : List α) (f : List α → Nat) (t : Nat) :
    t*(a+b)^V.length ≤ weighted a b V f + t*mass a b V (fun A => f A ≤ t) := by
  have lower := event_lower a b V (fun A => ¬ f A ≤ t ∧ True) f t fun A h => by omega
  have e := split a b V (fun _ => True) (fun A => f A ≤ t)
  simp only [and_true,full] at lower e
  rw [← e,Nat.mul_add,Nat.mul_comm t (mass _ _ _ (fun A => ¬ f A ≤ t))]
  exact Nat.add_le_add_right lower _

/-- Upper tail with a certified gap between t and the mean.
For the lower tail apply the same result to H-f. -/
theorem above_mean (a b : Nat) {p q H L : Nat} (le : q ≤ p) (pos : 0 < q)
    (V : List α) (f : List α → Nat) (cap : ∀ A, f A ≤ H) (ch : Changes L f)
    (t d r : Nat) (room : t+d ≤ H)
    (gap : weighted a b V f + r*(a+b)^V.length ≤ t*(a+b)^V.length) :
    r*(a+b)^V.length * mass a b V (fun A => t+d ≤ f A) *
        (p^d*(p^L*q^L)^V.length) ≤
      t*(q^d * (stepFactor a b (p^L) (q^L))^V.length) := by
  have h : r*(a+b)^V.length ≤ t*mass a b V (fun A => f A ≤ t) := by
    have := below_mean a b V f t; omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) ?_
  rw [Nat.mul_assoc t,Nat.mul_assoc t]
  exact Nat.mul_le_mul_left _ (difference_tail a b le pos V f cap ch t d room)

def roots (R : List α) (Q : α → List α) (b : Bool) (S : List α) :=
  cnt (fun z => (z ∈ S ↔ b = true) ∧ ∀ y ∈ Q z, y ∉ S) R

theorem roots_le (R : List α) (Q : α → List α) (b : Bool) (S : List α) :
    roots R Q b S ≤ R.length := List.countP_le_length

private theorem count_change (P P' E : α → Prop) (R : List α)
    (same : ∀ z, ¬ E z → (P z ↔ P' z)) :
    cnt P R ≤ cnt P' R + cnt E R := by
  induction R with
  | nil => simp
  | cons z R ih =>
    by_cases h : E z
    · rw [cnt_cons_pos h]
      by_cases p : P z <;> by_cases q : P' z <;>
        simp only [cnt_cons_pos, cnt_cons_neg, p, q, not_false_eq_true] <;> omega
    · rw [cnt_cons_neg h]
      by_cases p : P z
      · rw [cnt_cons_pos p,cnt_cons_pos ((same z h).mp p)]; omega
      · rw [cnt_cons_neg p,cnt_cons_neg (mt (same z h).mpr p)]; omega

/-- A flip affects the root itself at most once, plus its K occurrences
as a test point. Both the inside and outside counts are covered. -/
theorem roots_changes (R : List α) (Q : α → List α) (b : Bool) (nd : R.Nodup)
    {K : Nat} (overlap : ∀ x, cnt (fun z => x ∈ Q z) R ≤ K) :
    Changes (K+1) (roots R Q b) := by
  intro U x A
  let E (z : α) := z = x ∨ x ∈ Q z
  have one : cnt (fun z => z = x) R ≤ 1 := by
    have h : R.filter (fun z => decide (z = x)) ⊆ [x] := by
      intro z hz; simp [(of_decide_eq_true (List.mem_filter.mp hz).2 : z = x)]
    have ndf : (R.filter (fun z => decide (z = x))).Nodup := nd.filter _
    have t := ndf.length_le_of_subset h
    simpa [cnt,List.countP_eq_length_filter] using t
  have hE : cnt E R ≤ K+1 := by
    have h := count_change E (fun z => z = x) (fun z => x ∈ Q z) R
      (fun z hz => by simp [E,hz])
    have := overlap x
    omega
  let P (S : List α) (z : α) := (z ∈ S ↔ b = true) ∧ ∀ y ∈ Q z, y ∉ S
  have same (z) (hz : ¬ E z) : P (U++x::A) z ↔ P (U++A) z := by
    have ne (y) (hy : y ∈ Q z) : y ≠ x := fun eq => hz (.inr (eq ▸ hy))
    have zx : z ≠ x := fun eq => hz (.inl eq)
    simp only [P,List.mem_append,List.mem_cons,zx,false_or]
    exact and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => by
      simp [ne y hy]
  exact ⟨Nat.le_trans (count_change _ _ E R same) (Nat.add_le_add_left hE _),
    Nat.le_trans (count_change _ _ E R fun z hz => (same z hz).symm) (Nat.add_le_add_left hE _)⟩

theorem complement_changes {H L : Nat} {f : List α → Nat} (h : Changes L f) :
    Changes L (fun A => H-f A) := by
  intro U x A
  have := h U x A
  dsimp; omega

theorem weighted_add (a b : Nat) (V : List α) (f g : List α → Nat) :
    weighted a b V (fun A => f A + g A) = weighted a b V f + weighted a b V g := by
  induction V generalizing f g with
  | nil => rfl
  | cons x V ih =>
    rw [weighted,ih,ih (fun A => f (x::A)) (fun A => g (x::A)),weighted,weighted]
    grind

theorem complement_mean (a b H : Nat) (V : List α) (f : List α → Nat) (cap : ∀ A, f A ≤ H) :
    weighted a b V (fun A => H-f A) + weighted a b V f = H*(a+b)^V.length := by
  rw [← weighted_add,show (fun A => H-f A+f A) = (fun _ => H) from
    funext fun _ => Nat.sub_add_cancel (cap _)]
  clear cap f
  induction V with
  | nil => simp [weighted]
  | cons x V ih => rw [weighted,ih,List.length_cons,Nat.pow_succ]; grind

private theorem tested (a b : Nat) {V : List α} (nd : V.Nodup) {x : α} (xv : x ∈ V)
    (Q : List α) (out : x ∉ Q) (bit : Bool) :
    (a+b)*mass a b V (fun A => (x ∈ A ↔ bit = true) ∧ ∀ y ∈ Q, y ∉ A) =
      (if bit then b else a)*mass a b V (fun A => ∀ y ∈ Q, y ∉ A) := by
  let g : Event α := fun A => ∀ y ∈ Q, y ∉ A
  have h := pin_one a b nd xv (g := g)
    (fun _ _ sub _ h y hy ht => h y hy (sub ht))
  have e : (fun A => g (x::A)) = g := by
    funext A
    apply propext
    exact ⟨fun h y hy ht => h y hy (.tail _ ht),fun h y hy ht =>
      (List.mem_cons.mp ht).elim (fun eq => out (eq ▸ hy)) (h y hy)⟩
  rw [e] at h
  cases bit
  · have s := congrArg ((a+b)*·) (split a b V g (fun A => x ∈ A))
    rw [Nat.mul_add,h,Nat.add_mul a b (mass a b V g)] at s
    simpa [g] using (Nat.add_right_cancel s)
  · simpa [g] using h

private theorem absent_mean (a b : Nat) {V Q : List α} (nd : V.Nodup)
    (nq : Q.Nodup) (sub : Q ⊆ V) :
    (a+b)^Q.length * mass a b V (fun A => ∀ y ∈ Q, y ∉ A) =
      a^Q.length * (a+b)^V.length := by
  induction Q with
  | nil => simp [full]
  | cons x Q ih =>
    obtain ⟨out,nq⟩ := List.nodup_cons.mp nq
    obtain ⟨xv,sub⟩ := List.cons_subset.mp sub
    have e : (fun A : List α => ∀ y ∈ x::Q, y ∉ A) =
        (fun A => (x ∈ A ↔ false = true) ∧ ∀ y ∈ Q, y ∉ A) := by simp
    rw [e,List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,
      tested a b nd xv Q out false]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [Nat.mul_left_comm,ih nq sub]
    ac_rfl

theorem root_mass (a b : Nat) {V : List α} (nd : V.Nodup) {x : α}
    (Q : List α) (nq : (x::Q).Nodup) (sub : x::Q ⊆ V) (bit : Bool) :
    (a+b)^(Q.length+1) * mass a b V (fun A => (x ∈ A ↔ bit = true) ∧ ∀ y ∈ Q, y ∉ A) =
      (if bit then b else a)*a^Q.length*(a+b)^V.length := by
  obtain ⟨xv,s⟩ := List.cons_subset.mp sub
  obtain ⟨out,n⟩ := List.nodup_cons.mp nq
  rw [Nat.pow_succ,Nat.mul_assoc,tested a b nd xv Q out bit,Nat.mul_left_comm,
    absent_mean a b nd n s,Nat.mul_assoc]

theorem roots_mean (a b : Nat) {V : List α} (nd : V.Nodup)
    (R : List α) (Q : α → List α) (bit : Bool)
    (fit : ∀ z ∈ R, (z::Q z).Nodup ∧ z::Q z ⊆ V) (pos : 0 < a+b) :
    weighted a b V (roots R Q bit) = (R.map fun z =>
      (if bit then b else a)*a^(Q z).length*(a+b)^(V.length-((Q z).length+1))).sum := by
  induction R with
  | nil =>
    change weighted a b V (fun _ => 0) = 0
    clear fit nd Q
    induction V with
    | nil => rfl
    | cons x V ih => simp only [weighted,ih,Nat.mul_zero,Nat.add_zero]
  | cons z R ih =>
    let g : Event α := fun A => (z ∈ A ↔ bit = true) ∧ ∀ y ∈ Q z, y ∉ A
    have e : roots (z::R) Q bit = (fun A => (if g A then 1 else 0)+roots R Q bit A) := by
      funext A
      by_cases h : g A
      · simp only [h,↓reduceIte,Nat.add_comm 1]
        exact cnt_cons_pos (x := z) (P := fun y => (y ∈ A ↔ bit = true) ∧ ∀ u ∈ Q y, u ∉ A) h R
      · simp only [h,↓reduceIte,Nat.zero_add]
        exact cnt_cons_neg (x := z) (P := fun y => (y ∈ A ↔ bit = true) ∧ ∀ u ∈ Q y, u ∉ A) h R
    have w (U : List α) (f : Event α) :
        weighted a b U (fun A => if f A then 1 else 0) = mass a b U f := by
      induction U generalizing f with
      | nil => rfl
      | cons x U h => rw [weighted,h,h (fun A => f (x::A)),mass]
    rw [e,weighted_add,List.map_cons,List.sum_cons,ih (fun y hy => fit y (.tail _ hy))]
    have wg : weighted a b V (fun A => if g A then 1 else 0) = mass a b V g := by
      rw [← w V g]; congr 1; funext A; by_cases h : g A <;> simp [h]
    rw [wg]
    obtain ⟨n,s⟩ := fit z (.head _)
    have l : (Q z).length+1 ≤ V.length := n.length_le_of_subset s
    apply congrArg (· + _)
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := (Q z).length+1) pos)
    unfold g
    rw [root_mass a b nd _ n s,Nat.mul_left_comm,← Nat.pow_add,Nat.add_sub_of_le l]

end
end Erdos1206.Concentration
