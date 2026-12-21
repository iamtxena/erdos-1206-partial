import Erdos1206.Finite

/-!
An elementary bound for the number of bounded solutions of x² − D y² = M.
After removing square factors from D and the gcd from (x,y), group points
by the size of y²+1 and a divisor of M. Within each group, the determinant
of two points is both a multiple of M/2 and strictly smaller in magnitude.
-/
namespace Erdos1206.Conic

abbrev Pair := Nat × Nat

def Eqn (D M : Nat) (p : Pair) : Prop := p.1^2 = D*p.2^2 + M

def Primitive (D M : Nat) (p : Pair) : Prop := Eqn D M p ∧ Nat.gcd p.1 p.2 = 1

def Squarefree (D : Nat) := ∀ d : Nat, d*d ∣ D → d = 1

private theorem cancel {m x y : Nat} (h : Nat.gcd m x = 1) (hd : m ∣ x*y) : m ∣ y := by
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
  have := Nat.gcd_eq_one_iff.mp h a (he ▸ Nat.dvd_mul_right a b) ha
  rw [this, Nat.one_mul] at he; subst m; exact hb

private theorem coprime {D M : Nat} {p : Pair} (h : Primitive D M p) :
    Nat.gcd M p.2 = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd hy
  have hd' : d ∣ p.1*p.1 := by
    rw [← Nat.pow_two, h.1]
    exact Nat.dvd_add (Nat.dvd_trans hy (by
      rw [Nat.pow_two]
      exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))) hd
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd'
  have h1 := Nat.gcd_eq_one_iff.mp h.2 a ha (Nat.dvd_trans (Nat.dvd_mul_right a b) hy)
  have h2 := Nat.gcd_eq_one_iff.mp h.2 b hb (Nat.dvd_trans (Nat.dvd_mul_left b a) hy)
  rw [h1,h2]

private theorem cancel_y {D M : Nat} {p : Pair} (h : Primitive D M p) {d z : Nat}
    (hd : d ∣ M) (hz : d ∣ p.2*z) : d ∣ z :=
  cancel (Nat.gcd_eq_one_iff.mpr (fun k hk => Nat.gcd_eq_one_iff.mp
    (coprime h) k (Nat.dvd_trans hk hd))) hz

-- If d divides 2X and its square divides M, the part left after
-- splitting off a divisor of 2 has square dividing D, hence is 1.
private theorem common {D M : Nat} (hf : Squarefree D) {p : Pair} (h : Primitive D M p)
    {d : Nat} (hd : d*d ∣ M) (hx : d ∣ 2*p.1) : d ∣ 2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hx
  have hb' : b*b ∣ M := Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_mul_left b a)
    (Nat.dvd_mul_left b a)) hd
  have hu : b*b ∣ D*p.2^2 := by
    apply (Nat.dvd_add_iff_left hb').mpr
    rw [← h.1,Nat.pow_two]
    exact Nat.mul_dvd_mul hb hb
  rw [Nat.mul_comm D, Nat.pow_two, Nat.mul_assoc] at hu
  have he := hf b (cancel_y h hb' (cancel_y h hb' hu))
  rwa [he,Nat.mul_one]

private theorem combine {d e z : Nat} (hd : d ∣ z) (he : e ∣ z)
    (hc : Nat.gcd d e ∣ 2) : d*e ∣ 2*z := by
  obtain ⟨t,rfl⟩ := hd
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp he
  have ha' := Nat.dvd_trans (Nat.dvd_gcd ha (Nat.dvd_mul_right a b)) hc
  rw [Nat.mul_left_comm 2 d]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.mul_dvd_mul ha' hb)

private theorem ordered {D M : Nat} (hm : 0 < M) {p q : Pair}
    (hp : Eqn D M p) (hq : Eqn D M q) (h : p.2 < q.2) : q.1*p.2 < p.1*q.2 := by
  have ht := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) hm
  have hs : (q.1*p.2)^2 < (p.1*q.2)^2 := by
    rw [Nat.mul_pow,Nat.mul_pow,hp,hq]
    grind
  exact Nat.lt_of_not_ge (fun he => Nat.not_lt_of_ge (Nat.pow_le_pow_left he 2) hs)

-- A reference o at the minimum y gives nonnegative determinants.
private def Label (o : Pair) (M d : Nat) (p : Pair) : Prop :=
  ∃ z, o.1*p.2 = p.1*o.2 + z ∧ d ∣ z ∧ M/d ∣ o.1*p.2 + p.1*o.2

private theorem label {D M : Nat} (hm : 0 < M) {o p : Pair} (ho : Eqn D M o)
    (hp : Eqn D M p) (hle : o.2 ≤ p.2) : ∃ d, d ∣ M ∧ Label o M d p := by
  have hh : p.1*o.2 ≤ o.1*p.2 := by
    rcases Nat.eq_or_lt_of_le hle with he | he
    · have h1 : o.1 = p.1 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [ho,hp,he])
      rw [he,h1]
      omega
    · exact Nat.le_of_lt (ordered hm ho hp he)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hh
  have hv : M ∣ z*(o.1*p.2 + p.1*o.2) := by
    have hu : (o.1*p.2)^2 + M*o.2^2 = (p.1*o.2)^2 + M*p.2^2 := by
      rw [Nat.mul_pow,Nat.mul_pow,ho,hp]
      grind
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left hle 2)
    rw [hv,hz] at hu
    exact ⟨v, by rw [hz]; grind⟩
  obtain ⟨d,e,hd,he,hde⟩ := Nat.dvd_mul.mp hv
  have hdm : d ∣ M := ⟨e,hde.symm⟩
  have hdpos := Nat.pos_of_dvd_of_pos hdm hm
  have hed : M/d = e := Nat.eq_of_mul_eq_mul_left hdpos
    (by rw [Nat.mul_div_cancel' hdm,hde])
  exact ⟨d,hdm,z,hz,hd,hed ▸ he⟩

private theorem valid_label {D M : Nat} (hf : Squarefree D) {o p : Pair}
    (ho : Primitive D M o) (hp : Primitive D M p)
    {d : Nat} (hd : d ∣ M) (hl : Label o M d p) : Nat.gcd d (M/d) ∣ 2 := by
  obtain ⟨z,hz,h1,h2⟩ := hl
  let g := Nat.gcd d (M/d)
  have hg1 : g ∣ d := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ M/d := Nat.gcd_dvd_right _ _
  have hg : g*g ∣ M := by
    have := Nat.mul_dvd_mul hg1 hg2
    rwa [Nat.mul_div_cancel' hd] at this
  have hx : g ∣ p.2*(2*o.1) := by
    have := Nat.dvd_add (Nat.dvd_trans hg1 h1) (Nat.dvd_trans hg2 h2)
    rwa [show z+(o.1*p.2+p.1*o.2) = p.2*(2*o.1) by grind] at this
  exact common hf ho hg (cancel_y hp (Nat.dvd_trans hg1 hd) hx)

private theorem det_dvd {D M : Nat} (hf : Squarefree D) {o p q : Pair}
    (ho : Primitive D M o) (hp : Primitive D M p)
    {d : Nat} (hd : d ∣ M) (hl : Label o M d p) (hr : Label o M d q)
    {v : Nat} (hv : p.1*q.2 = q.1*p.2 + v) : M ∣ 2*v := by
  have hc := valid_label hf ho hp hd hl
  obtain ⟨z,hz,h1,h2⟩ := hl
  obtain ⟨w,hw,h3,h4⟩ := hr
  have h5 : d ∣ v := by
    apply cancel_y ho hd
    apply (Nat.dvd_add_iff_left (Nat.dvd_trans h1 (Nat.dvd_mul_right z q.2))).mpr
    rw [show o.2*v+z*q.2 = w*p.2 by grind]
    exact Nat.dvd_trans h3 (Nat.dvd_mul_right _ _)
  have h6 : M/d ∣ v := by
    apply cancel_y ho (Nat.div_dvd_of_dvd hd)
    apply (Nat.dvd_add_iff_left (Nat.dvd_trans h4 (Nat.dvd_mul_right _ p.2))).mpr
    rw [show o.2*v+(o.1*q.2+q.1*o.2)*p.2 = (o.1*p.2+p.1*o.2)*q.2 by grind]
    exact Nat.dvd_trans h2 (Nat.dvd_mul_right _ _)
  have := combine h5 h6 hc
  rwa [Nat.mul_div_cancel' hd] at this

-- For u = Y' − Y > 0 and v = XY' − X'Y, the norm identity gives
-- XX' ≥ DYY' + M, hence Xv ≤ Mu. In a common bin, 2u ≤ Y < X.
private theorem close {D M : Nat} (hd : 0 < D) (hm : 0 < M) {p q : Pair}
    (hp : Eqn D M p) (hq : Eqn D M q) (hle : p.2 < q.2)
    (hclose : q.2^2+1 < 2*(p.2^2+1))
    {v : Nat} (hv : p.1*q.2 = q.1*p.2 + v) : 2*v < M := by
  have hl : p.2 < p.1 := by
    have := Nat.le_mul_of_pos_left (p.2^2) hd
    apply Nat.lt_of_not_ge
    intro he
    have := Nat.pow_le_pow_left he 2
    unfold Eqn at hp
    omega
  have hh : 2*q.2 ≤ 3*p.2 := by
    apply Nat.le_of_not_gt
    intro he
    have := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
    rw [Nat.mul_pow, Nat.mul_pow] at this
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hle)
  have hsq : (p.1*q.1)^2 = (D*p.2*q.2+M)^2 + D*M*u^2 := by
    rw [Nat.mul_pow,hp,hq,hu]
    grind
  have hlo : D*p.2*q.2+M ≤ p.1*q.1 := by
    apply Nat.le_of_not_gt
    intro he
    have := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
    omega
  have hu' : p.1*v ≤ M*u := by
    have h1 := Nat.mul_le_mul_right p.2 hlo
    have h2 := congrArg (p.1 * ·) hv
    have h3 := congrArg (· * q.2) hp
    have h4 := congrArg (M * ·) hu
    grind
  apply Nat.lt_of_mul_lt_mul_left (a := p.1)
  have h5 := Nat.mul_lt_mul_of_pos_left (show 2*u < p.1 by omega) hm
  grind

private theorem unique_aux {D M : Nat} (hd : 0 < D) (hm : 0 < M) (hf : Squarefree D)
    {o p q : Pair} (ho : Primitive D M o) (hp : Primitive D M p) (hq : Primitive D M q)
    {d : Nat} (h : d ∣ M) (hl : Label o M d p) (hr : Label o M d q)
    (hc : q.2^2+1 < 2*(p.2^2+1)) : q.2 ≤ p.2 := by
  apply Nat.le_of_not_gt
  intro hlt
  have hu := ordered hm hp.1 hq.1 hlt
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hu)
  have h1 := det_dvd hf ho hp h hl hr hv
  have h2 := close hd hm hp.1 hq.1 hlt hc hv
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) h1) h2

private theorem primitive_count {B T D M : Nat} (ht : FewDivisors B T)
    (hd : 0 < D) (hm : 0 < M) (hb : M ≤ B) (hf : Squarefree D) :
    Count (fun p => Primitive D M p ∧ p.1^2 ≤ B) (T*T) := by
  let P (p : Pair) := Primitive D M p ∧ p.1^2 ≤ B
  by_cases he : ∃ n, ∃ p, P p ∧ p.2 = n
  case neg => exact Count.empty fun p hp => he ⟨_,p,hp,rfl⟩
  obtain ⟨_,⟨o,ho,rfl⟩,hmin⟩ := Divisors.least he
  let bucket (p : Pair) := 2^((p.2^2+1).log2)
  have hbucket (p : Pair) (hp : P p) : bucket p ∣ 2^B.log2 := by
    have hu : p.2^2+1 ≤ B := by
      have := Nat.le_mul_of_pos_left (p.2^2) hd
      exact Nat.le_trans (by rw [hp.1.1]; omega) hp.2
    have he : (p.2^2+1).log2 ≤ B.log2 := by
      have := (Nat.log2_lt (show p.2^2+1 ≠ 0 by omega)).mpr
        (Nat.lt_of_le_of_lt hu (Nat.lt_log2_self (n := B)))
      omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
    rw [hj,Nat.pow_add]
    exact Nat.dvd_mul_right _ _
  have near (p q : Pair) (h : bucket p = bucket q) : q.2^2+1 < 2*(p.2^2+1) := by
    have h1 := Nat.lt_log2_self (n := q.2^2+1)
    rw [Nat.pow_succ 2] at h1
    have h2 := Nat.log2_self_le (show p.2^2+1 ≠ 0 by omega)
    unfold bucket at h
    omega
  apply (ht M hm hb).index (Label o M)
  · exact fun p hp => label hm ho.1.1 hp.1.1 (hmin _ ⟨p,hp,rfl⟩)
  intro d h
  apply (ht (2^B.log2) (Nat.pow_pos (by decide)) (Nat.log2_self_le (by omega))).pull bucket
  · exact fun p hp => hbucket p hp.1
  intro p hp q hq he
  have h1 := unique_aux hd hm hf ho.1 hp.1.1 hq.1.1 h hp.2 hq.2 (near p q he)
  have h2 := unique_aux hd hm hf ho.1 hq.1.1 hp.1.1 h hq.2 hp.2 (near q p he.symm)
  have hy : p.2 = q.2 := by omega
  exact Prod.ext ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
    (by rw [hp.1.1.1,hq.1.1.1,hy])) hy

private theorem reduce {D M : Nat} (hm : 0 < M) (p : Pair) (hp : Eqn D M p) :
    let g := Nat.gcd p.1 p.2
    0 < g ∧ g^2 ∣ M ∧ Primitive D (M/g^2) (p.1/g,p.2/g) := by
  let g := Nat.gcd p.1 p.2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by
    by_cases h : p.1 = 0
    · unfold Eqn at hp
      rw [h] at hp
      omega
    · omega)
  have hx : g*(p.1/g) = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*(p.2/g) = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have he : g^2*(p.1/g)^2 = g^2*(D*(p.2/g)^2) + M := by
    rw [← Nat.mul_pow,hx,hp,Nat.mul_left_comm (g^2),← Nat.mul_pow,hy]
  have hdiv : g^2 ∣ M :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr (by rw [← he]; exact Nat.dvd_mul_right _ _)
  refine ⟨hg,hdiv,?_,?_⟩
  · change (p.1/g)^2 = D*(p.2/g)^2 + M/g^2
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hg)
    rw [Nat.mul_add, Nat.mul_div_cancel' hdiv,he]
  · change Nat.gcd (p.1/g) (p.2/g) = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.gcd_mul_left, hx, hy, Nat.mul_one]

private theorem squarefree_count {B T D M : Nat} (ht : FewDivisors B T)
    (hd : 0 < D) (hm : 0 < M) (hb : M ≤ B) (hf : Squarefree D) :
    Count (fun p => Eqn D M p ∧ p.1^2 ≤ B) (T*(T*T)) := by
  apply (ht M hm hb).index (fun g p => Nat.gcd p.1 p.2 = g)
  · intro p hp
    have hg := (reduce hm p hp.1).2.1
    rw [Nat.pow_two] at hg
    exact ⟨_,Nat.dvd_trans (Nat.dvd_mul_right _ _) hg,rfl⟩
  intro g hgm
  by_cases h : g^2 ∣ M
  case neg =>
    exact Count.empty fun p hp => h (by rw [← hp.2]; exact (reduce hm p hp.1.1).2.1)
  have hm' : 0 < M/g^2 := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' h]; exact hm :
    0 < g^2*(M/g^2))
  apply (primitive_count ht hd hm' (Nat.le_trans (Nat.div_le_self _ _) hb) hf).pull
    (fun p => (p.1/g,p.2/g))
  · intro p hp
    rw [← hp.2]
    exact ⟨(reduce hm p hp.1.1).2.2, Nat.le_trans (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2)
      hp.1.2⟩
  intro p hp q hq he
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  have h1 := congrArg (g * ·) hx
  have h2 := congrArg (g * ·) hy
  rw [Nat.mul_div_cancel' (show g ∣ p.1 by rw [← hp.2]; exact Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (show g ∣ q.1 by rw [← hq.2]; exact Nat.gcd_dvd_left _ _)] at h1
  rw [Nat.mul_div_cancel' (show g ∣ p.2 by rw [← hp.2]; exact Nat.gcd_dvd_right _ _),
      Nat.mul_div_cancel' (show g ∣ q.2 by rw [← hq.2]; exact Nat.gcd_dvd_right _ _)] at h2
  exact Prod.ext h1 h2

theorem count {B T M : Nat} (ht : FewDivisors B T) (hm : 0 < M) (hb : M ≤ B)
    (D : Nat) (hd : 0 < D) :
    Count (fun p => Eqn D M p ∧ p.1^2 ≤ B) (T*(T*T)) := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    by_cases hf : Squarefree D
    · exact squarefree_count ht hd hm hb hf
    unfold Squarefree at hf
    obtain ⟨d,h⟩ := Classical.not_forall.mp hf
    have hh := Classical.not_imp.mp h
    obtain ⟨k,hk⟩ := hh.1
    have hk' : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hd : 0 < d*d*k)
    have hlt : k < D := by
      have hne := hh.2
      have hd' := Nat.pos_of_dvd_of_pos hh.1 hd
      have hdd : 1 < d*d := by
        have hdp := Nat.pos_of_mul_pos_left hd'
        have := Nat.le_mul_of_pos_left d hdp
        omega
      have := Nat.mul_lt_mul_of_pos_right hdd hk'
      omega
    apply (ih k hlt hk').pull (fun p => (p.1,d*p.2))
    · intro p hp
      refine ⟨?_,hp.2⟩
      change p.1^2 = k*(d*p.2)^2 + M
      rw [hp.1,hk]
      grind
    · intro p hp q hq he
      obtain ⟨hx,hy⟩ := Prod.mk.inj he
      exact Prod.ext hx (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hh.1 hd)) hy)

end Erdos1206.Conic
