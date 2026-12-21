import Erdos1206.TicketMass

/-!
For any fixed cutoff r, quotient threshold M and error budget b, the
integer tickets work simultaneously on all sublists of a long prefix.
The estimate for short quotients does not require Chebyshev's bound.
-/
namespace Erdos1206.LogTickets
open DivisorSampling Density Sieve

variable {N M k X Z B K H R b E : Nat} {D A : List Nat}

private theorem lower_power (h : K ≤ H) (hr : H ≤ R*(H-K)) (k : Nat) :
    k*K^k ≤ R*H^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := Nat.mul_le_mul_right K ih
    have u := Nat.mul_le_mul_left R h
    have v := Nat.mul_le_mul_right K (Nat.pow_le_pow_left h k)
    rw [Nat.mul_sub] at hr
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul]
    have w : K*H^k + R*K*H^k ≤ R*H*H^k := by
      have z := Nat.mul_le_mul_right (H^k) (show K+R*K ≤ R*H by omega)
      rwa [Nat.add_mul] at z
    grind

private theorem upper_power {u : Nat} (h : u ≤ H) (k : Nat) :
    H^(k+1) ≤ u^(k+1) + (k+1)*(H-u)*H^k := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have he : H-u = d := by omega
  rw [he]
  induction k with
  | zero => simp [hd]
  | succ k ih =>
    have hi := Nat.mul_le_mul_right H ih
    have hu := Nat.mul_le_mul_right d (Nat.pow_le_pow_left h (k+1))
    rw [Nat.pow_succ H (k+1)]
    refine Nat.le_trans hi ?_
    have hh : u^(k+1)*H ≤ u^(k+1+1)+H^(k+1)*d := by
      rw [hd,Nat.mul_add,Nat.pow_succ u (k+1)]
      rw [hd] at hu
      exact Nat.add_le_add_left hu _
    rw [Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_right hh _) (Nat.le_of_eq (by
      rw [Nat.pow_succ H k,Nat.succ_mul (k+1)]
      grind))

private theorem lower_mass (ht : ∀ x, Z ≤ x → x ≤ X → H ≤ hits D x + E)
    (hz : 0 < Z) :
    X*H ≤ mass (List.range' 1 X) D + X*E + (Z-1)*H := by
  induction X with
  | zero => simp
  | succ X ih =>
    by_cases h : Z ≤ X+1
    · have h1 := ht (X+1) h (Nat.le_refl _)
      have h2 := ih (fun x hx hu => ht x hx (by omega))
      unfold mass at *
      rw [List.range'_1_concat,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton,Nat.succ_mul,Nat.succ_mul,Nat.add_comm 1 X]
      omega
    · exact Nat.le_add_left_of_le (Nat.mul_le_mul_right _ (by omega))

private theorem loss_bound (ha : A.Nodup) (hb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (ht : ∀ x, Z ≤ x → x ≤ N → H^k ≤ hits D x ^ k + E) :
    loss D A H k ≤ N*E + Z*H^k := by
  let T (x : Nat) := decide (x ≤ Z)
  have size := ha.length_le_of_subset (show A ⊆ List.range' 1 N by
    intro x hx; have := hb x hx; exact List.mem_range'_1.mpr (by omega))
  have small := (ha.sublist (List.filter_sublist (p := T))).length_le_of_subset
    (show A.filter T ⊆ List.range' 1 Z by
      intro x hx
      obtain ⟨hx,hh⟩ := List.mem_filter.mp hx
      have := hb x hx
      have : x ≤ Z := of_decide_eq_true hh
      exact List.mem_range'_1.mpr (by omega))
  rw [List.length_range'] at size small
  refine Nat.le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_right E size)
    (Nat.mul_le_mul_right (H^k) small))
  clear small size ha
  induction A with
  | nil => simp [loss]
  | cons x A ih =>
    have hh := ih (fun t ht => hb _ (List.mem_cons_of_mem _ ht))
    unfold loss at *
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    by_cases h : x ≤ Z
    · rw [List.filter_cons_of_pos (show T x from decide_eq_true h),List.length_cons,Nat.succ_mul]
      omega
    · rw [List.filter_cons_of_neg (show ¬ T x by simp [T,h])]
      have := ht x (by omega) (hb x (.head _)).2
      omega

private theorem short_mass {q : Nat} (hm : M ≤ q) (hq : 0 < q)
    (hd : ∀ d ∈ D, 0 < d) (hh : ∀ x ∈ List.range' 1 N, hits D x ≤ H)
    (ht : ∀ x, Z ≤ x → x ≤ N → H^k ≤ hits D x ^ k + E) (hz : 0 < Z) :
    short N M (draws D k) ≤ N*E + q*Z*H^k := by
  let W := draws D k
  have hs (V : List Nat) : short N M V ≤ short N q V := by
    induction V with
    | nil => exact Nat.le_refl _
    | cons d V ih =>
      unfold short at *
      simp only [List.map_cons,List.sum_cons]
      split <;> split <;> omega
  have hw := draws_pos hd k
  have hi := short_compare N q W
  rw [← total _ hw,← total _ hw] at hi
  have hi' := mass_upper (D := W) (V := List.range' 1 N) (H := H^k)
    (fun x hx => by rw [show W = draws D k by rfl,hits_draws]; exact Nat.pow_le_pow_left (hh x hx) _)
  rw [List.length_range'] at hi'
  have hu := lower_mass (D := W) (X := N/q) (H := H^k) (E := E)
    (fun x hx hu => by
      rw [show W = draws D k by rfl,hits_draws]
      exact ht x hx (Nat.le_trans hu (Nat.div_le_self _ _))) hz
  have h1 := Nat.mul_le_mul_left q hu
  have h2 := Nat.mul_le_mul_right E (Nat.mul_div_le N q)
  have h3 := Nat.mul_le_mul_right (H^k) (Nat.le_of_lt (Nat.lt_mul_div_succ N hq))
  have h4 : q*Z = q*(Z-1)+q := by rw [← Nat.mul_succ]; congr 1; omega
  have h5 := hs W
  change short N M W ≤ _
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc q (N/q),
    ← Nat.mul_assoc q (Z-1)] at h1
  rw [Nat.mul_succ,Nat.add_mul] at h3
  rw [h4,Nat.add_mul]
  unfold W at *
  omega

private theorem budget {q t : Nat}
    (ht : t = 8*(b+1)) (hq : 0 < q)
    (miss : t*K^k ≤ H^k) (err : t*E ≤ H^k) (tiny : t*q*Z ≤ N)
    (sm : short N M (draws D k) ≤ N*E + q*Z*H^k)
    (ls : loss D A H k ≤ N*E + Z*H^k) :
    b * (2*(N*(1*K^k)) + short N M (draws D k) + loss D A H k) ≤ H^k*N := by
  have em := Nat.mul_le_mul_right N miss
  have ee := Nat.mul_le_mul_right N err
  have ez := Nat.mul_le_mul_right (H^k) tiny
  have zl := Nat.mul_le_mul_right (H^k) (Nat.le_mul_of_pos_left Z hq)
  have bd := Nat.mul_le_mul_left b (Nat.add_le_add sm ls)
  subst t
  rw [Nat.one_mul]
  have h0 := Nat.mul_le_mul_right b zl
  grind

private theorem certificate {r L p : Nat}
    (hn : 2^L ≤ N) (hl : 1 ≤ L) (hp : Prime p) (h : N < p^r)
    (hh : H = (L+1)*(B+1)) :
    H/(4*r) ≤ copies B p := by
  have hn' : 0 < p := by have := hp.1; omega
  have low := Nat.pow_le_pow_left (Nat.le_trans hn (Nat.le_of_lt h)) (B+1)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm r (B+1),Nat.pow_mul p] at low
  let c := copies B p
  have cp : 1 ≤ c := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos hn'))).mpr
    (Nat.le_trans hp.1 (Nat.le_self_pow (by omega) _))
  have top := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := p^(B+1)))) r
  rw [← Nat.pow_mul 2] at top
  have mid : L*(B+1) ≤ (c+1)*r :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans low top)
  have ub := Nat.mul_le_mul_right r (show c+1 ≤ 2*c by omega)
  have ll := Nat.mul_le_mul_right (B+1) (show L+1 ≤ 2*L by omega)
  have hr : 0 < r := by
    have hpB := Nat.mul_pos hl (Nat.succ_pos B)
    by_cases hz : r = 0
    · rw [hz,Nat.mul_zero] at mid; exact False.elim (Nat.not_le_of_lt hpB mid)
    · omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*r by omega)
  refine Nat.le_trans (Nat.mul_div_le _ _) ?_
  change H ≤ 4*r*c
  rw [Nat.mul_assoc] at ll ub
  rw [Nat.mul_assoc,Nat.mul_comm r]
  omega

/-- All estimates needed to use the one-prime certificate test. -/
theorem accurate (r b M : Nat) (hr : 0 < r) :
    ∃ U, ∀ N, U ≤ N →
      ∃ (D : List Nat) (H k K : Nat), 0 < H ∧ (∀ d ∈ D, 0 < d) ∧
        (∀ x ∈ List.range' 1 N, hits D x ≤ H) ∧
        (∀ p, Prime p → p ≤ N → N < p^r → H ≤ D.count p + K) ∧
        ∀ A : List Nat, A.Nodup → (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) →
          b * (2*(N*(1*K^k)) + short N M (draws D k) + loss D A H k) ≤ H^k*N := by
  let t := 8*(b+1)
  let q := M+1
  let c := t*q
  let R := 8*r
  let k := R*t
  let B := 2*t*k
  have hq : 0 < q := Nat.succ_pos _
  have ht : 0 < t := by unfold t; omega
  have hR : 0 < R := by unfold R; omega
  have hk : 0 < k := Nat.mul_pos hR ht
  refine ⟨2^(1+4*r+c+(c+1)*B),fun N hn => ?_⟩
  let L := N.log2
  have hp := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have hl : 1+4*r+c+(c+1)*B ≤ L := (Nat.le_log2 (Nat.ne_of_gt hp)).mpr hn
  have ln : 2^L ≤ N := Nat.log2_self_le (Nat.ne_of_gt hp)
  let H := (L+1)*(B+1)
  let K := H-H/(4*r)
  let D := tickets B N N
  have hh (x : Nat) (hx : x ∈ List.range' 1 N) : hits D x ≤ H := by
    obtain ⟨h1,h2⟩ := List.mem_range'_1.mp hx
    exact upper h1 (by omega) (by omega) (Nat.le_trans (by omega : x ≤ N)
      (Nat.le_of_lt Nat.lt_log2_self))
  have hH : 0 < H := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hK : H ≤ R*(H-K) := by
    have h1 : L+1 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : 1 ≤ H/(4*r) := (Nat.le_div_iff_mul_le (by omega : 0 < 4*r)).mpr (by omega)
    have h3 := Nat.div_le_self H (4*r)
    have h4 : H-K = H/(4*r) := by unfold K; omega
    rw [h4]
    have h5 := Nat.lt_mul_div_succ H (by omega : 0 < 4*r)
    rw [Nat.mul_succ,Nat.mul_assoc] at h5
    have h6 := Nat.le_mul_of_pos_right r h2
    unfold R
    rw [Nat.mul_assoc]
    omega
  have miss : t*K^k ≤ H^k := by
    apply Nat.le_of_mul_le_mul_left _ hR
    rw [← Nat.mul_assoc]
    exact lower_power (Nat.sub_le _ _) hK k
  refine ⟨D,H,k,K,hH,pos _ _ _,hh,fun p hpr hpn h => ?_,fun A ha hb => ?_⟩
  · have h1 := certificate (B := B) ln (by omega) hpr h (H := H) rfl
    have h2 := count_prime (B := B) hpr hp hpn
    change H ≤ (tickets B N N).count p + (H-H/(4*r))
    omega
  let Z := 2^(L-c)
  have hz : 0 < Z := Nat.two_pow_pos _
  have tiny : t*q*Z ≤ N := by
    refine Nat.le_trans (Nat.mul_le_mul_right Z (Nat.le_of_lt (Nat.lt_two_pow_self (n := c)))) ?_
    unfold Z
    rw [← Nat.pow_add,Nat.add_sub_of_le (show c ≤ L by omega)]
    exact ln
  have est : ∃ E, t*E ≤ H^k ∧ ∀ x, Z ≤ x → x ≤ N → H^k ≤ hits D x ^ k + E := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    refine ⟨k*(2*(L+1))*H^i,?_,?_⟩
    · have h1 : t*(k*(2*(L+1))) ≤ H := by
        rw [show t*(k*(2*(L+1))) = (L+1)*B by unfold B; grind]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      rw [← Nat.mul_assoc,Nat.mul_comm _ (H^i)]
      conv => rhs; rw [hi,Nat.pow_succ]
      exact Nat.mul_le_mul_left _ h1
    intro x hx hxn
    have l := lower (B := B) (L := N) (Y := N) (by omega : 0 < x) hxn hxn hx
    have dlt : H-hits D x ≤ 2*(L+1) := by
      have h1 : H = (L-c)*B+(c+1)*B+(L+1) := by
        unfold H
        rw [← Nat.add_mul,show L-c+(c+1) = L+1 by omega,Nat.mul_succ]
      change (L-c)*B ≤ hits D x at l
      omega
    have hu := upper_power (hh x (List.mem_range'_1.mpr (by omega))) i
    rw [hi]
    exact Nat.le_trans hu (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ dlt)) _)
  obtain ⟨E,he,hx⟩ := est
  exact budget rfl hq miss he tiny (short_mass (Nat.le_succ M) hq (pos _ _ _) hh hx hz)
    (loss_bound ha hb hx)

end Erdos1206.LogTickets
