import Erdos1206.ProgressionAverage
import Erdos1206.Alteration

/-!
Choose a whole unit class by averaging the finite collision bound.
No asymptotics for Euler's totient are required.
-/

namespace Erdos1206.ProgressionAverage
open ProgressionRays ProgressionCount Collisions

variable {N M W H T : Nat}

-- Lift a unit modulo t to one coprime to any other positive modulus.
private theorem lift_aux (t a m : Nat) (hm : 0 < m) (ha : t.Coprime a) :
    ∃ k, m.Coprime (a+t*k) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m = 1
    · exact ⟨0,h ▸ Nat.coprime_one_left _⟩
    obtain ⟨p,⟨hp,hpm⟩,hle⟩ := Divisors.least (P := fun p => 1 < p ∧ p ∣ m)
      ⟨m,by omega,Nat.dvd_refl _⟩
    obtain ⟨v,hv⟩ := hpm
    have vp := Nat.pos_of_mul_pos_left (show 0 < p*v by omega)
    have vl : v < m := by have := Nat.mul_lt_mul_of_pos_right hp vp; omega
    obtain ⟨k,hk⟩ := ih v vl vp
    by_cases hx : p.Coprime (a+t*k)
    · exact ⟨k,hv ▸ hx.mul_left hk⟩
    have pd (x : Nat) (hd : ¬ p.Coprime x) : p ∣ x := by
      have h1 := Nat.gcd_pos_of_pos_left x (show 0 < p by omega)
      have h2 := Nat.gcd_le_left x (show 0 < p by omega)
      have h3 := hle (Nat.gcd p x) ⟨by unfold Nat.Coprime at hd; omega,
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) (show p ∣ m from ⟨v,hv⟩)⟩
      rw [show p = Nat.gcd p x by omega]
      exact Nat.gcd_dvd_right _ _
    have hd := pd _ hx
    have htv : p.Coprime (t*v) := by
      have hh : t.Coprime (a+t*k) := by
        rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_right]
        exact ha
      exact (hh.symm.coprime_dvd_left hd).mul_right (hk.symm.coprime_dvd_left hd)
    refine ⟨k+v,?_⟩
    rw [hv,Nat.mul_add,← Nat.add_assoc]
    apply Nat.Coprime.mul_left
    · apply Classical.byContradiction
      intro h
      have hu := (Nat.dvd_add_iff_right hd).mpr (pd _ h)
      have := Nat.gcd_eq_one_iff.mp htv p (Nat.dvd_refl _) hu
      omega
    · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_right_right]
      exact hk

/-- Each residue is a divisor of m times a unit modulo m. -/
theorem lift_unit {a m : Nat} (hm : 0 < m) (ha : a < m) :
    ∃ r g, r < m ∧ m.Coprime r ∧ g ∣ m ∧ (g*r)%m = a := by
  let g := Nat.gcd m a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left a hm
  obtain ⟨k,hk⟩ := lift_aux _ _ m hm (Nat.coprime_div_gcd_div_gcd hg)
  let x := a/g + m/g*k
  have hx : g*x = a+m*k := by
    unfold x
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  refine ⟨x%m,g,Nat.mod_lt _ hm,?_,Nat.gcd_dvd_left _ _,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
    exact hk
  · rw [Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod,hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

/-- At least M²/T reduced pairs across the steps in [M,2M).
The condition on bad is a cover, so duplicates do no harm. -/
theorem escape {b : Nat} {Bad : Nat × Nat → Prop} (hM : 0 < M)
    (ht : FewDivisors (2*M) T) (hc : Count Bad b) (hs : b*T < M^2) :
    ∃ m r, M ≤ m ∧ m < 2*M ∧ r < m ∧ m.Coprime r ∧ ¬ Bad (m,r) := by
  apply Classical.byContradiction
  intro h
  have cnt : Count (fun i => i < M^2) (b*T) := by
    apply hc.index (fun mr i => M+i/M = mr.1 ∧ mr.1 < 2*M ∧
      ∃ g, g ∣ mr.1 ∧ (g*mr.2)%mr.1 = i%M)
    · intro i hi
      have hh : i/M < M := (Nat.div_lt_iff_lt_mul hM).mpr (by rwa [← Nat.pow_two])
      obtain ⟨r,g,hr,hc,hd,he⟩ := lift_unit (m := M+i/M) (a := i%M) (Nat.add_pos_left hM _)
        (Nat.lt_of_lt_of_le (Nat.mod_lt i hM) (Nat.le_add_right _ _))
      exact ⟨(M+i/M,r),Classical.byContradiction fun hb => h ⟨_,_,Nat.le_add_right _ _,by omega,hr,hc,hb⟩,
        rfl,by dsimp; omega,g,hd,he⟩
    rintro ⟨m,r⟩ _
    by_cases hb : 0 < m ∧ m < 2*M
    · obtain ⟨l,hl,hmem⟩ := ht m hb.1 (by omega)
      refine ⟨l.map (fun g => (g*r)%m + M*(m-M)),by simpa,?_⟩
      rintro i ⟨_,he,_,g,hd,hr⟩
      exact List.mem_map.mpr ⟨g,hmem _ hd,by
        change M+i/M = m at he
        change (g*r)%m = i%M at hr
        rw [hr,show m-M = i/M by rw [← he,Nat.add_sub_cancel_left],Nat.mod_add_div]⟩
    · exact Count.empty fun i hi => by
        obtain ⟨_,he,hh,_⟩ := hi
        exact hb ⟨by change M+i/M = m at he; rw [← he]; exact Nat.add_pos_left hM _,hh⟩
  obtain ⟨l,hl,hm⟩ := cnt
  have hsub : List.range (M^2) ⊆ l := fun {i} hi => hm i (List.mem_range.mp hi)
  have := List.nodup_range.length_le_of_subset hsub
  rw [List.length_range] at this
  omega

def Bad (N : Nat) (mr : Nat × Nat) :=
  ∃ q, Good N q ∧ Reduced mr.1 q ∧ q.a%mr.1 = mr.2

def Extract (N : Nat) :=
  ∀ m, 0 < m → ∀ q, Good N q → Reduced m q →
    ∃ n J, 0 < n ∧ 0 < J ∧ Label m n J q

private theorem extract_on {m : Nat} {q : Quad} (ex : Extract N)
    (hm : 0 < M) (hn : N ≤ M^2*H) (hw : N < M*(W+1))
    (h : M ≤ m) (hq : Good N q) (hr : Reduced m q) :
    ∃ n J, (0 < n ∧ n ≤ H) ∧ (0 < J ∧ J ≤ H^2) ∧ On N W n J (m,q) := by
  have hp := Nat.lt_of_lt_of_le hm h
  obtain ⟨n,J,hnn,hj,hl⟩ := ex m hp q hq hr
  have hs := hl.size hq hp (Nat.le_trans hn (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)))
  have hb : (q.b-q.a)/m ≤ W := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hq.2.2.2.2.1)
      (Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right _ h))
  exact ⟨n,J,⟨hnn,by omega⟩,⟨hj,by omega⟩,hp,hb,hq,hr,hl⟩

/-- All reduced step-edge incidences with step at least M.
The upper bounds on H and W are not needed for this implication. -/
theorem incidences (ex : Extract N) (hm : 0 < M) (hn : N ≤ M^2*H) (hw : N < M*(W+1))
    (ht : FewDivisors (budget H W) T) (hT : 0 < T) :
    Count (fun i : Entry => M ≤ i.1 ∧ Good N i.2 ∧ Reduced i.1 i.2)
      (H^3*T^4 + 10*W*T^8) := by
  apply (count (N := N) ht hT).mono
  exact fun _ h => extract_on ex hm hn hw h.1 h.2.1 h.2.2

private theorem remainder_size {m n J : Nat} {q : Quad} (hn : 0 < n)
    (h : On N W n J (m,q)) (hb : q.b ≤ m^2*H) : J ≤ n*H := by
  have hp : 0 < m := h.pos
  have e := h.balance hn
  have f := h.label.rem
  rw [h.diffs.1,h.diffs.2,h.label.gap] at f
  let x := (coord (m,q)).x
  let y := (coord (m,q)).y
  change 3*(q.a+q.b)*J = n*(4*n^2*m^2+3*y^2) at e
  change (m*x)^2 = (m*y)^2+2*m^2*n*(q.a+q.b+2*m^2*n)+2*m^4*J at f
  have hy : 4*n^2*m^2 + 3*y^2 ≤ 3*x^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hp)
    grind
  have hx : x^2 ≤ (q.a+q.b)*H := by
    have hh : m*x = q.b-q.a := h.diffs.1.symm
    have hx := Nat.mul_le_mul (show m*x ≤ q.a+q.b by omega) (show m*x ≤ m^2*H by omega)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hp)
    grind
  have ha : 0 < q.a := h.good.1
  have := Nat.mul_le_mul_left n (Nat.le_trans hy (Nat.mul_le_mul_left 3 hx))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*(q.a+q.b) by omega)
  grind

/-- Refined bound when the gap divided by twice the squared step
is at most K and the gcd of the two sums is at most G. -/
theorem incidences_gcd {K G : Nat} (ex : Extract N)
    (hm : 0 < M) (hn : N ≤ M^2*H) (hw : N < M*(W+1))
    (ht : FewDivisors (budget H W) T) (hT : 0 < T) :
    Count (fun i : Entry => M ≤ i.1 ∧ Good N i.2 ∧ Reduced i.1 i.2 ∧
        i.2.c+i.2.d ≤ i.2.a+i.2.b+2*i.1^2*K ∧ Nat.gcd (i.2.a+i.2.b) (i.2.c+i.2.d) ≤ G)
      (K*H*G*T^5 + 10*W*T^8) := by
  apply (count_gcd (N := N) (B := K*H) (G := G) ht hT).mono
  rintro ⟨m,q⟩ ⟨h,hq,hr,hk,hg⟩
  obtain ⟨n,J,np,jp,hon⟩ := extract_on ex hm hn hw h hq hr
  have hp : 0 < m := Nat.lt_of_lt_of_le hm h
  have hs : n ≤ K := by
    rw [hon.label.gap] at hk
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hk)
      (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos hp))
  have hb : q.b ≤ m^2*H := Nat.le_trans hq.2.2.2.2.1
    (Nat.le_trans hn (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)))
  exact ⟨hg,n,J,np,jp,Nat.le_trans (remainder_size np.1 hon hb) (Nat.mul_le_mul_right _ hs),hon⟩

theorem choose (ex : Extract N) (hm : 0 < M) (hn : N ≤ M^2*H) (hw : N < M*(W+1))
    (ht : FewDivisors (budget H W) T) (hT : 0 < T)
    (ht' : FewDivisors (2*M) T) (hb : (H^3*T^4+10*W*T^8)*T < M^2) :
    ∃ m r, M ≤ m ∧ m < 2*M ∧ r < m ∧ m.Coprime r ∧ ¬ Bad N (m,r) := by
  obtain ⟨l,hl,hmem⟩ := incidences ex hm hn hw ht hT
  have c : Count (fun mr : Nat × Nat => M ≤ mr.1 ∧ Bad N mr) (H^3*T^4+10*W*T^8) := by
    refine ⟨l.map (fun i => (i.1,i.2.a%i.1)),by simpa,?_⟩
    rintro ⟨m,r⟩ ⟨hm,q,hq,hr,he⟩
    exact List.mem_map.mpr ⟨(m,q),hmem _ ⟨hm,hq,hr⟩,Prod.ext rfl he⟩
  obtain ⟨m,r,mm,mb,hr,hc,hn⟩ := escape hm ht' c hb
  exact ⟨m,r,mm,mb,hr,hc,fun h => hn ⟨mm,h⟩⟩

def limit (N : Nat) := (32*N^4)^3

theorem budget_le (hn : 0 < N) (hh : H ≤ N) (hw : W ≤ N) :
    budget H W ≤ limit N := by
  have h := Nat.pow_le_pow_left hh 4
  have a := Nat.pow_le_pow_left (Nat.mul_le_mul_left 26 h) 3
  have b := Nat.pow_le_pow_left hw 2
  have c := Nat.pow_le_pow_right hn (show 2 ≤ 12 by decide)
  unfold budget limit
  grind

/-- Make both terms small enough to leave some unit class. -/
private theorem room (hn : 0 < N) (ht : 0 < T)
    (hb : 8000*N^3*T^24 < M^8) (hh : M^2*H ≤ 2*N) (hw : M*W ≤ N) :
    (H^3*T^4 + 10*W*T^8)*T < M^2 := by
  have a : 2*H^3*T^5 < M^2 := by
    have h1 := Nat.pow_le_pow_left hh 3
    have h2 := Nat.mul_le_mul_right (T^5) h1
    have h3 := Nat.mul_le_mul_left (N^3) (Nat.pow_le_pow_right ht (show 5 ≤ 24 by decide))
    apply Nat.lt_of_mul_lt_mul_left (a := M^6)
    grind
  have b : 20*W*T^9 < M^2 := by
    have h1 := Nat.pow_lt_pow_left hb (by decide : 3 ≠ 0)
    have h2 := Nat.mul_le_mul_right (T^72) (Nat.pow_le_pow_right hn (show 8 ≤ 9 by decide))
    have h3 : 20*N*T^9 < M^3 := by
      apply Nat.lt_of_not_ge
      intro he
      have h4 := Nat.pow_le_pow_left he 8
      simp only [Nat.mul_pow,← Nat.pow_mul] at h1 h4
      grind
    have := Nat.mul_le_mul_right (T^9) hw
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    grind
  grind

/-- If M is the first integer with M⁸ > 8000 N³ T²⁴ and M² ≤ N,
one of the steps in [M,2M) has a collision-free reduced class. -/
theorem exists_class (ex : Extract N) (hn : 0 < N) (ht : 0 < T)
    (cov : FewDivisors (limit N) T) (hm : 0 < M)
    (hb : 8000*N^3*T^24 < M^8) (hs : M^2 ≤ N) :
    ∃ m r, M ≤ m ∧ m < 2*M ∧ r < m ∧ m.Coprime r ∧ ¬ Bad N (m,r) := by
  let H := N/M^2+1
  let W := N/M
  have h2 : 0 < M^2 := Nat.pow_pos hm
  have hl : N ≤ M^2*H := Nat.le_of_lt (Nat.lt_mul_div_succ N h2)
  have hu : M^2*H ≤ 2*N := by
    unfold H
    rw [Nat.mul_succ]
    have := Nat.mul_div_le N (M^2)
    omega
  have h1 : M ≤ M^2 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 2 by decide)
  have mm : 1 < M := by
    have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8000) (Nat.pow_pos (n := 3) hn))
      (Nat.pow_pos (n := 24) ht)
    by_cases h : M = 1
    · rw [h,Nat.one_pow] at hb; omega
    omega
  have hh : H ≤ N := by
    have := Nat.mul_le_mul_right H (show 2 ≤ M^2 by omega)
    omega
  have ht1 := budget_le hn hh (Nat.div_le_self N M)
  have ht2 : 2*M ≤ limit N := by
    have := Nat.pow_le_pow_right hn (show 1 ≤ 12 by decide)
    rw [Nat.pow_one] at this
    unfold limit
    grind
  exact choose ex hm hl (Nat.lt_mul_div_succ N hm)
    (fun s a b => cov s a (Nat.le_trans b ht1)) ht
    (fun s a b => cov s a (Nat.le_trans b ht2)) (room hn ht hb hu (Nat.mul_div_le N M))

def scale := 4^8*256*8000

/-- Finite optimization. The selected class has a positive least
representative, includes every term through N, and avoids every row. -/
theorem optimal (ex : Extract N) (hn : 0 < N) (ht : 0 < T)
    (cov : FewDivisors (limit N) T) :
    ∃ r m h, 0 < r ∧ r < m ∧ m.Coprime r ∧ ¬ Bad N (m,r) ∧
      (∀ a, a ∈ List.range' r h m ↔ 1 ≤ a ∧ a ≤ N ∧ a%m = r) ∧
      N^5 ≤ scale*T^24*h^8 := by
  let B := 8000*N^3*T^24
  obtain ⟨k,hk,hk'⟩ := Alteration.floor_root 8 (by decide) B
  have hp : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hn)) (Nat.pow_pos ht)
  let M := k+1
  have hm : 1 < M := by
    by_cases h : k = 0
    · rw [h] at hk'
      omega
    unfold M
    omega
  have hi : M^8 ≤ 256*B := by
    have := Nat.pow_le_pow_left (show M ≤ 2*k by unfold M; omega) 8
    rw [Nat.mul_pow] at this
    exact Nat.le_trans this (Nat.mul_le_mul_left _ hk)
  have pick : ∃ m r, M ≤ m ∧ m < 2*M ∧ r < m ∧ r ≤ N ∧ m.Coprime r ∧ ¬ Bad N (m,r) := by
    by_cases h : M^2 ≤ N
    · obtain ⟨m,r,mm,mb,hr,hc,he⟩ := exists_class ex hn ht cov (Nat.succ_pos k) hk' h
      have hh := Nat.mul_le_mul_right M hm
      rw [← Nat.pow_two] at hh
      exact ⟨m,r,mm,mb,hr,by omega,hc,he⟩
    refine ⟨M,1,Nat.le_refl _,by omega,hm,hn,Nat.coprime_one_right _,?_⟩
    rintro ⟨q,hq,hr,_⟩
    obtain ⟨n,j,hp,_,hl⟩ := ex M (Nat.succ_pos k) q hq hr
    have := hl.size (H := 1) hq (Nat.succ_pos k) (by omega)
    omega
  obtain ⟨m,r,mm,mb,hr,rn,hc,he⟩ := pick
  have rm : 0 < r := by
    by_cases h : r = 0
    · rw [h,Nat.coprime_iff_gcd_eq_one,Nat.gcd_zero_right] at hc; omega
    omega
  have mp : 0 < m := by omega
  let h := (N-r)/m+1
  have low : r+m*((N-r)/m) ≤ N := by have := Nat.mul_div_le (N-r) m; omega
  have high : N < r+m*h := by have := Nat.lt_mul_div_succ (N-r) mp; unfold h; omega
  refine ⟨r,m,h,rm,hr,hc,he,?_,?_⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp ha
      have hu := Nat.mul_le_mul_left m (Nat.le_of_lt_succ hi)
      exact ⟨by omega,by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]⟩
    · rintro ⟨_,ha,hm⟩
      have hx := Nat.mod_add_div a m
      rw [hm] at hx
      exact List.mem_range'.mpr ⟨a/m,Nat.lt_of_mul_lt_mul_left
        (show m*(a/m) < m*h by omega),hx.symm⟩
  · have hh := Nat.le_mul_of_pos_right m (show 0 < h from Nat.succ_pos _)
    have hu := Nat.mul_le_mul_right h mb
    have h1 := Nat.pow_le_pow_left (show N ≤ 4*M*h by grind) 8
    rw [Nat.mul_pow,Nat.mul_pow] at h1
    have h2 := Nat.mul_le_mul_right (h^8) (Nat.mul_le_mul_left (4^8) hi)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3) hn)
    unfold B at h2
    unfold scale
    grind

def constant (t : Nat) := scale^t * ((t^t)^(2^t-2)*32^3)^24

set_option exponentiation.threshold 512 in
/-- Clear the divisor bound. The exponent tends to 5/8 as t grows. -/
theorem five_eighths (ex : Extract N) (hn : 0 < N) (t : Nat) (ht : 58 ≤ t) :
    ∃ r m h, 0 < r ∧ r < m ∧ m.Coprime r ∧ ¬ Bad N (m,r) ∧
      (∀ a, a ∈ List.range' r h m ↔ 1 ≤ a ∧ a ≤ N ∧ a%m = r) ∧
      N^(5*t-288) ≤ constant t*h^(8*t) := by
  obtain ⟨T,hT,hsize,hcov⟩ := Alteration.uniform t (by omega) (limit N)
    (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hn)))
  obtain ⟨r,m,h,hr,hm,hc,he,hv,hcnt⟩ := optimal ex hn hT hcov
  refine ⟨r,m,h,hr,hm,hc,he,hv,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := 288) hn)⟩
  rw [← Nat.pow_add,show 288+(5*t-288) = 5*t by omega]
  have h2 := Nat.pow_le_pow_left hcnt t
  rw [← Nat.pow_mul,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul T,Nat.mul_comm 24 t,
      Nat.pow_mul T,← Nat.pow_mul h] at h2
  unfold limit at hsize
  rw [Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_mul N] at hsize
  have h3 := Nat.pow_le_pow_left hsize 24
  rw [Nat.mul_pow,← Nat.pow_mul N] at h3
  have h4 := Nat.mul_le_mul_right (h^(8*t)) (Nat.mul_le_mul_left (scale^t) h3)
  unfold constant
  exact Nat.le_trans h2 (Nat.le_trans h4 (by grind))

end Erdos1206.ProgressionAverage
