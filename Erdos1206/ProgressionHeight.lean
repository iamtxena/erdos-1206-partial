import Erdos1206.ProgressionTail

/-!
Count all reduced steps at once, using the height and second label to
bound the number of angular bins. If J ≤ 2K² then the bins after the
first can be encoded by a positive integer ≤ 40√(NK) and four divisors.
This applies without any bound on the step or on the gcd of the bases.
-/

namespace Erdos1206.ProgressionHeight
open ProgressionRays ProgressionCount ProgressionAverage Collisions

variable {N W K T V n J g p q C L R d z : Nat} {i : Entry}

/-- Exact version of the height bound including its positive correction. -/
theorem height_id (h : On N W n J i) (hn : 0 < n) :
    3*n*(coord i).x^2 + 4*n^3*i.1^2 = 3*(i.2.c+i.2.d)*(J+2*n^2) := by
  have he := h.label.rem
  rw [h.diffs.1,h.diffs.2] at he
  have he' : (coord i).x^2 = (coord i).y^2 + 2*n*(i.2.c+i.2.d) + 2*i.1^2*J := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) h.pos)
    grind
  have hh := h.balance hn
  rw [he',h.label.gap]
  grind

theorem height (h : On N W n J i) (hn : 0 < n) :
    n*(coord i).x^2 ≤ 2*N*(J+2*n^2) := by
  have := height_id h hn
  have hg := h.good
  unfold Good at hg
  have := Nat.mul_le_mul_right (J+2*n^2) (show i.2.c+i.2.d ≤ 2*N by omega)
  grind

/-- Only the factor n(q/p)² of the height enters the code length. -/
theorem ratio (hj : 0 < J) (hq : g*q = J) (hp : g*p = J+2*n^2)
    (hk : J ≤ 2*K^2) : n*q^2 ≤ K*p^2 := by
  have hqp : q ≤ p := Nat.le_of_mul_le_mul_left (by omega : g*q ≤ g*p)
    (Nat.pos_of_mul_pos_right (show 0 < g*q by omega))
  have h1 : n^2*q ≤ K^2*p := by
    have := Nat.mul_le_mul_right q (show 2*n^2 ≤ g*p by omega)
    have := Nat.mul_le_mul_right p hk
    rw [← hq] at *
    grind
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have := Nat.mul_le_mul h1 (Nat.pow_le_pow_left hqp 3)
  grind

/-- Write 2n = d z with d | pq. Then D ≤ d² and p−q is
recoverable as a divisor of z², irrespective of how d splits over p,q. -/
theorem factor (hn : 0 < n) (hg : 0 < g) (hq : g*q = J)
    (hp : g*p = J+2*n^2) (cop : p.Coprime q)
    (hc : C = 2*g*(p^2+p*q+q^2)) :
    ∃ d z, d ∣ p*q ∧ d*z = 2*n ∧ p-q ∣ z^2 ∧ Nat.gcd (p*q) C ≤ d^2 := by
  have cp : p.Coprime (p^2+p*q+q^2) := by
    rw [show p^2+p*q+q^2 = q^2+p*(p+q) by grind,
      Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_right]
    exact (cop.pow_right 2).gcd_eq_one
  have cq : q.Coprime (p^2+p*q+q^2) := by
    rw [show p^2+p*q+q^2 = p^2+q*(p+q) by grind,
      Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_right]
    exact (cop.symm.pow_right 2).gcd_eq_one
  let D := Nat.gcd (p*q) C
  have dp : D ∣ p*q := Nat.gcd_dvd_left _ _
  have dg : D ∣ 2*g := ((cp.mul_left cq).coprime_dvd_left dp).dvd_of_dvd_mul_right
    (by rw [← hc]; exact Nat.gcd_dvd_right _ _)
  have le : q ≤ p := Nat.le_of_mul_le_mul_left (by omega : g*q ≤ g*p) hg
  have e : 2*g*(p-q) = (2*n)*(2*n) := by
    have : g*(p-q) = 2*n^2 := by rw [Nat.mul_sub,hp,hq]; omega
    grind
  let d := Nat.gcd (2*n) (p*q)
  have pd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨z,hz⟩ := (show d ∣ 2*n from Nat.gcd_dvd_left _ _)
  have dv : d ∣ p*q := Nat.gcd_dvd_right _ _
  refine ⟨d,z,dv,hz.symm,?_,?_⟩
  · have co : (p*q).Coprime (p-q) := by
      apply Nat.Coprime.mul_left
      · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_sub_right le]; exact cop
      · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_sub_self_right le]; exact cop.symm
    apply ((co.coprime_dvd_left dv).symm.pow_right 2).dvd_of_dvd_mul_left
    rw [← Nat.mul_pow,← hz,Nat.pow_two,← e]
    exact Nat.dvd_mul_left _ _
  · obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp (show D ∣ (2*n)*(2*n) by
      rw [← e]; exact Nat.dvd_trans dg (Nat.dvd_mul_right _ _))
    apply Nat.le_of_dvd (Nat.pow_pos pd)
    change D ∣ d^2
    rw [← hab,Nat.pow_two]
    rw [← hab] at dp
    exact Nat.mul_dvd_mul (Nat.dvd_gcd ha (Nat.dvd_trans (Nat.dvd_mul_right _ _) dp))
      (Nat.dvd_gcd hb (Nat.dvd_trans (Nat.dvd_mul_left _ _) dp))

private theorem root_bounds (x : Nat) :
    (Nat.sqrt x)^2 ≤ x ∧ x < (Nat.sqrt x+1)^2 := by
  rw [Nat.pow_two,Nat.pow_two]
  exact ⟨Nat.sqrt_le _,Nat.lt_succ_sqrt _⟩

private theorem angular_scale (hn : 0 < n) (hp : g*p = J+2*n^2)
    (hc : C = 2*g*(p^2+p*q+q^2)) :
    ∃ L, 0 < L ∧ 3*p*L^2 ≤ C ∧ g*p ≤ 8*L^2 := by
  let L := Nat.sqrt (g*p/2)
  obtain ⟨lo,hi⟩ := root_bounds (g*p/2)
  change L^2 ≤ g*p/2 at lo
  change g*p/2 < (L+1)^2 at hi
  have pl : 0 < L := by
    by_cases h : L = 0
    · have := Nat.pow_pos (n := 2) hn
      rw [h] at hi
      omega
    omega
  have := Nat.pow_le_pow_left (show L+1 ≤ 2*L by omega) 2
  rw [Nat.mul_pow] at this
  refine ⟨L,pl,?_,by omega⟩
  have := Nat.mul_le_mul_right p (show 2*L^2 ≤ g*p by omega)
  grind

/-- Spacing at the scale 1 + floor(V/(z a)). -/
private theorem spacing {D a : Nat} (hn : 0 < n) (ha : 0 < a) (hz : d*z = 2*n)
    (hd : D ≤ d^2) (hv : 1536*N*K ≤ V^2) (hr : V ≤ z*a*R)
    (hw : n*W^2 ≤ 2*N*(g*p)) (hl : g*p ≤ 8*L^2)
    (hk : n*a^2 ≤ K*p^2) :
    4*(6*D)*W^2 ≤ (R*L*p)^2 := by
  have hz' : 0 < z := Nat.pos_of_mul_pos_left (show 0 < d*z by omega)
  have h1 := Nat.mul_le_mul_right (W^2) hd
  have h2 := Nat.mul_le_mul_left (n*a^2) hw
  have h3 := Nat.mul_le_mul_left (2*N) (Nat.mul_le_mul hk hl)
  have h4 := Nat.mul_le_mul_right (L^2*p^2) (Nat.le_trans hv (Nat.pow_le_pow_left hr 2))
  have h5 : 96*(n*W^2)*(n*a^2) ≤ (z*a)^2*(R*L*p)^2 := by
    clear h1
    grind
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) (Nat.mul_pos hz' ha))
  have h6 := Nat.mul_le_mul_left ((z*a)^2) h1
  have h7 : (z*a)^2 * (d^2 * W^2) = 4*(n*W^2)*(n*a^2) := by
    rw [show (z*a)^2 * (d^2 * W^2) = (d*z)^2*a^2*W^2 by grind,hz]
    grind
  grind

private abbrev Slot := (Nat × Nat) × Nat

/-- The extra angular bins can encode a different positive integer a
in place of q, provided h = p-q and a leave only B choices for q. -/
def Readable (F : Nat → Nat → Nat → Prop) (B : Nat) :=
  ∀ h a, Count (F h a) B

private def decode (v z a h q d : Nat) : Slot :=
  let n := d*z/2
  ((n,2*n^2/h*q),v/(z*a))

private def Extra (F : Nat → Nat → Nat → Prop) (M V : Nat) (s : Slot) :=
  ∃ v z a h q d, (0 < v ∧ v ≤ V) ∧ (z ∣ v ∧ z^2 ≤ M) ∧ a ∣ v ∧ h ∣ z^2 ∧
    F h a q ∧ (0 < q ∧ (q+h)*q ≤ M) ∧ d ∣ (q+h)*q ∧ s = decode v z a h q d

variable {F : Nat → Nat → Nat → Prop} {B : Nat}

private theorem extra_count {M : Nat} (hv : V ≤ M) (ht : FewDivisors M T)
    (read : Readable F B) : Count (Extra F M V) (V*B*T^4) := by
  rw [show V*B*T^4 = V*(T*(T*(T*(B*T)))) by grind]
  apply (Count.interval V).index (fun v s => ∃ z a h q d, (z ∣ v ∧ z^2 ≤ M) ∧
    a ∣ v ∧ h ∣ z^2 ∧ F h a q ∧ (0 < q ∧ (q+h)*q ≤ M) ∧ d ∣ (q+h)*q ∧
    s = decode v z a h q d)
  · rintro s ⟨v,z,a,h,q,d,hv,hz⟩
    exact ⟨v,hv,z,a,h,q,d,hz⟩
  intro v hv'
  have tv := ht v hv'.1 (Nat.le_trans hv'.2 hv)
  apply tv.index (fun z s => z^2 ≤ M ∧ ∃ a h q d, a ∣ v ∧ h ∣ z^2 ∧ F h a q ∧
    (0 < q ∧ (q+h)*q ≤ M) ∧ d ∣ (q+h)*q ∧ s = decode v z a h q d)
  · rintro s ⟨_,z,a,h,q,d,hz,hh⟩
    exact ⟨z,hz.1,hz.2,a,h,q,d,hh⟩
  intro z hz
  have zp := Nat.pos_of_dvd_of_pos hz hv'.1
  by_cases zle : z^2 ≤ M
  case neg => exact Count.empty fun _ e => zle e.2.1
  apply tv.index (fun a s => ∃ h q d, h ∣ z^2 ∧ F h a q ∧ (0 < q ∧ (q+h)*q ≤ M) ∧
    d ∣ (q+h)*q ∧ s = decode v z a h q d)
  · rintro s ⟨_,_,a,h,q,d,ha,hh⟩
    exact ⟨a,ha,h,q,d,hh⟩
  intro a _
  apply (ht _ (Nat.pow_pos zp) zle).index (fun h s => ∃ q d, F h a q ∧
    (0 < q ∧ (q+h)*q ≤ M) ∧ d ∣ (q+h)*q ∧ s = decode v z a h q d)
  · rintro s ⟨_,h,q,d,hh,hd⟩
    exact ⟨h,hh,q,d,hd⟩
  intro h _
  apply (read h a).index (fun q s => (0 < q ∧ (q+h)*q ≤ M) ∧
    ∃ d, d ∣ (q+h)*q ∧ s = decode v z a h q d)
  · rintro s ⟨_,q,d,hq,hl,hd⟩
    exact ⟨q,hq,hl,d,hd⟩
  intro q _
  by_cases hle : 0 < q ∧ (q+h)*q ≤ M
  case neg => exact Count.empty fun _ e => hle e.2.1
  obtain ⟨l,hl,hm⟩ := ht _ (Nat.mul_pos (Nat.add_pos_left hle.1 h) hle.1) hle.2
  refine ⟨l.map (decode v z a h q),by simpa,fun s hs => ?_⟩
  obtain ⟨d,hd,he⟩ := hs.2.2
  exact List.mem_map.mpr ⟨d,hm d hd,he.symm⟩

/-- At the full step, O(1+√(N/n³)) bins per polar class suffice. -/
theorem full_bins (hn : 0 < n) (hg : 0 < g) (hq : g*q = J)
    (hp : g*p = J+2*n^2) (cop : p.Coprime q) (hc : C = 2*g*(p^2+p*q+q^2))
    (hw : n*W^2 ≤ 2*N*(g*p)) (hl : g*p ≤ 8*L^2)
    (hb : 1536*N ≤ n^3*R^2) (hd : g ∣ 2*n) :
    4*(6*Nat.gcd (p*q) C)*W^2 ≤ (R*L*p)^2 := by
  obtain ⟨k,hk⟩ := hd
  have kp := Nat.pos_of_mul_pos_left (show 0 < g*k by omega)
  have he : p = q+n*k := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_add,hq,Nat.mul_left_comm g n k,← hk,hp]
    grind
  have np : n ≤ p := by have := Nat.le_mul_of_pos_right n kp; omega
  have co : (p*q).Coprime n := by
    have le : q ≤ p := by omega
    have cn : n ∣ p-q := ⟨k,by omega⟩
    apply Nat.Coprime.coprime_dvd_right cn
    apply Nat.Coprime.mul_left
    · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_sub_right le]; exact cop
    · rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_sub_self_right le]; exact cop.symm
  obtain ⟨d,z,dv,hz,_,dd⟩ := factor hn hg hq hp cop hc
  have d2 : d ∣ 2 := (co.coprime_dvd_left dv).dvd_of_dvd_mul_right ⟨z,hz.symm⟩
  have d4 : Nat.gcd (p*q) C ≤ 4 := Nat.le_trans dd
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by decide : 0 < 2) d2) 2)
  have h1 := Nat.mul_le_mul_right (W^2) d4
  have h2 := Nat.mul_le_mul_left (2*N) hl
  have h3 := Nat.mul_le_mul_right (L^2) hb
  have h4 := Nat.mul_le_mul_left (n*L^2*R^2) (Nat.pow_le_pow_left np 2)
  apply Nat.le_of_mul_le_mul_left _ hn
  have := Nat.mul_le_mul_left n h1
  grind

/-- At sufficiently large n, a small common factor puts the entire
conic in a single angular bin per polar class. -/
theorem one_bin (hn : 0 < n) (hg : 0 < g) (hq : g*q = J)
    (hp : g*p = J+2*n^2) (cop : p.Coprime q) (hc : C = 2*g*(p^2+p*q+q^2))
    (hw : n*W^2 ≤ 2*N*(g*p)) (hl : g*p ≤ 8*L^2)
    (hb : 1536*N ≤ n^3) (hd : g ∣ 2*n) :
    4*(6*Nat.gcd (p*q) C)*W^2 ≤ (1*L*p)^2 := by
  exact full_bins hn hg hq hp cop hc hw hl (by simpa using hb) hd

def Fits (N K n J : Nat) :=
  n*J^2 ≤ K*(J+2*n^2)^2 ∨ (1536*N ≤ n^3 ∧ Nat.gcd (J+2*n^2) J ∣ 2*n)

/-- Either there is one bin per polar class or the code length is
controlled by n(a/p)². The choice of encoding may depend on the label. -/
def Coded (F : Nat → Nat → Nat → Prop) (N K n J : Nat) :=
  (∀ g p q, 0 < g → g*q = J → g*p = J+2*n^2 →
    ∃ a, 0 < a ∧ F (p-q) a q ∧ n*a^2 ≤ K*p^2) ∨
    (1536*N ≤ n^3 ∧ Nat.gcd (J+2*n^2) J ∣ 2*n)

private theorem prepare (hN : 0 < N) (ht : FewDivisors (limit N) T)
    (hn : 0 < n) (hn' : n ≤ N) (hj : 0 < J) (hj' : J ≤ N^2) :
    ∃ p q W L, let g := Nat.gcd (J+2*n^2) J
               let C := 2*g*(p^2+p*q+q^2)
               0 < g ∧ g*p = J+2*n^2 ∧ g*q = J ∧ Nat.Coprime p q ∧ 0 < q ∧ q < p ∧
               n*W^2 ≤ 2*N*(g*p) ∧ g*p ≤ 8*L^2 ∧
               ∀ R, 0 < R → 4*(6*Nat.gcd (p*q) C)*W^2 ≤ (R*L*p)^2 →
                 Count (On N N n J) (T^4*R) := by
  let g := Nat.gcd (J+2*n^2) J
  let p := (J+2*n^2)/g
  let q := J/g
  let C := 2*g*(p^2+p*q+q^2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hj
  have hp : g*p = J+2*n^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hq : g*q = J := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : p.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  have qp := Nat.pos_of_mul_pos_left (show 0 < g*q by omega)
  have le : q < p := Nat.lt_of_mul_lt_mul_left
    (show g*q < g*p by have := Nat.pow_pos (n := 2) hn; omega)
  have hc : g*C = 8*n^4+12*J*n^2+6*J^2 := by
    rw [show g*C = 2*((g*p)^2+(g*p)*(g*q)+(g*q)^2) by unfold C; grind,hp,hq]
    grind
  have ht' : FewDivisors (budget N N) T :=
    fun a ha hb => ht a ha (Nat.le_trans hb (budget_le hN (Nat.le_refl _) (Nat.le_refl _)))
  obtain ⟨t1,t2⟩ := covers ht' hn' hj hj' hg hq hp hc
  obtain ⟨L,hl,hL,lg⟩ := angular_scale (C := C) hn hp rfl
  let W := Nat.sqrt (2*N*(g*p)/n)
  have hw : n*W^2 ≤ 2*N*(g*p) :=
    Nat.le_trans (Nat.mul_le_mul_left n (root_bounds _).1) (Nat.mul_div_le _ _)
  have adjust (i : Entry) (h : On N N n J i) : On N W n J i := by
    have hh := height h hn
    rw [← hp] at hh
    have hh' := (Nat.le_div_iff_mul_le hn).mpr (by rwa [Nat.mul_comm] : (coord i).x^2*n ≤ 2*N*(g*p))
    have hx : (coord i).x^2 < (W+1)^2 := Nat.lt_of_le_of_lt hh' (root_bounds _).2
    exact ⟨h.pos,Nat.le_of_not_gt fun e => Nat.not_lt_of_ge
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt e) 2) hx,h.good,h.red,h.label⟩
  exact ⟨p,q,W,L,hg,hp,hq,cop,qp,le,hw,lg,fun _ hr bound =>
    (joint hn hj hg hq hp hc cop t1 t2 hl hL hr bound).mono adjust⟩

/-- Ignoring both q/p and the exact gcd gives O(1+√(N/n)) bins.
In contrast to one_bin, the step can be any reduced step. -/
theorem by_first (hN : 0 < N) (ht : FewDivisors (limit N) T)
    (hn : 0 < n) (hj : 0 < J) (hr : 0 < R) (hR : 384*N ≤ n*R^2) :
    Count (On N N n J) (T^4*R) := by
  by_cases ex : ∃ i, On N N n J i
  case neg => exact Count.empty fun i hi => ex ⟨i,hi⟩
  obtain ⟨i,hi⟩ := ex
  have := hi.label.size hi.good hi.pos (Nat.le_mul_of_pos_left N (Nat.pow_pos (n := 2) hi.pos))
  let g := Nat.gcd (J+2*n^2) J
  obtain ⟨p,q,W,L,hg,hp,hq,cop,qp,le,hw,lg,slots⟩ := prepare hN ht hn (by omega) hj (by omega)
  let C := 2*g*(p^2+p*q+q^2)
  have bound : Nat.gcd (p*q) C ≤ p^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.lt_trans qp le) qp)
      (Nat.gcd_dvd_left _ _)) (Nat.mul_le_mul_left _ (Nat.le_of_lt le))
  apply slots R hr
  apply Nat.le_of_mul_le_mul_left _ hn
  have h1 := Nat.mul_le_mul_left (n*W^2) bound
  have h2 := Nat.mul_le_mul_right (p^2) (Nat.le_trans hw (Nat.mul_le_mul_left _ lg))
  have h3 := Nat.mul_le_mul_right (L^2*p^2) hR
  change n * (4*(6*Nat.gcd (p*q) C)*W^2) ≤ _
  grind

/-- The extra factor n² in the bin threshold comes from p ≥ n,
which requires the small gcd bound. -/
theorem by_first_full (hN : 0 < N) (ht : FewDivisors (limit N) T)
    (hn : 0 < n) (hj : 0 < J) (hr : 0 < R) (hR : 1536*N ≤ n^3*R^2)
    (hd : Nat.gcd (J+2*n^2) J ∣ 2*n) : Count (On N N n J) (T^4*R) := by
  by_cases ex : ∃ i, On N N n J i
  case neg => exact Count.empty fun i hi => ex ⟨i,hi⟩
  obtain ⟨i,hi⟩ := ex
  have := hi.label.size hi.good hi.pos (Nat.le_mul_of_pos_left N (Nat.pow_pos (n := 2) hi.pos))
  obtain ⟨p,q,W,L,hg,hp,hq,cop,_,_,hw,lg,slots⟩ := prepare hN ht hn (by omega) hj (by omega)
  exact slots R hr (full_bins hn hg hq hp cop rfl hw lg hR hd)

private theorem slots (hN : 0 < N) (ht : FewDivisors (limit N) T)
    (hv : 1536*N*K ≤ V^2) (hn : 0 < n) (hn' : n ≤ N)
    (hj : 0 < J) (hj' : J ≤ N^2) (hk : Coded F N K n J) :
    ∃ R, Count (On N N n J) (T^4*R) ∧
      ∀ r, r < R → r = 0 ∨ Extra F (limit N) V ((n,J),r) := by
  let g := Nat.gcd (J+2*n^2) J
  obtain ⟨p,q,W,L,hg,hp,hq,cop,qp,le,hw,lg,bins⟩ := prepare hN ht hn hn' hj hj'
  let C := 2*g*(p^2+p*q+q^2)
  obtain ⟨d,z,dv,hz,hdiv,hd⟩ := factor (C := C) hn hg hq hp cop rfl
  have zp := Nat.pos_of_mul_pos_left (show 0 < d*z by omega)
  rcases hk with hk|⟨hb,hd'⟩
  case inr =>
    have bound := one_bin hn hg hq hp cop (C := C) rfl hw lg hb hd'
    exact ⟨1,bins 1 (by decide) bound,
      fun r hr => Or.inl (by omega)⟩
  obtain ⟨a,ap,ha,hk'⟩ := hk g p q hg hq hp
  let R := V/(z*a)+1
  have hR : V ≤ z*a*R := Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos zp ap))
  have bound := spacing hn ap hz hd hv hR hw lg hk'
  refine ⟨R,bins R (Nat.succ_pos _) bound,?_⟩
  intro r hr
  by_cases h : r = 0
  · exact Or.inl h
  have hle : z*a*r ≤ V := Nat.le_trans (Nat.mul_le_mul_left (z*a) (Nat.le_of_lt_succ hr))
    (Nat.mul_div_le _ _)
  have h4 : 4*N^4 ≤ limit N := by
    have := Nat.pow_le_pow_right hN (show 4 ≤ 12 by decide)
    unfold limit
    grind
  have zz : z^2 ≤ limit N := by
    have dp := Nat.pos_of_mul_pos_right (show 0 < d*z by omega)
    have h1 := Nat.pow_le_pow_left (show z ≤ 2*N by have := Nat.le_mul_of_pos_left z dp; omega) 2
    have h2 := Nat.pow_le_pow_right hN (show 2 ≤ 4 by decide)
    rw [Nat.mul_pow] at h1
    omega
  have pq : p*q ≤ limit N := by
    have h1 : p ≤ 3*N^2 := by
      have := Nat.pow_le_pow_left hn' 2
      have := Nat.le_mul_of_pos_left p hg
      omega
    have h2 : q ≤ N^2 := by have := Nat.le_mul_of_pos_left q hg; omega
    have := Nat.mul_le_mul h1 h2
    grind
  have qh := Nat.add_sub_cancel' (Nat.le_of_lt le)
  refine Or.inr ⟨z*a*r,z,a,p-q,q,d,⟨Nat.mul_pos (Nat.mul_pos zp ap) (Nat.pos_of_ne_zero h),hle⟩,
    ⟨⟨a*r,by grind⟩,zz⟩,⟨z*r,by grind⟩,hdiv,ha,⟨qp,by rwa [qh]⟩,by rwa [qh],?_⟩
  have e : 2*n^2/(p-q) = g := by
    have hh : 2*n^2 = (p-q)*g := by rw [Nat.mul_comm (p-q),Nat.mul_sub,hp,hq]; omega
    rw [hh,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt le)]
  simp only [decode,hz,Nat.mul_div_cancel_left _ (by decide : 0 < 2),e,show g*q = J from hq,
    Nat.mul_div_cancel_left _ (Nat.mul_pos zp ap)]

/-- Count a family satisfying either condition in Coded. No step
cutoff. The bound V can be taken to be the ceiling of √(1536 N K). -/
theorem coded_count {A : Nat} {P : Nat × Nat → Prop} (hN : 0 < N)
    (ht : FewDivisors (limit N) T) (hT : 0 < T)
    (hv : 1536*N*K ≤ V^2) (hv' : V ≤ limit N) (test : Count P A) (read : Readable F B) :
    Count (fun i => ∃ n J, 0 < n ∧ 0 < J ∧ P (n,J) ∧ Coded F N K n J ∧
        On N N n J i) (A*T^4 + V*B*T^8) := by
  have start : Count (fun s : Slot => P s.1 ∧ s.2 = 0) A :=
    test.pull Prod.fst (fun _ hx => hx.1)
      (fun _ h _ k e => Prod.ext e (h.2.trans k.2.symm))
  rw [show A*T^4 + V*B*T^8 = (A + V*B*T^4)*T^4 by grind]
  apply (start.union (extra_count hv' ht read)).blocks (Nat.pow_pos hT)
    (fun nj i => 0 < nj.1 ∧ 0 < nj.2 ∧ P nj ∧ Coded F N K nj.1 nj.2 ∧
      On N N nj.1 nj.2 i)
  · rintro i ⟨n,j,h⟩
    exact ⟨(n,j),h⟩
  rintro ⟨n,j⟩
  by_cases h : 0 < n ∧ 0 < j ∧ P (n,j) ∧ Coded F N K n j ∧ ∃ i, On N N n j i
  · obtain ⟨hn,hj,hp,hk,i,hi⟩ := h
    have := hi.label.size hi.good hi.pos (Nat.le_mul_of_pos_left N (Nat.pow_pos (n := 2) hi.pos))
    obtain ⟨R,hr,hb⟩ := slots hN ht hv hn (by omega) hj (by omega) hk
    exact ⟨R,hr.mono (fun _ hx => hx.2.2.2.2),fun r hh =>
      (hb r hh).imp_left fun a => ⟨hp,a⟩⟩
  · exact ⟨0,Count.empty fun i hx => h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,i,hx.2.2.2.2⟩,
      fun _ hr => by omega⟩

/-- The original choice a = q. -/
theorem count {A : Nat} {P : Nat × Nat → Prop} (hN : 0 < N)
    (ht : FewDivisors (limit N) T) (hT : 0 < T)
    (hv : 1536*N*K ≤ V^2) (hv' : V ≤ limit N) (test : Count P A) :
    Count (fun i => ∃ n J, 0 < n ∧ 0 < J ∧ P (n,J) ∧ Fits N K n J ∧
        On N N n J i) (A*T^4 + V*T^8) := by
  have read : Readable (fun _ a q => q = a) 1 :=
    fun _ _ => Count.single fun _ h _ k => h.trans k.symm
  have bound := coded_count hN ht hT hv hv' test read
  rw [Nat.mul_one] at bound
  apply bound.mono
  rintro i ⟨n,J,hn,hj,hp,hk,hi⟩
  refine ⟨n,J,hn,hj,hp,hk.imp_left ?_,hi⟩
  intro hk g p q hg hq hgp
  refine ⟨q,Nat.pos_of_mul_pos_left (show 0 < g*q by omega),rfl,?_⟩
  rw [← hgp,← hq] at hk
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hg)
  grind

theorem on_of_label {m : Nat} {w : Quad} (hm : 0 < m)
    (hw : Good N w) (red : Reduced m w) (hl : Label m n J w) :
    On N N n J (m,w) :=
  ⟨hm,Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.sub_le _ _) hw.2.2.2.2.1),hw,red,hl⟩

/-- Arbitrary label sets across all reduced steps. The extra cost
before divisor factors is O(√(NA)) for A permitted labels. -/
theorem any_labels {A : Nat} {P : Nat × Nat → Prop} (hN : 0 < N)
    (ht : FewDivisors (limit N) T) (hT : 0 < T) (ha : 0 < A)
    (hv : 1536*N*A ≤ V^2) (hv' : V ≤ limit N) (test : Count P A) :
    Count (fun i : Entry => 0 < i.1 ∧ Good N i.2 ∧ Reduced i.1 i.2 ∧
      ∃ n J, 0 < n ∧ 0 < J ∧ P (n,J) ∧ Label i.1 n J i.2)
      ((2*A+V)*T^4 + V*T^8) := by
  let R := V/A+1
  have vr : V ≤ A*R := Nat.le_of_lt (Nat.lt_mul_div_succ _ ha)
  have big : Count (fun i => ∃ n J, A ≤ n ∧ 0 < J ∧ P (n,J) ∧ On N N n J i)
      (A*(T^4*R)) := by
    apply test.index (fun z i => A ≤ z.1 ∧ 0 < z.2 ∧ On N N z.1 z.2 i)
    · rintro i ⟨n,J,hn,hj,hp,h⟩
      exact ⟨(n,J),hp,hn,hj,h⟩
    rintro ⟨n,J⟩ _
    by_cases cond : A ≤ n ∧ 0 < J
    case neg => exact Count.empty fun _ h => cond ⟨h.2.1,h.2.2.1⟩
    have hr : 384*N ≤ n*R^2 := by
      apply Nat.le_of_mul_le_mul_left _ ha
      have := Nat.le_trans hv (Nat.pow_le_pow_left vr 2)
      have := Nat.mul_le_mul_right (A*R^2) cond.1
      grind
    exact (by_first hN ht (Nat.lt_of_lt_of_le ha cond.1) cond.2 (Nat.succ_pos _) hr).mono
      (fun _ h => h.2.2.2)
  have both := (count hN ht hT hv hv' test).union big
  apply (both.le ?_).mono
  · rintro i ⟨hm,hw,red,n,J,hn,hj,hp,h⟩
    rcases Nat.le_total n A with le|le
    · exact Or.inl ⟨n,J,hn,hj,hp,Or.inl (Nat.mul_le_mul le
        (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)),on_of_label hm hw red h⟩
    exact Or.inr ⟨n,J,le,hj,hp,on_of_label hm hw red h⟩
  · have ar : A*R ≤ V+A := by
      unfold R
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    have := Nat.mul_le_mul_right (T^4) ar
    grind

/-- A bound on J alone controls the extra bins at the fourth-root scale. -/
theorem second {A : Nat} {P : Nat × Nat → Prop} (hN : 0 < N)
    (ht : FewDivisors (limit N) T) (hT : 0 < T)
    (hv : 1536*N*K ≤ V^2) (hv' : V ≤ limit N) (test : Count P A) :
    Count (fun i : Entry => 0 < i.1 ∧ Good N i.2 ∧ Reduced i.1 i.2 ∧
      ∃ n J, 0 < n ∧ 0 < J ∧ P (n,J) ∧ J ≤ 2*K^2 ∧ Label i.1 n J i.2)
      (A*T^4 + V*T^8) := by
  apply (count hN ht hT hv hv' test).mono
  rintro i ⟨hm,hw,red,n,J,hn,hj,hp,hk,hl⟩
  exact ⟨n,J,hn,hj,hp,Or.inl (ratio hj (Nat.one_mul _) (Nat.one_mul _) hk),on_of_label hm hw red hl⟩

/-- All short-label incidences, counting even multiple steps per row.
The two terms have sizes R and √N R^(1/4) up to divisor factors. -/
theorem lcm_count (hN : 0 < N) (ht : FewDivisors (limit N) T) (hT : 0 < T)
    (hr : R ≤ 2*K^2) (hr' : R ≤ limit N)
    (hv : 1536*N*K ≤ V^2) (hv' : V ≤ limit N) :
    Count (fun i : Entry => 0 < i.1 ∧ Good N i.2 ∧ Reduced i.1 i.2 ∧
      ∃ n J, 0 < n ∧ 0 < J ∧ Nat.lcm n J ≤ R ∧ Label i.1 n J i.2)
      (R*T^6 + V*T^8) := by
  rw [show R*T^6 = R*(T*T)*T^4 by grind]
  have hs := ProgressionTail.labels (R := R) (T := T)
    (fun a ha hb => ht a ha (Nat.le_trans hb hr'))
  apply (second hN ht hT hv hv' hs).mono
  rintro i ⟨hm,hw,red,n,J,hn,hj,hle,hl⟩
  have hJ := Nat.le_of_dvd (Nat.lcm_pos hn hj) (Nat.dvd_lcm_right n J)
  exact ⟨hm,hw,red,n,J,hn,hj,⟨hn,hj,hle⟩,by omega,hl⟩

end Erdos1206.ProgressionHeight
