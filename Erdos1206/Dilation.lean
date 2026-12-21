import Erdos1206.Rotation
import Erdos1206.SoftCover

/-!
Weight on the multiples of d and primitive collisions after division by d.

For a list D of distinct positive integers write S_d for the mass on
multiples of d and H for the harmonic sum over D. The fourth moment
Σ d³ S_d⁴ is at least (Σ S_d)⁴ / H³. Even restricting to large d S_d
we can find a layer where the relative cost in collisions is small.
All inequalities use integers, with a common denominator L for H.
-/
namespace Erdos1206.Dilation
open Collisions

def mass (V : List Nat) (w : Nat → Nat) (d : Nat) :=
  (V.map fun n => if d ∣ n then w n else 0).sum

def divisors (D : List Nat) (n : Nat) :=
  (D.filter fun d => decide (d ∣ n)).length

def incidence (D V : List Nat) (w : Nat → Nat) :=
  (V.map fun n => divisors D n * w n).sum

def harmonic (L : Nat) (D : List Nat) := (D.map fun d => L/d).sum

def fourth (D V : List Nat) (w : Nat → Nat) :=
  (D.map fun d => d^3 * mass V w d ^ 4).sum

def layer (E : List Quad) (d : Nat) :=
  E.filter fun q => Rotation.gcd q == d

theorem double_count (D V : List Nat) (w : Nat → Nat) :
    incidence D V w = (D.map (mass V w)).sum := by
  induction D with
  | nil =>
    induction V with
    | nil => rfl
    | cons n V ih => simp [incidence,divisors] at ih ⊢; exact ih
  | cons d D ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction V with
    | nil => rfl
    | cons n V ih =>
      have step : divisors (d::D) n = (if d ∣ n then 1 else 0) + divisors D n := by
        by_cases h : d ∣ n <;> simp [divisors,h,Nat.add_comm]
      simp only [incidence,mass,List.map_cons,List.sum_cons,step] at ih ⊢
      split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.zero_mul] <;> omega

private theorem two (a b : Nat) : 2*a*b ≤ a^2+b^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

private def avg (D : List Nat) (L : Nat) (x : Nat → Nat) :=
  (D.map fun d => L/d * x d).sum

private theorem mean_square (D : List Nat) (L : Nat) (x : Nat → Nat) :
    avg D L x ^ 2 ≤ harmonic L D * avg D L (fun d => x d ^ 2) := by
  have aux (a b : Nat) : 2*a*b*avg D L x ≤
      a^2 * harmonic L D + b^2 * avg D L (fun d => x d ^ 2) := by
    induction D with
    | nil => simp [avg,harmonic]
    | cons d D ih =>
      have := Nat.mul_le_mul_left (L/d) (two a (b*x d))
      simp only [avg,harmonic,List.map_cons,List.sum_cons] at ih ⊢
      grind
  by_cases h : 0 < harmonic L D
  · have := aux (avg D L x) (harmonic L D)
    apply Nat.le_of_mul_le_mul_left _ h
    grind
  · have hz : avg D L x = 0 := by
      clear aux
      have hh : harmonic L D = 0 := by omega
      clear h
      induction D with
      | nil => rfl
      | cons d D ih =>
        simp only [harmonic,List.map_cons,List.sum_cons] at hh
        obtain ⟨h1,hD⟩ := Nat.add_eq_zero_iff.mp hh
        have h2 := ih hD
        simp only [avg,List.map_cons,List.sum_cons,h1,Nat.zero_mul,Nat.zero_add] at h2 ⊢
        exact h2
    simp [hz]

/-- Fourth moment on any set of divisors, clearing the denominators of H. -/
theorem amplification (D V : List Nat) (w : Nat → Nat) {L : Nat}
    (hl : 0 < L) (hd : ∀ d ∈ D, d ∣ L) :
    L^3 * incidence D V w ^ 4 ≤ harmonic L D ^ 3 * fourth D V w := by
  let x d := d * mass V w d
  have h1 : avg D L x = L * (D.map (mass V w)).sum := by
    induction D with
    | nil => simp [avg]
    | cons d D ih =>
      have hh := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
      simp only [avg,List.map_cons,List.sum_cons] at hh ⊢
      rw [hh,Nat.mul_add,← Nat.mul_assoc (L/d) d,Nat.div_mul_cancel (hd d (.head _))]
  have h4 : avg D L (fun d => (x d ^ 2)^2) = L * fourth D V w := by
    clear h1
    induction D with
    | nil => simp [avg,fourth]
    | cons d D ih =>
      have hh := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
      simp only [avg,fourth,List.map_cons,List.sum_cons] at hh ⊢
      have he := Nat.div_mul_cancel (hd d (.head _))
      rw [hh,Nat.mul_add]
      congr 1
      rw [show (x d ^ 2)^2 = d * (d^3 * mass V w d ^ 4) by unfold x; grind,
        ← Nat.mul_assoc,he]
  have h2 := Nat.pow_le_pow_left (mean_square D L x) 2
  have h3 := Nat.mul_le_mul_left (harmonic L D ^ 2) (mean_square D L (fun d => x d ^ 2))
  rw [h1,← double_count,Nat.mul_pow (harmonic L D)] at h2
  rw [h4] at h3
  apply Nat.le_of_mul_le_mul_left _ hl
  have := Nat.le_trans h2 h3
  grind

/-- Exact-gcd layers have disjoint costs, even for an edge list
with repetitions. -/
theorem partition_le (D : List Nat) (E : List Quad) (w : Nat → Nat) (nd : D.Nodup) :
    (D.map fun d => Moment.test (layer E d) w).sum ≤ Moment.test E w := by
  induction E with
  | nil =>
    simp [layer,Moment.test]
    induction D with
    | nil => rfl
    | cons d D ih =>
      have := ih (List.nodup_cons.mp nd).2
      simp_all
  | cons q E ih =>
    let a := w q.a * w q.b * w q.c * w q.d
    have aux (F : List Nat) (hf : F.Nodup) :
        (F.map fun d => Moment.test (layer (q::E) d) w).sum =
          (if Rotation.gcd q ∈ F then a else 0) +
            (F.map fun d => Moment.test (layer E d) w).sum := by
      induction F with
      | nil => simp
      | cons d F hi =>
        obtain ⟨hne,hf⟩ := List.nodup_cons.mp hf
        rw [List.map_cons,List.sum_cons,hi hf,List.map_cons,List.sum_cons]
        by_cases he : Rotation.gcd q = d
        · simp [layer,he,hne,Moment.test,a,Nat.add_assoc]
        · simp [layer,he]
          omega
    rw [aux D nd]
    change _ ≤ a + Moment.test E w
    split <;> omega

private theorem choose_layer (D : List Nat) (f g : Nat → Nat) (B C : Nat)
    (hne : D ≠ []) (h : B*(D.map f).sum ≤ C*(D.map g).sum) :
    ∃ d ∈ D, B*f d ≤ C*g d := by
  induction D with
  | nil => contradiction
  | cons d D ih =>
    by_cases h0 : B*f d ≤ C*g d
    · exact ⟨d,.head _,h0⟩
    simp only [List.map_cons,List.sum_cons,Nat.mul_add] at h
    have hn : D ≠ [] := by intro e; subst D; simp at h; omega
    obtain ⟨t,ht,he⟩ := ih hn (by omega)
    exact ⟨t,List.mem_cons_of_mem _ ht,he⟩

private theorem truncate (D V : List Nat) (w : Nat → Nat) (p : Nat) {L : Nat}
    (hd : ∀ d ∈ D, d ∣ L) :
    let F := D.filter (fun d => decide (p < d * mass V w d))
    L * incidence D V w ≤ p * harmonic L D + L * incidence F V w ∧
      harmonic L F ≤ harmonic L D := by
  simp only [double_count]
  induction D with
  | nil => simp [harmonic]
  | cons d D ih =>
    obtain ⟨h1,h2⟩ := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    by_cases h : p < d * mass V w d
    · simp only [List.filter_cons,h,decide_true,ite_true,harmonic,List.map_cons,List.sum_cons,
        Nat.mul_add] at h1 h2 ⊢
      omega
    · have h3 := Nat.mul_le_mul_right (L/d) (Nat.le_of_not_gt h)
      rw [Nat.mul_comm (d * _),← Nat.mul_assoc,Nat.div_mul_cancel (hd d (.head _))] at h3
      simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false,harmonic,
        List.map_cons,List.sum_cons,Nat.mul_add] at h1 h2 ⊢
      exact ⟨by omega, Nat.le_trans h2 (Nat.le_add_left _ _)⟩

/-- If the weighted mean of d S_d is at least twice p, find a
layer above p whose primitive cost, relative to d³ S_d⁴, is at most
16 H³ times the total cost divided by the fourth power of incidence. -/
theorem sparse_layer (D V : List Nat) (E : List Quad) (w : Nat → Nat)
    (p : Nat) {L : Nat} (hl : 0 < L) (nd : D.Nodup) (hd : ∀ d ∈ D, d ∣ L)
    (hi : 0 < incidence D V w) (hp : 2*p*harmonic L D ≤ L*incidence D V w) :
    ∃ d ∈ D, p < d * mass V w d ∧
      L^3 * incidence D V w ^ 4 * Moment.test (layer E d) w ≤
        16 * harmonic L D ^ 3 * Moment.test E w * (d^3 * mass V w d ^ 4) := by
  let F := D.filter (fun d => decide (p < d * mass V w d))
  have hm (d : Nat) (h : d ∈ F) : d ∈ D ∧ p < d * mass V w d := by
    simpa [F] using h
  have hh : incidence D V w ≤ 2 * incidence F V w := by
    have ht : L * incidence D V w ≤ p * harmonic L D + L * incidence F V w :=
      (truncate D V w p hd).1
    apply Nat.le_of_mul_le_mul_left _ hl
    grind
  have hne : F ≠ [] := by
    intro he
    rw [he,double_count []] at hh
    simp at hh
    omega
  have hc : L^3 * incidence D V w ^ 4 ≤ 16 * harmonic L D ^ 3 * fourth F V w := by
    have hx : harmonic L F ≤ harmonic L D := (truncate D V w p hd).2
    have ha := amplification F V w hl (fun d hh => hd d (hm d hh).1)
    have h1 := Nat.mul_le_mul_left (L^3) (Nat.pow_le_pow_left hh 4)
    have h2 := Nat.mul_le_mul_right (fourth F V w) (Nat.pow_le_pow_left hx 3)
    grind
  have hcost := partition_le F E w (List.Nodup.sublist List.filter_sublist nd)
  have ha := Nat.mul_le_mul hc hcost
  rw [Nat.mul_right_comm (16 * _)] at ha
  obtain ⟨d,hd,he⟩ := choose_layer F (fun d => Moment.test (layer E d) w)
    (fun d => d^3 * mass V w d ^ 4) _ _ hne ha
  exact ⟨d,(hm d hd).1,(hm d hd).2,he⟩

def divide (d : Nat) (q : Quad) : Quad := ⟨q.a/d,q.b/d,q.c/d,q.d/d⟩

theorem restore {q : Quad} {d : Nat} (h : Rotation.gcd q = d) :
    Narrow.dil d (divide d q) = q := by
  subst d
  have ab : Rotation.gcd q ∣ Nat.gcd q.a q.b := Nat.gcd_dvd_left _ _
  have cd : Rotation.gcd q ∣ Nat.gcd q.c q.d := Nat.gcd_dvd_right _ _
  simp only [Narrow.dil,divide,
    Nat.mul_div_cancel' (Nat.dvd_trans ab (Nat.gcd_dvd_left _ _)),
    Nat.mul_div_cancel' (Nat.dvd_trans ab (Nat.gcd_dvd_right _ _)),
    Nat.mul_div_cancel' (Nat.dvd_trans cd (Nat.gcd_dvd_left _ _)),
    Nat.mul_div_cancel' (Nat.dvd_trans cd (Nat.gcd_dvd_right _ _))]

/-- At fixed d each ordered collision of gcd d corresponds to a primitive
one at height N/d. -/
theorem dilate_iff {d : Nat} (hd : 0 < d) (N : Nat) (q : Quad) :
    (Good N (Narrow.dil d q) ∧ Rotation.gcd (Narrow.dil d q) = d) ↔
      Good (N/d) q ∧ Rotation.gcd q = 1 := by
  simp only [Good,Narrow.dil,Rotation.gcd,Nat.gcd_mul_left,Nat.mul_pow,← Nat.mul_add]
  constructor
  · rintro ⟨⟨ha,hc,hle,hd',hb,he⟩,hg⟩
    exact ⟨⟨Nat.pos_of_mul_pos_left ha,Nat.lt_of_mul_lt_mul_left hc,
      Nat.le_of_mul_le_mul_left hle hd,Nat.lt_of_mul_lt_mul_left hd',
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hb),
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hd) he⟩,
      Nat.eq_of_mul_eq_mul_left hd (by rw [Nat.mul_one]; exact hg)⟩
  · rintro ⟨⟨ha,hc,hle,hd',hb,he⟩,hg⟩
    exact ⟨⟨Nat.mul_pos hd ha,Nat.mul_lt_mul_of_pos_left hc hd,Nat.mul_le_mul_left _ hle,
      Nat.mul_lt_mul_of_pos_left hd' hd,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hb,
      by rw [he]⟩,by rw [hg,Nat.mul_one]⟩

theorem primitive_layer {d : Nat} (hd : 0 < d) (N : Nat) (E : List Quad)
    (valid : ∀ q ∈ E, Good N q) (complete : ∀ q, Good N q → q ∈ E) (q : Quad) :
    q ∈ (layer E d).map (divide d) ↔ Good (N/d) q ∧ Rotation.gcd q = 1 := by
  rw [← dilate_iff hd]
  constructor
  · intro hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hr,he⟩ := List.mem_filter.mp hr
    rw [restore (eq_of_beq he)]
    exact ⟨valid r hr,eq_of_beq he⟩
  · intro h
    exact List.mem_map.mpr ⟨Narrow.dil d q,List.mem_filter.mpr
      ⟨complete _ h.1,beq_iff_eq.mpr h.2⟩,by simp [divide,Narrow.dil,Nat.mul_div_cancel_left _ hd]⟩

theorem primitive_cost (E : List Quad) (d : Nat) (w : Nat → Nat) :
    Moment.test (layer E d) w =
      Moment.test ((layer E d).map (divide d)) (fun n => w (d*n)) := by
  simp only [Moment.test,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have e := restore (q := q) (d := d) (eq_of_beq (List.mem_filter.mp hq).2)
  change _ = w (Narrow.dil d (divide d q)).a * w (Narrow.dil d (divide d q)).b *
    w (Narrow.dil d (divide d q)).c * w (Narrow.dil d (divide d q)).d
  rw [e]

end Erdos1206.Dilation
