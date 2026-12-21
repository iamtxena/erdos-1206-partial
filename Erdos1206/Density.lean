import Erdos1206.Finite

/-!
Positive lower density for sets avoiding a family of divisors. We work
entirely with counts on finite prefixes. A uniform bound on the number
of multiples counted with multiplicity gives a small tail by scaling
disjoint finite blocks to a common prefix. We then impose the finitely
many remaining restrictions one at a time by division.
-/

namespace Erdos1206.Density

open Classical

noncomputable def points (P : Nat → Prop) (N : Nat) :=
  (List.range' 1 N).filter fun n => decide (P n)

theorem mem {P : Nat → Prop} {N n : Nat} :
    n ∈ points P N ↔ 0 < n ∧ n ≤ N ∧ P n := by
  simp only [points,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1,h2⟩,hp⟩; exact ⟨h1,by omega,hp⟩
  · rintro ⟨h1,h2,hp⟩; exact ⟨⟨h1,by omega⟩,hp⟩

theorem nodup (P : Nat → Prop) (N : Nat) : (points P N).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range'

/-- All positive prefixes contain at least a fixed proportion of members. -/
def Dense (P : Nat → Prop) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ N, N ≤ k * (points P N).length

def Free (B : Nat → Prop) (x : Nat) := ∀ b, B b → ¬ b ∣ x

theorem free_dvd {B : Nat → Prop} {x y : Nat} (h : Free B y) (hd : x ∣ y) : Free B x :=
  fun b hb hx => h b hb (Nat.dvd_trans hx hd)

def weight (N : Nat) (l : List Nat) := (l.map fun b => N/b).sum

/-- The covering lists may vary with N and may have repetitions. -/
def Budget (B : Nat → Prop) (C : Nat) :=
  ∀ N, 0 < N → ∃ l, (∀ b, B b → b ≤ N → b ∈ l) ∧ weight N l ≤ C*N

private theorem scale (N r : Nat) (l : List Nat) :
    r * weight N l ≤ weight (r*N) l := by
  induction l with
  | nil => simp [weight]
  | cons b l ih =>
    simp only [weight,List.map_cons,List.sum_cons,Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    by_cases h : b = 0
    · simp [h]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self N b)

private theorem split (N T : Nat) (l : List Nat) :
    weight N (l.filter fun b => b ≤ T) + weight N (l.filter fun b => T < b) =
      weight N l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : b ≤ T
    · simp [weight,h,Nat.not_lt_of_ge h] at ih ⊢
      omega
    · simp [weight,h,Nat.lt_of_not_ge h] at ih ⊢
      omega

/-- A uniform Cauchy criterion in terms of floor sums alone. -/
theorem tail {B : Nat → Prop} {C : Nat} (h : Budget B C) (s : Nat) :
    ∃ T, ∀ N, 0 < N → ∃ l, (∀ b, B b → T < b → b ≤ N → b ∈ l) ∧ s * weight N l ≤ N := by
  apply Classical.byContradiction
  intro hn
  have large (T : Nat) : ∃ M, 0 < M ∧ ∀ l, (∀ b, B b → T < b → b ≤ M → b ∈ l) →
      M ≤ s * weight M l := by
    obtain ⟨M,hm⟩ := Classical.not_forall.mp (fun h => hn ⟨T,h⟩)
    obtain ⟨hp,he⟩ := Classical.not_imp.mp hm
    exact ⟨M,hp,fun l hl => Nat.le_of_not_gt fun hlt => he ⟨l,hl,Nat.le_of_lt hlt⟩⟩
  have many (k : Nat) : ∃ N, 0 < N ∧ ∀ l, (∀ b, B b → b ≤ N → b ∈ l) →
      k*N ≤ s * weight N l := by
    induction k with
    | zero => exact ⟨1,by decide,fun _ _ => by simp⟩
    | succ k ih =>
      obtain ⟨N,hN,hi⟩ := ih
      obtain ⟨M,hM,hm⟩ := large N
      refine ⟨M*N,Nat.mul_pos hM hN,fun l hl => ?_⟩
      let u := l.filter fun b => b ≤ N
      let v := l.filter fun b => N < b
      have h1 := hi u fun b hb hle => List.mem_filter.mpr
        ⟨hl b hb (Nat.le_trans hle (Nat.le_mul_of_pos_left N hM)),decide_eq_true hle⟩
      have h2 := hm v fun b hb hlt hle => List.mem_filter.mpr
        ⟨hl b hb (Nat.le_trans hle (Nat.le_mul_of_pos_right M hN)),decide_eq_true hlt⟩
      have h3 := Nat.mul_le_mul_left M h1
      have h4 := Nat.mul_le_mul_left N h2
      have h5 := Nat.mul_le_mul_left s (scale N M u)
      have h6 := Nat.mul_le_mul_left s (scale M N v)
      rw [Nat.mul_comm N M] at h6
      have h7 : weight (M*N) u + weight (M*N) v = weight (M*N) l := split _ _ _
      rw [← h7]
      grind
  obtain ⟨N,hN,hn'⟩ := many (s*C+1)
  obtain ⟨l,hl,hw⟩ := h N hN
  have := Nat.le_trans (hn' l hl) (Nat.mul_le_mul_left s hw)
  rw [Nat.succ_mul,← Nat.mul_assoc] at this
  omega

def multiples (N : Nat) (l : List Nat) :=
  l.flatMap fun b => (List.range' 1 (N/b)).map fun d => b*d

theorem multiples_length (N : Nat) (l : List Nat) :
    (multiples N l).length = weight N l := by
  simp only [multiples,List.length_flatMap,List.length_map,List.length_range',weight]

theorem mem_multiples {N x b : Nat} {l : List Nat}
    (hx : 0 < x) (hN : x ≤ N) (hb : b ∈ l) (hd : b ∣ x) : x ∈ multiples N l := by
  obtain ⟨d,rfl⟩ := hd
  have hd := Nat.pos_of_mul_pos_left hx
  have hb' := Nat.pos_of_mul_pos_right hx
  have := (Nat.le_div_iff_mul_le hb').mpr (by rw [Nat.mul_comm]; exact hN : d*b ≤ N)
  exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨d,List.mem_range'_1.mpr ⟨hd,by omega⟩,rfl⟩⟩

private theorem tail_dense {B : Nat → Prop} {C L : Nat} (h : Budget B C) (hL : 0 < L) :
    ∃ T, Dense (fun n => Free (fun b => B b ∧ T < b) (L*n)) := by
  obtain ⟨T,ht⟩ := tail h (2*L)
  let P (n : Nat) := Free (fun b => B b ∧ T < b) (L*n)
  refine ⟨T,2,by decide,fun N => ?_⟩
  by_cases hn : N = 0
  · omega
  obtain ⟨l,hl,hw⟩ := ht (L*N) (Nat.mul_pos hL (by omega))
  have hs : List.range' 1 N ⊆ points P N ++ (multiples (L*N) l).map (fun x => x/L) := by
    intro n hn
    obtain ⟨hn,hb⟩ := List.mem_range'_1.mp hn
    apply List.mem_append.mpr
    by_cases hp : P n
    · exact Or.inl (mem.mpr ⟨hn,by omega,hp⟩)
    obtain ⟨b,hb'⟩ := Classical.not_forall.mp hp
    obtain ⟨⟨hb1,hb2⟩,hd⟩ := Classical.not_imp.mp hb'
    have hdiv := Classical.byContradiction hd
    have hpos := Nat.mul_pos hL hn
    have hle := Nat.mul_le_mul_left L (show n ≤ N by omega)
    have hb3 := Nat.le_trans (Nat.le_of_dvd hpos hdiv) hle
    exact Or.inr (List.mem_map.mpr ⟨L*n,mem_multiples hpos hle (hl b hb1 hb2 hb3) hdiv,
      Nat.mul_div_cancel_left _ hL⟩)
  have hc := List.Nodup.length_le_of_subset List.nodup_range' hs
  rw [List.length_range',List.length_append,List.length_map,multiples_length] at hc
  change N ≤ 2*(points P N).length
  have : 2*weight (L*N) l ≤ N := Nat.le_of_mul_le_mul_left (by grind) hL
  omega

-- One extra restriction. At most |P(floor(N/d))| of the survivors
-- can be multiples of d, by dividing those survivors by d.
private theorem one_step {P Q : Nat → Prop} {d : Nat} (hd : 1 < d)
    (div : ∀ x y, x ∣ y → P y → P x)
    (step : ∀ n, P n → Q n ∨ d ∣ n) (N : Nat) :
    (points P N).length ≤ (points Q N).length + (points P (N/d)).length := by
  have hs : points P N ⊆ points Q N ++ (points P (N/d)).map (fun x => d*x) := by
    intro n hn
    obtain ⟨hn,hb,hp⟩ := mem.mp hn
    apply List.mem_append.mpr
    rcases step n hp with h | ⟨x,rfl⟩
    · exact Or.inl (mem.mpr ⟨hn,hb,h⟩)
    · have hle : x ≤ N/d :=
        (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rwa [Nat.mul_comm])
      exact Or.inr (List.mem_map.mpr ⟨x,mem.mpr ⟨Nat.pos_of_mul_pos_left hn,hle,
        div x _ (Nat.dvd_mul_left x d) hp⟩,rfl⟩)
  simpa only [List.length_append,List.length_map] using (nodup P N).length_le_of_subset hs

/-- A divisor-closed dense set stays dense after excluding one modulus.
Iterate the one-step estimate over h prefixes. The error N/d^h is
absorbed by taking h = 2k, where the initial lower bound is N/k. -/
theorem exclude {P Q : Nat → Prop} {d : Nat} (hd : 1 < d)
    (div : ∀ x y, x ∣ y → P y → P x)
    (step : ∀ n, P n → Q n ∨ d ∣ n) (hp : Dense P) : Dense Q := by
  have iter (h N : Nat) :
      2^h * (points P N).length ≤ 2^h * h * (points Q N).length + N := by
    induction h generalizing N with
    | zero =>
      have := List.length_filter_le (fun n => decide (P n)) (List.range' 1 N)
      simpa [points] using this
    | succ h ih =>
      have h1 := Nat.mul_le_mul_left (2^(h+1)) (one_step hd div step N)
      have h2 := Nat.mul_le_mul_left 2 (ih (N/d))
      have hs : points Q (N/d) ⊆ points Q N := fun _ hx =>
        mem.mpr ⟨(mem.mp hx).1,Nat.le_trans (mem.mp hx).2.1 (Nat.div_le_self _ _),(mem.mp hx).2.2⟩
      have h3 := Nat.mul_le_mul_left (2^h*h) ((nodup _ _).length_le_of_subset hs)
      have h4 := Nat.le_trans (Nat.mul_le_mul_right (N/d) hd) (Nat.mul_div_le N d)
      rw [Nat.pow_succ] at h1 ⊢
      grind
  obtain ⟨k,hk,hb⟩ := hp
  let h := 2*k
  have hpow : 2*k ≤ 2^h := Nat.le_trans (Nat.le_succ _) Nat.lt_two_pow_self
  refine ⟨2^h*h,Nat.mul_pos (Nat.pow_pos (by decide)) (by unfold h; omega),fun N => ?_⟩
  have h1 := Nat.mul_le_mul_right (points P N).length hpow
  have h2 := hb N
  rw [Nat.mul_assoc] at h1
  have := iter h N
  omega

private theorem divisor {b L : Nat} (hL : 0 < L) (hb : 0 < b) (hn : ¬ b ∣ L) :
    ∃ d, 1 < d ∧ ∀ n, b ∣ L*n → d ∣ n := by
  let g := Nat.gcd b L
  have hg : g ∣ b := Nat.gcd_dvd_left _ _
  have he : g*(b/g) = b := Nat.mul_div_cancel' hg
  have hp := Nat.pos_of_mul_pos_left (show 0 < g*(b/g) by rw [he]; exact hb)
  have hne : b/g ≠ 1 := by
    intro h
    rw [h,Nat.mul_one] at he
    exact hn (he ▸ (show g ∣ L from Nat.gcd_dvd_right _ _))
  refine ⟨b/g,by omega,fun n h => ?_⟩
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp h
  have hi' : i ∣ g := Nat.dvd_gcd (Nat.dvd_mul_right _ _) hi
  obtain ⟨v,hv⟩ := hi'
  have he' : v*(i*j/g) = j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hi hL)
    rw [← Nat.mul_assoc,← hv,he]
  exact Nat.dvd_trans (show i*j/g ∣ j from ⟨v,by rw [Nat.mul_comm,he']⟩) hj

/-- If L is free, a positive proportion of n have L*n free. -/
theorem free_dense {B : Nat → Prop} {C L : Nat} (h : Budget B C) (hL : 0 < L)
    (hfree : Free B L) (hpos : ∀ b, B b → 0 < b) : Dense (fun n => Free B (L*n)) := by
  obtain ⟨T,hT⟩ := tail_dense h hL
  suffices ∀ t, Dense (fun n => Free (fun b => B b ∧ t < b) (L*n)) →
      Dense (fun n => Free B (L*n)) from this T hT
  intro t
  induction t with
  | zero =>
    have he : (fun b => B b ∧ 0 < b) = B :=
      funext fun b => propext ⟨And.left,fun hb => ⟨hb,hpos b hb⟩⟩
    rw [he]
    exact id
  | succ t ih =>
    intro hp
    apply ih
    by_cases hb : B (t+1)
    · obtain ⟨d,hd,hdiv⟩ := divisor hL (hpos _ hb) (hfree _ hb)
      refine exclude hd (fun _ _ hxy hy => free_dvd hy (Nat.mul_dvd_mul (Nat.dvd_refl _) hxy))
        ?_ hp
      intro n hn
      by_cases h : t+1 ∣ L*n
      · exact Or.inr (hdiv n h)
      left
      rintro b ⟨hb',ht⟩
      rcases Nat.eq_or_lt_of_le ht with he | hlt
      · rwa [← he]
      · exact hn b ⟨hb',hlt⟩
    · have he : (fun b => B b ∧ t < b) = (fun b => B b ∧ t+1 < b) := by
        funext b
        apply propext
        by_cases h : t+1 = b
        · subst b; simp [hb]
        · constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by omega⟩
      rw [he]
      exact hp

/-- Choose a free L maximizing the number of colours on divisors.
Any new colour on a divisor of a free multiple would extend the list. -/
theorem invariant {B : Nat → Prop} (h1 : Free B 1) {m : Nat} {g : Nat → Nat}
    (hg : ∀ i, g i < m) :
    ∃ L, 0 < L ∧ Free B L ∧ ∀ n, 0 < n → Free B (L*n) →
      ∀ d, d ∣ L → ∃ e, e ∣ L ∧ g e = g (d*n) := by
  let attainable (L : Nat) (l : List Nat) := ∀ j ∈ l, ∃ d, d ∣ L ∧ g d = j
  let gaps (r : Nat) := ∃ L, 0 < L ∧ Free B L ∧ ∃ l : List Nat, l.Nodup ∧
    attainable L l ∧ m = l.length + r
  have he : ∃ r, gaps r := ⟨m,1,by decide,h1,[],by simp,by simp [attainable],by simp⟩
  obtain ⟨r,⟨L,hL,hf,l,hl,ha,hr⟩,hmin⟩ := Divisors.least he
  refine ⟨L,hL,hf,fun n hn hfn d hd => ?_⟩
  by_cases hx : g (d*n) ∈ l
  · exact ha _ hx
  let l' := g (d*n) :: l
  have hl' : l'.Nodup := List.nodup_cons.mpr ⟨hx,hl⟩
  have ha' : attainable (L*n) l' := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨d*n,Nat.mul_dvd_mul hd (Nat.dvd_refl _),rfl⟩
    obtain ⟨e,he,rfl⟩ := ha _ hj
    exact ⟨e,Nat.dvd_trans he (Nat.dvd_mul_right _ _),rfl⟩
  have hs : l' ⊆ List.range m := by
    intro j hj
    obtain ⟨e,_,rfl⟩ := ha' _ hj
    exact List.mem_range.mpr (hg e)
  have := hl'.length_le_of_subset hs
  rw [List.length_range] at this
  have hlen : l'.length = l.length + 1 := rfl
  have := hmin (m-l'.length) ⟨L*n,Nat.mul_pos hL hn,hfn,l',hl',ha',by omega⟩
  omega

/-- This version uses only modular additivity, as supplied by compactness. -/
theorem shift {m L n : Nat} {g : Nat → Nat} (hm : 0 < m) (hL : 0 < L) (hn : 0 < n)
    (hg : ∀ i, g i < m)
    (hadd : ∀ x y, 0 < x → 0 < y → g (x*y) = (g x + g y) % m)
    (hinv : ∀ d, d ∣ L → ∃ e, e ∣ L ∧ g e = g (d*n)) :
    ∃ d, d ∣ L ∧ g (d*n) = 0 := by
  have step (k : Nat) : ∃ d, d ∣ L ∧ g (d*n) = ((k+1)*g n) % m := by
    induction k with
    | zero => exact ⟨1,Nat.one_dvd _,by simp [Nat.mod_eq_of_lt (hg n)]⟩
    | succ k ih =>
      obtain ⟨d,hd,hk⟩ := ih
      obtain ⟨e,he,heq⟩ := hinv d hd
      refine ⟨e,he,?_⟩
      rw [hadd e n (Nat.pos_of_dvd_of_pos he hL) hn,heq,hk,Nat.succ_mul (k+1),
        Nat.mod_add_mod]
  obtain ⟨d,hd,hk⟩ := step (m-1)
  rw [Nat.sub_add_cancel hm,Nat.mul_mod_right] at hk
  exact ⟨d,hd,hk⟩

private def quotients (L : Nat) (l : List Nat) :=
  l.flatMap fun x => (List.range' 1 L).map fun d => x/d

private theorem quotients_length (L : Nat) (l : List Nat) :
    (quotients L l).length = l.length*L := by
  induction l with
  | nil => simp [quotients]
  | cons x l ih =>
    simp only [quotients,List.flatMap_cons,List.length_append,List.length_map,List.length_range',
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem transfer {P Q : Nat → Prop} {L : Nat} (hL : 0 < L) (h1 : Q 1)
    (h : ∀ n, 0 < n → P n → ∃ d, d ∣ L ∧ Q (d*n)) (hp : Dense P) : Dense Q := by
  obtain ⟨k,hk,hk'⟩ := hp
  refine ⟨L*(k*L+1),Nat.mul_pos hL (Nat.succ_pos _),fun N => ?_⟩
  by_cases hn : N = 0
  · omega
  have hs : points P (N/L) ⊆ quotients L (points Q N) := by
    intro n hmem
    obtain ⟨hn,hb,hp⟩ := mem.mp hmem
    obtain ⟨d,hd,hq⟩ := h n hn hp
    have hd' := Nat.pos_of_dvd_of_pos hd hL
    have hle := Nat.le_of_dvd hL hd
    have hb' := Nat.le_trans (Nat.mul_le_mul hle hb) (Nat.mul_div_le N L)
    exact List.mem_flatMap.mpr ⟨d*n,mem.mpr ⟨Nat.mul_pos hd' hn,hb',hq⟩,
      List.mem_map.mpr ⟨d,List.mem_range'_1.mpr ⟨hd',by omega⟩,Nat.mul_div_cancel_left _ hd'⟩⟩
  have hc := (nodup _ _).length_le_of_subset hs
  rw [quotients_length] at hc
  have hq := List.length_pos_of_mem (show 1 ∈ points Q N from mem.mpr ⟨by decide,by omega,h1⟩)
  have hu := Nat.le_trans (hk' (N/L)) (Nat.mul_le_mul_left k hc)
  have hu' := Nat.mul_le_mul_left L (show N/L+1 ≤ k*((points Q N).length*L) +
    (points Q N).length by omega)
  have hN := Nat.div_add_mod N L
  have hmod := Nat.mod_lt N hL
  grind

/-- A single dense class works on all prefixes, even with exceptions. -/
theorem zero_dense {B : Nat → Prop} {C m : Nat} {g : Nat → Nat} (hm : 0 < m)
    (hg : ∀ i, g i < m) (hadd : ∀ x y, 0 < x → 0 < y → g (x*y) = (g x + g y) % m)
    (hb : ∀ b, B b → 1 < b) (h : Budget B C) :
    Dense (fun x => Free B x ∧ g x = 0) := by
  have h1 : Free B 1 := fun b h hd => Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) hd) (hb b h)
  obtain ⟨L,hL,hf,hi⟩ := invariant h1 hg
  have hzero : g 1 = 0 := by
    have h1 := hadd 1 1 (by decide) (by decide)
    have h2 := hg 1
    rw [Nat.mul_one] at h1
    by_cases h : g 1 + g 1 < m
    · rw [Nat.mod_eq_of_lt h] at h1
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h1
      omega
  refine transfer hL ⟨h1,hzero⟩ ?_ (free_dense h hL hf (fun b h => Nat.lt_trans (by decide) (hb b h)))
  intro n hn hp
  obtain ⟨d,hd,hg'⟩ := shift hm hL hn hg hadd (hi n hn hp)
  exact ⟨d,hd,free_dvd hp (Nat.mul_dvd_mul hd (Nat.dvd_refl _)),hg'⟩

end Erdos1206.Density
