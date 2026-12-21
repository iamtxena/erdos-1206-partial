import Erdos1206.Blocks
import Erdos1206.Density

/-!
For any set of primes and any prescribed error, a large prime divisor
in the set is usually accompanied by many bounded prime divisors in it.
If the reciprocal sum converges, ignore the tail. Otherwise pack translates
of the sifted set by distinct primes. Only integer floor sums are used.
-/

namespace Erdos1206.Sieve
open Density Blocks Classical

def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem Prime.split {p x y : Nat} (hp : Prime p) (h : p ∣ x*y) : p ∣ x ∨ p ∣ y := by
  obtain ⟨i,j,hi,hj,he⟩ := Nat.dvd_mul.mp h
  rcases hp.2 i (he ▸ Nat.dvd_mul_right _ _) with h1|h1
  · rw [h1,Nat.one_mul] at he
    exact Or.inr (he ▸ hj)
  · exact Or.inl (h1 ▸ hi)

theorem Prime.eq {p q : Nat} (hp : Prime p) (hq : Prime q) (h : p ∣ q) : p = q :=
  (hq.2 p h).resolve_left (by have := hp.1; omega)

/-- Eventually at most 1/s of every prefix. -/
def Small (s : Nat) (P : Nat → Prop) :=
  ∃ T, ∀ N, T ≤ N → s * (points P N).length ≤ N

variable {P A B : Nat → Prop} {s : Nat}

theorem Small.mono (h : Small s A) (he : ∀ x, 0 < x → B x → A x) : Small s B := by
  obtain ⟨T,ht⟩ := h
  refine ⟨T,fun N hN => Nat.le_trans (Nat.mul_le_mul_left _
    ((nodup B N).length_le_of_subset ?_)) (ht N hN)⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := mem.mp hx
  exact mem.mpr ⟨h1,h2,he _ h1 h3⟩

theorem Small.union (h : Small (2*s) A) (h' : Small (2*s) B) :
    Small s (fun x => A x ∨ B x) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨U,hu⟩ := h'
  refine ⟨T+U,fun N hN => ?_⟩
  have hs : points (fun x => A x ∨ B x) N ⊆ points A N ++ points B N := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := mem.mp hx
    exact List.mem_append.mpr (h3.imp (fun ha => mem.mpr ⟨h1,h2,ha⟩) (fun hb => mem.mpr ⟨h1,h2,hb⟩))
  have h1 := Nat.mul_le_mul_left s ((nodup _ _).length_le_of_subset hs)
  rw [List.length_append,Nat.mul_add] at h1
  have h2 := ht N (by omega)
  have h3 := hu N (by omega)
  rw [Nat.mul_assoc] at h2 h3
  omega

theorem Small.empty (he : ∀ x, 0 < x → A x → False) : Small s A := by
  refine ⟨0,fun N _ => ?_⟩
  have hu : points A N ⊆ [] := fun _ hx =>
    False.elim (he _ (mem.mp hx).1 (mem.mp hx).2.2)
  have := (nodup _ _).length_le_of_subset hu
  rw [List.length_nil] at this
  rw [show (points A N).length = 0 by omega,Nat.mul_zero]
  exact Nat.zero_le _

private theorem cells (M : Nat) (l : List Nat) (hd : l.Nodup) :
    Many (fun u : Nat × Nat => u.1 ∈ l ∧ u.2 < M/u.1) (weight M l) := by
  induction l with
  | nil => exact ⟨[],by simp [weight]⟩
  | cons p l ih =>
    obtain ⟨hp,hd⟩ := List.nodup_cons.mp hd
    have hm : Many (fun i => i < M/p) (M/p) :=
      ⟨List.range _,List.nodup_range,by simp,fun _ h => List.mem_range.mp h⟩
    have hv : Many (fun u : Nat × Nat => u.1 = p ∧ u.2 < M/p) (M/p) :=
      hm.map (fun i => (p,i)) (fun _ h => ⟨rfl,h⟩) (by simp)
    apply (combine hv (ih hd) (fun _ hx hy => hp (hx.1 ▸ hy.1))).mono
    · simp [weight]
    rintro u (h|h)
    · exact ⟨List.mem_cons.mpr (Or.inl h.1),by rw [h.1]; exact h.2⟩
    · exact ⟨List.mem_cons_of_mem _ h.1,h.2⟩

private theorem common (l : List Nat) (hp : ∀ p ∈ l, 0 < p) :
    ∃ Q, 0 < Q ∧ ∀ p ∈ l, p ∣ Q := by
  induction l with
  | nil => exact ⟨1,by simp⟩
  | cons p l ih =>
    have h := hp p (.head _)
    obtain ⟨Q,hQ,hq⟩ := ih (fun q h => hp q (List.mem_cons_of_mem _ h))
    refine ⟨p*Q,Nat.mul_pos (by omega) hQ,fun q h => ?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (hq q h) (Nat.dvd_mul_left _ _)

private theorem unpack {i j x y D : Nat} (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ D) (hy' : y ≤ D) (he : i*D+x = j*D+y) : i = j ∧ x = y := by
  have aux {a b : Nat} (hlt : a < b) : a*D+D ≤ b*D := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hlt
  have : i = j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · have := aux h; omega
    · exact h
    · have := aux h; omega
  subst j
  omega

-- Put the translates p*(i*D+x) in [1,M*D], with D a common multiple
-- of the pairwise coprime moduli. Each translate reveals p, then i and x.
private theorem sift {M : Nat} (hM : 0 < M) (l : List Nat) (hd : l.Nodup)
    (hp : ∀ p ∈ l, 0 < p)
    (hcop : ∀ p ∈ l, ∀ q ∈ l, p ≠ q → Nat.gcd p q = 1)
    (hs : 2*s*M ≤ weight M l) :
    Small s (fun x => ∀ p ∈ l, ¬p ∣ x) := by
  obtain ⟨Q,hQ,hq⟩ := common l hp
  refine ⟨Q,fun N hN => ?_⟩
  let D := Q*(N/Q+1)
  have hd1 : N < D := Nat.lt_mul_div_succ N hQ
  have hd2 : D ≤ 2*N := by
    have := Nat.mul_div_le N Q
    unfold D
    rw [Nat.mul_add,Nat.mul_one]
    omega
  let R (x : Nat) := ∀ p ∈ l, ¬p ∣ x
  have hx : Many (fun x => 0 < x ∧ x ≤ N ∧ R x) (points R N).length :=
    ⟨_,nodup _ _,Nat.le_refl _,fun _ h => mem.mp h⟩
  let F (z : (Nat × Nat) × Nat) := z.1.1*(z.1.2*D+z.2)
  have hu : Many (fun t => 0 < t ∧ t ≤ M*D) (weight M l*(points R N).length) := by
    apply (prod (cells M l hd) hx).map F
    · rintro ⟨⟨p,i⟩,x⟩ ⟨⟨hpl,hi⟩,hx,hb,_⟩
      change p ∈ l at hpl
      change i < M/p at hi
      have hp1 := hp p hpl
      have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mp (show i+1 ≤ M/p from hi)
      have := Nat.mul_le_mul_right D h1
      change 0 < p*(i*D+x) ∧ p*(i*D+x) ≤ M*D
      have := Nat.mul_le_mul_left p (show x ≤ D by omega)
      exact ⟨Nat.mul_pos (by omega) (by omega),by grind⟩
    · rintro ⟨⟨p,i⟩,x⟩ ⟨⟨hp',_⟩,hx,hb,_⟩ ⟨⟨q,j⟩,y⟩ ⟨⟨hq',_⟩,hy,hc,hr⟩ he
      change p ∈ l at hp'
      change q ∈ l at hq'
      change p*(i*D+x) = q*(j*D+y) at he
      have hp1 := hp p hp'
      have hdiv : p ∣ q*(j*D+y) := by rw [← he]; exact Nat.dvd_mul_right _ _
      have hpd : p ∣ j*D := Nat.dvd_trans (hq p hp')
        (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
      have heq : p = q := by
        apply Classical.byContradiction
        intro hne
        obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hdiv
        have h1 := Nat.gcd_eq_one_iff.mp (hcop p hp' q hq' hne) a
          (hab ▸ Nat.dvd_mul_right a b) ha
        rw [h1,Nat.one_mul] at hab
        exact hr p hp' ((Nat.dvd_add_iff_right hpd).mpr (hab ▸ hb))
      subst q
      obtain ⟨rfl,rfl⟩ := unpack hx hy (by omega) (by omega)
        (Nat.eq_of_mul_eq_mul_left hp1 he)
      rfl
  have h1 := hu.le_count (Count.interval _)
  have h2 := Nat.mul_le_mul_right (points R N).length hs
  have h3 := Nat.mul_le_mul_left M hd2
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 2 by decide) hM)
  change 2*M*(s*(points R N).length) ≤ 2*M*N
  grind

/-- Necessary for positive lower density. Every family of pairwise
coprime forbidden divisors has a uniform reciprocal budget. -/
theorem forbidden_weight {k M : Nat} (hM : 0 < M) (l : List Nat) (hd : l.Nodup)
    (hp : ∀ p ∈ l, 0 < p) (hcop : ∀ p ∈ l, ∀ q ∈ l, p ≠ q → Nat.gcd p q = 1)
    (hdens : ∀ N, N ≤ k*(points P N).length)
    (hfree : ∀ x, 0 < x → P x → ∀ p ∈ l, ¬p ∣ x) :
    weight M l < 2*(k+1)*M := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨T,ht⟩ := (sift hM l hd hp hcop h).mono (B := P) hfree
  have h1 := ht (T+1) (by omega)
  have h2 := hdens (T+1)
  have : 0 < (points P (T+1)).length := by
    apply Nat.lt_of_not_ge
    intro he
    rw [show (points P (T+1)).length = 0 by omega,Nat.mul_zero] at h2
    omega
  rw [Nat.succ_mul] at h1
  omega

private theorem one (hp : ∀ p, P p → Prime p) (T s : Nat) :
    ∃ K, T ≤ K ∧ Small s (fun n =>
      (∃ p, P p ∧ K < p ∧ p ∣ n) ∧ ¬∃ q, P q ∧ T < q ∧ q ≤ K ∧ q ∣ n) := by
  let B (p : Nat) := P p ∧ T < p
  by_cases hb : Budget B (2*s)
  · obtain ⟨U,hu⟩ := tail hb s
    refine ⟨T+U,by omega,1,fun N hN => ?_⟩
    obtain ⟨l,hl,hw⟩ := hu N hN
    rw [← multiples_length] at hw
    refine Nat.le_trans (Nat.mul_le_mul_left _ ((nodup _ _).length_le_of_subset ?_)) hw
    intro n hn
    obtain ⟨hx,hb,⟨p,hp',hle,hd⟩,_⟩ := mem.mp hn
    exact mem_multiples hx hb (hl p ⟨hp',by omega⟩ (by omega)
      (Nat.le_trans (Nat.le_of_dvd hx hd) hb)) hd
  · unfold Budget at hb
    obtain ⟨M,hm⟩ := Classical.not_forall.mp hb
    obtain ⟨hM,hnot⟩ := Classical.not_imp.mp hm
    have hw : 2*s*M ≤ weight M (points B M) := by
      apply Nat.le_of_not_gt
      intro hlt
      exact hnot ⟨_,fun p hp' hle => mem.mpr
        ⟨by have := (hp p hp'.1).1; omega,hle,hp'⟩,Nat.le_of_lt hlt⟩
    have prime (p : Nat) (h : p ∈ points B M) := hp p (mem.mp h).2.2.1
    have hc (p : Nat) (ha : p ∈ points B M) (q : Nat) (hb : q ∈ points B M)
        (hne : p ≠ q) : Nat.gcd p q = 1 := by
      apply Nat.gcd_eq_one_iff.mpr
      intro d hd hd'
      rcases (prime p ha).2 d hd with h1|rfl
      · exact h1
      · exact False.elim (hne ((prime _ ha).eq (prime _ hb) hd'))
    have hs := sift hM (points B M) (nodup _ _) (fun _ h => (mem.mp h).1) hc hw
    refine ⟨T+M,by omega,hs.mono ?_⟩
    rintro n _ ⟨_,hno⟩ p hpl hd
    obtain ⟨_,hle,hp',ht⟩ := mem.mp hpl
    exact hno ⟨p,hp',ht,by omega,hd⟩

private theorem many (hp : ∀ p, P p → Prime p) (m s : Nat) :
    ∃ K, Small s (fun n =>
      (∃ p, P p ∧ K < p ∧ p ∣ n) ∧ ¬ Many (fun q => P q ∧ q ≤ K ∧ q ∣ n) m) := by
  induction m generalizing s with
  | zero =>
    exact ⟨1,Small.empty (fun _ _ h => h.2 ⟨[],by simp⟩)⟩
  | succ m ih =>
    obtain ⟨T,ht⟩ := ih (2*s)
    obtain ⟨K,hk,hu⟩ := one hp T (2*s)
    refine ⟨K,(ht.union hu).mono ?_⟩
    rintro n _ ⟨⟨p,hp',hlt,hd⟩,hno⟩
    by_cases h : Many (fun q => P q ∧ q ≤ T ∧ q ∣ n) m
    · refine Or.inr ⟨⟨p,hp',hlt,hd⟩,?_⟩
      rintro ⟨q,hq,hlo,hhi,hdiv⟩
      have h1 : Many (fun x => x = q) 1 := ⟨[q],by simp⟩
      apply hno
      apply (combine h h1 (fun _ hx he => by have := hx.2.1; omega)).mono (Nat.le_refl _)
      rintro x (hx|rfl)
      · exact ⟨hx.1,Nat.le_trans hx.2.1 hk,hx.2.2⟩
      · exact ⟨hq,hhi,hdiv⟩
    · exact Or.inl ⟨⟨p,hp',by omega,hd⟩,h⟩

def Supply (g : Nat → Nat) (m K n : Nat) :=
  ∀ p, Prime p → K < p → p ∣ n →
    Many (fun q => Prime q ∧ g q = g p ∧ q ≤ K ∧ q ∣ n) m

/-- Almost all n have at least m distinct small replacements for each
large prime factor, all of the required colour. -/
theorem supply {g : Nat → Nat} {m : Nat} (hg : ∀ x, g x < m) (s : Nat) :
    ∃ K, 0 < K ∧ Small s (fun n => ¬ Supply g m K n) := by
  let bad (j K n : Nat) := ∃ p, Prime p ∧ g p < j ∧ K < p ∧ p ∣ n ∧
    ¬ Many (fun q => Prime q ∧ g q = g p ∧ q ≤ K ∧ q ∣ n) m
  have aux (j s : Nat) : ∃ K, 0 < K ∧ Small s (bad j K) := by
    induction j generalizing s with
    | zero =>
      refine ⟨1,by decide,Small.empty ?_⟩
      rintro n _ ⟨p,_,hlt,_⟩
      omega
    | succ j ih =>
      obtain ⟨T,ht,hu⟩ := ih (2*s)
      obtain ⟨U,hv⟩ := many (P := fun p => Prime p ∧ g p = j) (fun _ h => h.1) m (2*s)
      refine ⟨T+U,by omega,(hu.union hv).mono ?_⟩
      rintro n _ ⟨p,hp,hj,hl,hd,hno⟩
      by_cases h : g p = j
      · right
        refine ⟨⟨p,⟨hp,h⟩,by omega,hd⟩,fun hh => hno (hh.mono (Nat.le_refl _) ?_)⟩
        rintro q ⟨⟨hq,he⟩,hle,hdiv⟩
        exact ⟨hq,he.trans h.symm,by omega,hdiv⟩
      · left
        refine ⟨p,hp,by omega,by omega,hd,fun hh => hno (hh.mono (Nat.le_refl _) ?_)⟩
        rintro q ⟨hq,he,hle,hdiv⟩
        exact ⟨hq,he,by omega,hdiv⟩
  obtain ⟨K,hK,hu⟩ := aux m s
  refine ⟨K,hK,hu.mono ?_⟩
  intro n _ h
  apply Classical.byContradiction
  intro hh
  exact h (fun p hp hlt hd => Classical.byContradiction fun he => hh ⟨p,hp,hg p,hlt,hd,he⟩)

end Erdos1206.Sieve
