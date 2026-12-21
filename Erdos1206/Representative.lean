import Erdos1206.Sieve

/-!
For a finite colouring whose equality relation is preserved and reflected
by dilation, almost every n has a bounded divisor of colour g(n). Therefore
the identity class has positive lower density inside ANY divisor-closed set
of positive lower density, even if excluded divisors have no finite budget.
-/
namespace Erdos1206.Representative
open Sieve Density Blocks

def Cancels (g : Nat → Nat) :=
  ∀ t x y, 0 < t → 0 < x → 0 < y → (g (t*x) = g (t*y) ↔ g x = g y)

def Closed (P : Nat → Prop) := ∀ n d, 0 < n → P n → d ∣ n → P d

variable {g : Nat → Nat} {n m d K : Nat}

-- A chain of r strict divisions starting at d.
private def Long : Nat → Nat → Prop
  | 0, _ => True
  | r+1, d => ∃ a, a ∣ d ∧ a < d ∧ Long r a

private theorem from_primes (hd : 0 < d) {l : List Nat} (hl : l.Nodup)
    (hp : ∀ p ∈ l, Prime p ∧ p ∣ d) : Long l.length d := by
  induction l generalizing d with
  | nil => exact trivial
  | cons p l ih =>
    obtain ⟨hpl,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hpr,a,rfl⟩ := hp p (.head _)
    have ha := Nat.pos_of_mul_pos_left hd
    refine ⟨a,Nat.dvd_mul_left _ _,by
      have := Nat.mul_lt_mul_of_pos_right hpr.1 ha
      omega,ih ha hl ?_⟩
    intro q hq
    obtain ⟨hqr,hdiv⟩ := hp q (List.mem_cons_of_mem _ hq)
    exact ⟨hqr,(hqr.split hdiv).resolve_left (fun h => hpl ((hqr.eq hpr h) ▸ hq))⟩

theorem factor (h : 1 < d) : ∃ p, Prime p ∧ p ∣ d := by
  obtain ⟨p,⟨hp,hd⟩,hl⟩ := Divisors.least
    (P := fun p => 1 < p ∧ p ∣ d) ⟨d,h,Nat.dvd_refl _⟩
  refine ⟨p,⟨hp,fun q hq => ?_⟩,hd⟩
  have := Nat.pos_of_dvd_of_pos hq (by omega)
  have := Nat.le_of_dvd (by omega) hq
  by_cases he : q = 1
  · exact Or.inl he
  · exact Or.inr (Nat.le_antisymm (by omega) (hl q ⟨by omega,Nat.dvd_trans hq hd⟩))

private theorem from_size (hk : 0 < K) (hs : ∀ p, Prime p → p ∣ d → p ≤ K)
    (he : K^m < d) : Long m d := by
  induction m generalizing d with
  | zero => exact trivial
  | succ m ih =>
    have : 0 < K^(m+1) := Nat.pow_pos hk
    obtain ⟨p,hp,hdiv⟩ := factor (show 1 < d by omega)
    have hle := hs p hp hdiv
    obtain ⟨a,rfl⟩ := hdiv
    have ha := Nat.pos_of_mul_pos_left (show 0 < p*a by omega)
    refine ⟨a,Nat.dvd_mul_left _ _,by
      have := Nat.mul_lt_mul_of_pos_right hp.1 ha
      omega,ih (fun q hq hd => hs q hq (Nat.dvd_trans hd (Nat.dvd_mul_left _ _))) ?_⟩
    apply Nat.lt_of_not_ge
    intro h
    rw [Nat.pow_succ,Nat.mul_comm] at he
    exact Nat.not_lt_of_ge (Nat.mul_le_mul hle h) he

private def Reduced (g : Nat → Nat) (d : Nat) :=
  ∀ a, a ∣ d → g a = g d → d ≤ a

private theorem reduced_dvd (hc : Cancels g) (hd : 0 < d) (hr : Reduced g d)
    {a : Nat} (ha : a ∣ d) : Reduced g a := by
  have hpos := Nat.pos_of_dvd_of_pos ha hd
  obtain ⟨t,ht⟩ := ha
  have he : d = t*a := by rw [ht,Nat.mul_comm]
  have ht' := Nat.pos_of_mul_pos_left (show 0 < a*t by omega)
  intro x hx hxg
  have h1 := (hc t x a ht' (Nat.pos_of_dvd_of_pos hx hpos) hpos).mpr hxg
  rw [← he] at h1
  have h2 := hr (t*x) (by rw [he]; exact Nat.mul_dvd_mul (Nat.dvd_refl t) hx) h1
  rw [he] at h2
  exact Nat.le_of_mul_le_mul_left h2 ht'

private theorem colours (hc : Cancels g) (hd : 0 < d) (hr : Reduced g d) {r : Nat}
    (h : Long r d) : Many (fun j => ∃ x, x ∣ d ∧ g x = j) (r+1) := by
  induction r generalizing d with
  | zero => exact ⟨[g d],by simp,by simp,fun j hj => ⟨d,Nat.dvd_refl _,by simpa using
      (show g d = j from (List.mem_singleton.mp hj).symm)⟩⟩
  | succ r ih =>
    obtain ⟨a,ha,hle,h⟩ := h
    have hu := ih (Nat.pos_of_dvd_of_pos ha hd) (reduced_dvd hc hd hr ha) h
    have hv : Many (fun j => j = g d) 1 := ⟨[g d],by simp⟩
    have hdis : ∀ j, (∃ x, x ∣ a ∧ g x = j) → j = g d → False := by
      rintro _ ⟨x,hx,rfl⟩ he
      have := hr x (Nat.dvd_trans hx ha) he
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ha hd) hx
      omega
    apply (combine hu hv hdis).mono (Nat.le_refl _)
    rintro j (⟨x,hx,rfl⟩|rfl)
    · exact ⟨x,Nat.dvd_trans hx ha,rfl⟩
    · exact ⟨d,Nat.dvd_refl _,rfl⟩

/-- A least divisor carrying g(n) cannot admit m strict divisions.
A large prime in it could therefore be replaced by an unused small one. -/
theorem bounded (hg : ∀ x, g x < m) (hc : Cancels g) (hk : 0 < K)
    (hn : 0 < n) (hs : Supply g m K n) : ∃ d, d ∣ n ∧ d ≤ K^m ∧ g d = g n := by
  obtain ⟨d,⟨hd,hc'⟩,hmin⟩ := Divisors.least (P := fun d => d ∣ n ∧ g d = g n)
    ⟨n,Nat.dvd_refl _,rfl⟩
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have hr : Reduced g d :=
    fun a ha he => hmin a ⟨Nat.dvd_trans ha hd,he.trans hc'⟩
  have short {r : Nat} (h : Long r d) : r < m := by
    apply (colours hc hp hr h).le_count
    exact ⟨List.range m,by simp,by rintro _ ⟨x,_,rfl⟩; exact List.mem_range.mpr (hg x)⟩
  refine ⟨d,hd,Nat.le_of_not_gt (fun h => Nat.lt_irrefl _ (short (from_size hk ?_ h))),hc'⟩
  intro p hpr hdiv
  apply Nat.le_of_not_gt
  intro hlt
  obtain ⟨l,hl,hsize,hsmall⟩ := hs p hpr hlt (Nat.dvd_trans hdiv hd)
  apply Nat.not_lt_of_ge hsize
  apply short
  apply from_primes hp hl
  intro q hq
  obtain ⟨hqr,hcol,hle,hqn⟩ := hsmall q hq
  refine ⟨hqr,?_⟩
  obtain ⟨u,hu⟩ := hd
  rw [hu] at hqn
  rcases hqr.split hqn with hq'|hqu
  · exact hq'
  obtain ⟨a,he⟩ := hdiv
  have ha := Nat.pos_of_mul_pos_left (show 0 < p*a by omega)
  have hcol' : g (a*q) = g n := by
    rw [(hc a q p ha (by have := hqr.1; omega) (by omega)).mpr hcol,Nat.mul_comm,← he,hc']
  have h1 : a*q ∣ n := by
    obtain ⟨v,hv⟩ := hqu
    exact ⟨p*v,by rw [hu,he,hv]; grind⟩
  have := hmin (a*q) ⟨h1,hcol'⟩
  have := Nat.mul_lt_mul_of_pos_left (show q < p by omega) ha
  rw [Nat.mul_comm p a] at he
  omega

/-- Uniform in the prefix once g is fixed. No independence of prime
colours or distribution hypotheses are required. -/
theorem almost_all (hg : ∀ x, g x < m) (hc : Cancels g) (s : Nat) :
    ∃ L, 0 < L ∧ Small s (fun n => ¬ ∃ d, d ∣ n ∧ d ≤ L ∧ g d = g n) := by
  obtain ⟨K,hK,hs⟩ := supply hg s
  exact ⟨K^m,Nat.pow_pos hK,hs.mono (fun _ hn h hu => h (bounded hg hc hK hn hu))⟩

private def stretch (L : Nat) (l : List Nat) :=
  l.flatMap fun x => (List.range' 1 L).map fun d => d*x

private theorem stretch_size (L : Nat) (l : List Nat) :
    (stretch L l).length = l.length*L := by
  induction l with
  | nil => simp [stretch]
  | cons x l ih => simp only [stretch,List.flatMap_cons,List.length_append,List.length_map,
      List.length_range',List.length_cons,Nat.succ_mul] at ih ⊢; omega

/-- Within every dense divisor-closed set, the colour of 1 is dense. -/
theorem dense {P : Nat → Prop} (hg : ∀ x, g x < m) (hc : Cancels g)
    (hp : Dense P) (hd : Closed P) : Dense (fun n => P n ∧ g n = g 1) := by
  obtain ⟨k,hk,hb⟩ := hp
  obtain ⟨L,hl,T,ht⟩ := almost_all hg hc (2*k)
  let bad (n : Nat) := ¬ ∃ d, d ∣ n ∧ d ≤ L ∧ g d = g n
  let R (n : Nat) := P n ∧ g n = g 1
  refine ⟨T+2*k*L,by have := Nat.mul_pos hk hl; grind,fun N => ?_⟩
  by_cases hn : N = 0
  · omega
  have hn' := hb N
  have hpos : 0 < (points P N).length := by
    apply Nat.lt_of_not_ge
    intro he
    rw [show (points P N).length = 0 by omega,Nat.mul_zero] at hn'
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hpos
  have h1 : R 1 := ⟨hd x 1 (mem.mp hx).1 (mem.mp hx).2.2 (Nat.one_dvd _),rfl⟩
  have hcnt := List.length_pos_of_mem (show 1 ∈ points R N from mem.mpr ⟨by decide,by omega,h1⟩)
  change N ≤ (T+2*k*L)*(points R N).length
  by_cases hN : T ≤ N
  · have hs : points P N ⊆ points bad N ++ stretch L (points R N) := by
      intro n h
      obtain ⟨hn,hb,hp⟩ := mem.mp h
      apply List.mem_append.mpr
      by_cases h : bad n
      · exact Or.inl (mem.mpr ⟨hn,hb,h⟩)
      right
      obtain ⟨d,hdiv,hle,he⟩ := Classical.byContradiction h
      have hd' := Nat.pos_of_dvd_of_pos hdiv hn
      obtain ⟨u,rfl⟩ := hdiv
      have hu := Nat.pos_of_mul_pos_left hn
      have hdu := Nat.dvd_mul_left u d
      have hmem : u ∈ points R N := mem.mpr ⟨hu,Nat.le_trans (Nat.le_of_dvd hn hdu) hb,
        hd _ _ hn hp hdu,(hc d u 1 hd' hu (by decide)).mp (by rw [Nat.mul_one,← he])⟩
      exact List.mem_flatMap.mpr ⟨u,hmem,List.mem_map.mpr
        ⟨d,List.mem_range'_1.mpr ⟨hd',by omega⟩,rfl⟩⟩
    have hu := (nodup _ _).length_le_of_subset hs
    rw [List.length_append,stretch_size] at hu
    have h2 := Nat.mul_le_mul_left k hu
    have h3 : 2*k*(points bad N).length ≤ N := ht N hN
    grind
  · have := Nat.le_mul_of_pos_right (T+2*k*L) hcnt
    omega

end Erdos1206.Representative
