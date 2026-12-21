import Erdos1206.Group

/-!
Test individual numbers by the cancelling colourings v_p modulo j.
A positive integer is in the identity class of every cancelling colouring
with at most m colours precisely when it is a j-th power for every
1 ≤ j ≤ m. This replaces the sufficient factorial exponent by an exact test.
-/
namespace Erdos1206.Powers
open Sieve Representative Group Classical
variable {p x y j m : Nat}

noncomputable def val (p n : Nat) : Nat :=
  if h : 1 < p ∧ 0 < n then choose (Divisors.extract p h.1 n h.2) else 0

theorem split (hp : Prime p) (hx : 0 < x) :
    ∃ a, x = p^(val p x)*a ∧ 0 < a ∧ ¬ p ∣ a := by
  rw [val,dite_eq_left (And.intro hp.1 hx)]
  exact choose_spec (Divisors.extract _ hp.1 _ hx)

private theorem compare {a b i t : Nat} (hp : Prime p) (ha : ¬ p ∣ a)
    (he : p^i*a = p^t*b) : t ≤ i := by
  apply Nat.le_of_not_gt
  intro hi
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ t from hi)
  rw [hk,Nat.pow_add,Nat.pow_succ] at he
  have hh : a = p*(p^k*b) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := i) (show 0 < p by have := hp.1; omega))
    rw [he]
    grind
  exact ha ⟨_,hh⟩

theorem add (hp : Prime p) (hx : 0 < x) (hy : 0 < y) :
    val p (x*y) = val p x + val p y := by
  obtain ⟨a,ha,_,hna⟩ := split hp hx
  obtain ⟨b,hb,_,hnb⟩ := split hp hy
  obtain ⟨c,hc,_,hnc⟩ := split hp (Nat.mul_pos hx hy)
  have he : p^(val p (x*y))*c = p^(val p x+val p y)*(a*b) := by
    rw [← hc,Nat.pow_add]
    conv => lhs; rw [ha,hb]
    grind
  exact Nat.le_antisymm (compare hp (fun h => (hp.split h).elim hna hnb) he.symm)
    (compare hp hnc he)

theorem pos_iff (hp : Prime p) (hx : 0 < x) : 0 < val p x ↔ p ∣ x := by
  obtain ⟨a,ha,_,hna⟩ := split hp hx
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show val p x ≠ 0 by omega)
    rw [ha,hi,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  · intro h
    apply Nat.lt_of_not_ge
    intro he
    rw [show val p x = 0 by omega,Nat.pow_zero,Nat.one_mul] at ha
    exact hna (ha ▸ h)

theorem cancels (hp : Prime p) (j : Nat) : Cancels (fun x => val p x % j) := by
  intro t x y ht hx hy
  dsimp only
  rw [add hp ht hx,add hp ht hy]
  constructor
  · intro h
    have h' : ((val p t : Int) + val p x) % j = ((val p t : Int) + val p y) % j := by
      exact_mod_cast h
    exact_mod_cast (Int.emod_add_cancel_left.mp h')
  · intro h
    rw [Nat.add_mod,Nat.add_mod (val p t) (val p y),h]

-- Extract the entire p-part. The residual cofactor has the same
-- valuations at all other primes, by cancellation of this power.
theorem power (hx : 0 < x) (h : ∀ p, Prime p → j ∣ val p x) :
    ∃ a, 0 < a ∧ x = a^j := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h1 : x = 1
    · exact ⟨1,by decide,by simp [h1]⟩
    obtain ⟨p,hp,hpx⟩ := factor (show 1 < x by omega)
    obtain ⟨a,ha,ha',hna⟩ := split hp hx
    have hax : a < x := by
      have := Nat.le_of_dvd hx (show a ∣ x from ⟨p^(val p x),by rw [Nat.mul_comm]; exact ha⟩)
      have : a ≠ x := fun he => hna (he ▸ hpx)
      omega
    obtain ⟨b,hb,hb'⟩ := ih a hax ha' (by
      intro q hq
      by_cases he : q = p
      · subst q
        rw [show val p a = 0 by have := mt (pos_iff hp ha').mp hna; omega]
        exact Nat.dvd_zero _
      have hnd (e : Nat) : ¬ q ∣ p^e := by
        induction e with
        | zero =>
          rw [Nat.pow_zero]
          exact fun hd => by have := Nat.le_of_dvd Nat.zero_lt_one hd; have := hq.1; omega
        | succ e ih =>
          rw [Nat.pow_succ]
          exact fun hd => (hq.split hd).elim ih (fun h => he (hq.eq hp h))
      have hpos : 0 < p^(val p x) := Nat.pow_pos (by have := hp.1; omega)
      have hz := mt (pos_iff hq hpos).mp (hnd _)
      have hd := h q hq
      rw [ha,add hq hpos ha',show val q (p^(val p x)) = 0 by omega,Nat.zero_add] at hd
      exact hd)
    obtain ⟨e,he⟩ := h p hp
    refine ⟨p^e*b,Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hb,?_⟩
    rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm e j,← he,← hb']
    exact ha

/-- Least common multiple of 1 through m. -/
def exponent : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (exponent n) (n+1)

theorem exponent_pos (m : Nat) : 0 < exponent m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.lcm_pos ih (Nat.succ_pos m)

theorem divides (hj : 0 < j) (hm : j ≤ m) : j ∣ exponent m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [exponent]
    by_cases h : j = m+1
    · rw [h]; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem minimal (h : ∀ j, 0 < j → j ≤ m → j ∣ x) : exponent m ∣ x := by
  induction m with
  | zero => exact Nat.one_dvd _
  | succ m ih =>
    exact Nat.lcm_dvd (ih (fun j hj hle => h j hj (by omega))) (h _ (by omega) (by omega))

def Universal (m x : Nat) := ∃ a, 0 < a ∧ x = a^(exponent m)

theorem of_val (hx : 0 < x)
    (h : ∀ p, Prime p → ∀ j, 0 < j → j ≤ m → val p x % j = 0) : Universal m x :=
  power hx (fun p hp => minimal (fun j hj hle => Nat.dvd_of_mod_eq_zero (h p hp j hj hle)))

theorem identity {g : Nat → Nat} (hg : ∀ i, g i < m) (hc : Cancels g)
    (h : Universal m x) : g x = g 1 := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨e,he,hle,hp⟩ := Group.period hg hc ha
  exact Group.pow_dvd_class hc ha hp (divides he hle)


-- Integer telescope. First separate 2 to save a quarter of M.
private theorem telescope (M n : Nat) (hn : 0 < n) :
    M/((n+1)*(n+1)) + M/(n+1) ≤ M/n := by
  apply (Nat.le_div_iff_mul_le hn).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1 by omega)
  have he := Nat.div_mul_le_self M (n+1)
  have hu := Nat.div_mul_le_self M ((n+1)*(n+1))
  have hs := Nat.mul_le_mul_right (n+1) (Nat.le_succ n)
  have h1 := Nat.mul_le_mul_left (M/((n+1)*(n+1))) hs
  have h2 := Nat.mul_le_mul_right n he
  grind

/-- An upper bound for the reciprocal sum of any distinct squares above 1,
expressed by counting multiples with their multiplicities. -/
theorem square_weight (M : Nat) (l : List Nat) (hl : l.Nodup) (h : ∀ a ∈ l, 1 < a) :
    4*(l.map fun a => M/(a*a)).sum ≤ 3*M := by
  have aux (n : Nat) (u : List Nat) (hu : u.Nodup) (hb : ∀ a ∈ u, 1 < a ∧ a ≤ n+2) :
      4*(u.map fun a => M/(a*a)).sum + 4*(M/(n+2)) ≤ 3*M := by
    induction n generalizing u with
    | zero =>
      have : u = [] ∨ u = [2] := by
        cases u with
        | nil => exact Or.inl rfl
        | cons a l =>
          have := hb a (.head _)
          have he : a = 2 := by omega
          subst a
          have ht : l = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro b h
            have := hb b (List.mem_cons_of_mem _ h)
            exact (List.nodup_cons.mp hu).1 ((show b = 2 by omega) ▸ h)
          exact Or.inr (by rw [ht])
      rcases this with rfl|rfl <;> simp <;> omega
    | succ n ih =>
      have ht := telescope M (n+2) (by omega)
      rw [show n+2+1 = n+3 by omega] at ht
      rw [show n+1+2 = n+3 by omega]
      by_cases he : n+3 ∈ u
      · obtain ⟨l,s,rfl⟩ := List.mem_iff_append.mp he
        obtain ⟨hl,hs,hdis⟩ := List.nodup_append.mp hu
        obtain ⟨hne,hs⟩ := List.nodup_cons.mp hs
        have hn : (l++s).Nodup := List.nodup_append.mpr
          ⟨hl,hs,fun a ha b hb => hdis _ ha b (List.mem_cons_of_mem _ hb)⟩
        have hi := ih _ hn (by
          intro a ha
          rcases List.mem_append.mp ha with ha|ha
          · have := hb a (List.mem_append.mpr (Or.inl ha))
            have := hdis a ha _ (.head _)
            omega
          · have := hb a (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ha)))
            have : a ≠ n+3 := fun e => hne (e ▸ ha)
            omega)
        simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at hi ⊢
        omega
      · have := ih u hu (by
          intro a ha
          have := hb a ha
          have : a ≠ n+3 := fun e => he (e ▸ ha)
          omega)
        have := Nat.zero_le (M/((n+3)*(n+3)))
        omega
  have bound (u : List Nat) (a : Nat) (ha : a ∈ u) : a ≤ u.sum := by
    obtain ⟨v,t,rfl⟩ := List.mem_iff_append.mp ha
    rw [List.sum_append,List.sum_cons]
    omega
  have := aux l.sum l hl (fun a ha => ⟨h a ha,by have := bound l a ha; omega⟩)
  omega
end Erdos1206.Powers
