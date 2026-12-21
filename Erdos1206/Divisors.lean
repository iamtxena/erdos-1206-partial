/-!
Elementary divisor estimate in a form useful for counting. For each
positive t, all divisors of n > 0 fit on a list of length D satisfying
D^t ≤ C(t) n. The constant only pays for primes below 2^t.
-/
namespace Erdos1206.Divisors

theorem least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := h
      exact ih m hm hp
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt fun hlt => h ⟨m, hlt, hm⟩⟩

theorem extract (p : Nat) (hp : 1 < p) (n : Nat) (hn : 0 < n) :
    ∃ e q : Nat, n = p^e * q ∧ 0 < q ∧ ¬ p ∣ q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨m, he⟩ := h
      have hm : 0 < m := Nat.pos_of_mul_pos_left (he ▸ hn : 0 < p*m)
      have hmn : m < n := by
        have := Nat.mul_lt_mul_of_pos_right hp hm
        omega
      obtain ⟨e, q, heq, hq, hd⟩ := ih m hmn hm
      exact ⟨e+1, q, by rw [he, heq, Nat.pow_succ]; grind, hq, hd⟩
    · exact ⟨0, n, by simp, hn, h⟩

private theorem dvd_power {p : Nat} (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (e : Nat) {d : Nat} (hd : d ∣ p^e) : ∃ i, i ≤ e ∧ p^i = d := by
  induction e generalizing d with
  | zero =>
    rw [Nat.pow_zero] at hd
    exact ⟨0, by omega, (Nat.dvd_antisymm hd (Nat.one_dvd _)).symm⟩
  | succ e ih =>
    rw [Nat.pow_succ, Nat.dvd_mul] at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := hd
    obtain ⟨i,hi,rfl⟩ := ih ha
    rcases hp b hb with rfl | rfl
    · exact ⟨i, by omega, by simp⟩
    · exact ⟨i+1, by omega, Nat.pow_succ _ _⟩

-- Group e into blocks of t. This bounds the price of a single small prime.
private theorem small_factor (t p e : Nat) (ht : 0 < t) (hp : 1 < p) :
    (e+1)^t ≤ t^t * p^e := by
  have he : e + 1 ≤ t * 2^(e/t) := by
    have := Nat.mul_le_mul_left t (Nat.lt_two_pow_self : e/t + 1 ≤ 2^(e/t))
    rw [Nat.mul_succ] at this
    have := Nat.div_add_mod e t
    have := Nat.mod_lt e ht
    omega
  have h := Nat.pow_le_pow_left he t
  rw [Nat.mul_pow, ← Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e t))
    (Nat.pow_le_pow_left hp e)))

private theorem large_factor (t p e : Nat) (hp : 2^t ≤ p) :
    (e+1)^t ≤ p^e := by
  have h := Nat.pow_le_pow_left (Nat.lt_two_pow_self : e + 1 ≤ 2^e) t
  rw [← Nat.pow_mul, Nat.mul_comm e, Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.pow_le_pow_left hp e)

private theorem charge (t b p e : Nat) (ht : 0 < t) (hp : 1 < p) (hb : b ≤ p) :
    (e+1)^t * (t^t)^(2^t-(p+1)) ≤ (t^t)^(2^t-b) * p^e := by
  by_cases h : 2^t ≤ p
  · exact Nat.le_trans (Nat.mul_le_mul (large_factor t p e h)
      (Nat.pow_le_pow_right (Nat.pow_pos ht) (show 2^t-(p+1) ≤ 2^t-b by omega)))
      (Nat.le_of_eq (Nat.mul_comm _ _))
  have h1 := Nat.mul_le_mul_right ((t^t)^(2^t-(p+1))) (small_factor t p e ht hp)
  have h2 := Nat.mul_le_mul_right (p^e) (Nat.pow_le_pow_right (Nat.pow_pos (n := t) ht)
    (show (2^t-(p+1))+1 ≤ 2^t-b by omega))
  rw [Nat.pow_succ] at h2
  exact Nat.le_trans h1 (by rw [Nat.mul_comm _ ((t^t)^(2^t-(p+1))), ← Nat.mul_assoc]; exact h2)

private def combine (p e : Nat) (l : List Nat) :=
  (List.range (e+1)).flatMap fun i => l.map fun a => p^i*a

private theorem combine_length (p e : Nat) (l : List Nat) :
    (combine p e l).length = (e+1)*l.length := by
  suffices ∀ s : List Nat, (s.flatMap fun i => l.map fun a => p^i*a).length =
      s.length*l.length by simpa [combine] using this (List.range (e+1))
  intro s
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul, ih]; omega

private theorem cover_aux (t : Nat) (ht : 0 < t) (n : Nat) (hn : 0 < n)
    (b : Nat) (hb : ∀ d, 1 < d → d ∣ n → b ≤ d) :
    ∃ l : List Nat, l.length^t ≤ (t^t)^(2^t-b)*n ∧ ∀ d, d ∣ n → d ∈ l := by
  induction n using Nat.strongRecOn generalizing b with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      refine ⟨[1], ?_, fun d hd => ?_⟩
      · simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_pow, Nat.mul_one]
        exact Nat.pow_pos (Nat.pow_pos ht)
      · simp [Nat.dvd_antisymm hd (Nat.one_dvd _)]
    obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ := least (P := fun d => 1 < d ∧ d ∣ n)
      ⟨n, by omega, Nat.dvd_refl _⟩
    have hprime (d : Nat) (hd : d ∣ p) : d = 1 ∨ d = p := by
      have hd' := Nat.pos_of_dvd_of_pos hd (show 0 < p by omega)
      have hle := Nat.le_of_dvd (show 0 < p by omega) hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · have := hmin d ⟨by omega, Nat.dvd_trans hd hpn⟩
        omega
    obtain ⟨e,q,he,hq,hnq⟩ := extract p hp n hn
    have hqn : q ∣ n := he ▸ Nat.dvd_mul_left q (p^e)
    have hlt : q < n := by
      have := Nat.le_of_dvd hn hqn
      have hne : q ≠ n := fun h => hnq (h ▸ hpn)
      omega
    have hqmin (d : Nat) (hd : 1 < d) (hdq : d ∣ q) : p+1 ≤ d := by
      have := hmin d ⟨hd, Nat.dvd_trans hdq hqn⟩
      have hne : p ≠ d := fun h => hnq (h ▸ hdq)
      omega
    obtain ⟨l,hl,hdiv⟩ := ih q hlt hq (p+1) hqmin
    refine ⟨combine p e l, ?_, ?_⟩
    · rw [combine_length, Nat.mul_pow, he]
      have h1 := Nat.mul_le_mul_left ((e+1)^t) hl
      have h2 := Nat.mul_le_mul_right q (charge t b p e ht hp (hb p hp hpn))
      rw [← Nat.mul_assoc] at h1 ⊢
      exact Nat.le_trans h1 h2
    · intro d hd
      rw [he, Nat.dvd_mul] at hd
      obtain ⟨u,v,hu,hv,rfl⟩ := hd
      obtain ⟨i, hi, rfl⟩ := dvd_power hprime e hu
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨v, hdiv v hv, rfl⟩⟩

theorem cover (t : Nat) (ht : 0 < t) (n : Nat) (hn : 0 < n) :
    ∃ l : List Nat, l.length^t ≤ (t^t)^(2^t-2)*n ∧ ∀ d, d ∣ n → d ∈ l :=
  cover_aux t ht n hn 2 (fun _ hd _ => hd)

end Erdos1206.Divisors
