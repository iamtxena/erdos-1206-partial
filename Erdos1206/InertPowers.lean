import Erdos1206.ClosureCount

/-! Generating multipliers in the narrow interval for the four-child
construction. Different total exponents give different multipliers. -/
namespace Erdos1206.PrefixTree
open Sieve

def Ready (N d : Nat) :=
  0 < d ∧ 291728*d ≤ N ∧ N < 297048*d ∧ DenseDivisors 291728 d ∧
  (∀ p, Prime p → p ∣ d → 18233 < p ∧ p%3 = 2)

namespace InertPowers

private theorem bases {p : Nat} (h : p = 20021 ∨ p = 20201) : Prime p := by
  have test : ∀ p ∈ [20021,20201], ∀ i ∈ List.range' 2 141, ¬i ∣ p := by decide +kernel
  refine ⟨by omega,?_⟩
  rintro t ⟨u,e⟩
  have small (i : Nat) (dv : i ∣ p) : i = 1 ∨ 143 ≤ i := by
    have := Nat.pos_of_dvd_of_pos dv (by omega)
    exact Classical.byContradiction fun no =>
      test p (by simp; omega) i (List.mem_range'_1.mpr (by omega)) dv
  rcases small t ⟨u,e⟩ with r|r
  · exact Or.inl r
  rcases small u ⟨t,by rwa [Nat.mul_comm]⟩ with s|s
  · rw [s,Nat.mul_one] at e; exact Or.inr e.symm
  have := Nat.mul_le_mul r s
  omega

private theorem prime_base {p b : Nat} (hp : Prime p) (e : Nat) (dv : p ∣ b^e) : p ∣ b := by
  induction e with
  | zero =>
    rw [Nat.pow_zero] at dv
    exact Nat.dvd_trans dv (Nat.one_dvd _)
  | succ e ih =>
    rw [Nat.pow_succ] at dv
    exact (hp.split dv).elim ih id

private theorem ready {N i j : Nat} (l : 291728*(20021^i*20201^j) ≤ N)
    (u : N < 297048*(20021^i*20201^j)) : Ready N (20021^i*20201^j) := by
  have pos (i j : Nat) : 0 < 20021^i*20201^j := Nat.mul_pos
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨pos i j,l,u,?_,?_⟩
  · clear l u
    induction j with
    | zero =>
      rw [Nat.pow_zero,Nat.mul_one]
      induction i with
      | zero => exact DenseDivisors.one _
      | succ i ih =>
        rw [Nat.pow_succ]
        have p : 0 < 20021^i := Nat.pow_pos (by decide)
        exact ih.extend p (by decide) (by omega)
    | succ j ih =>
      rw [Nat.pow_succ,← Nat.mul_assoc]
      exact ih.extend (pos i j) (by decide) (by have := pos i j; omega)
  · intro p hp a
    rcases hp.split a with b|b
    · rw [hp.eq (bases (.inl rfl)) (prime_base hp i b)]; decide
    · rw [hp.eq (bases (.inr rfl)) (prime_base hp j b)]; decide

private theorem interpolate {N m : Nat} (lo : 291728*20021^m ≤ N) (hi : N < 291728*20201^m) :
    ∃ d, Ready N d ∧ ∃ i j, i+j = m ∧ d = 20021^i*20201^j := by
  obtain ⟨j,⟨b,w⟩,small⟩ := Divisors.least
    (P := fun j => j ≤ m ∧ N < 291728*(20021^(m-j)*20201^j)) ⟨m,by simp [hi]⟩
  cases j with
  | zero => simp at w; omega
  | succ j =>
    have l := Nat.le_of_not_gt (fun h => Nat.not_succ_le_self j (small j ⟨by omega,h⟩))
    have u : N < 297048*(20021^(m-j)*20201^j) := by
      rw [show m-j = m-(j+1)+1 by omega,Nat.pow_succ,Nat.mul_right_comm]
      rw [Nat.pow_succ 20201,← Nat.mul_assoc (20021^_)] at w
      rw [Nat.mul_comm _ 20201,← Nat.mul_assoc] at w
      rw [Nat.mul_comm _ 20021,← Nat.mul_assoc]
      omega
    exact ⟨_,ready l u,_,_,by omega,rfl⟩

private theorem same_degree {i j a b : Nat} (e : 20021^i*20201^j = 20021^a*20201^b) :
    i+j = a+b := by
  have co : Nat.Coprime 20021 20201 := by decide
  have le {s t u v : Nat} (h : 20021^s*20201^t = 20021^u*20201^v) : s ≤ u := by
    have dv : 20021^s ∣ 20021^u := ((co.pow_left s).pow_right v).dvd_of_dvd_mul_right
      (by rw [← h]; exact Nat.dvd_mul_right _ _)
    have := Nat.le_of_dvd (Nat.pow_pos (by decide)) dv
    exact Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge this (Nat.pow_lt_pow_right (by decide) lt)
  have f := Nat.le_antisymm (le e) (le e.symm)
  subst a
  have g := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e
  rcases Nat.lt_trichotomy j b with l|l|l
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) l) g).elim
  · rw [l]
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) l) g.symm).elim

private theorem overlap {k m i : Nat} (km : 1200*k ≤ m) (lt : i < k) :
    20021^(m+1+i) ≤ 20201^m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le km
  have a : (20021:Nat)^1201 ≤ 20201^1200 := by decide +kernel
  have b := Nat.pow_le_pow_left a k
  rw [← Nat.pow_mul 20021 1201 k,← Nat.pow_mul 20201 1200 k] at b
  rw [Nat.pow_add 20201]
  apply Nat.le_trans _ (Nat.mul_le_mul b (Nat.pow_le_pow_left (by decide : 20021 ≤ 20201) r))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- This provides at least k groups for every N ≥ 291728·20201^(1200k),
with no condition on the rows of the ambient instance. -/
theorem supply {k N : Nat} (big : 291728*20201^(1200*k) ≤ N) :
    ∃ D : List Nat, D.Nodup ∧ D.length = k ∧ ∀ d ∈ D, Ready N d := by
  have ex : ∃ m : Nat, N < 291728*20201^m := by
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 20201) N
    have := Nat.lt_two_pow_self (n := N)
    exact ⟨N,by omega⟩
  obtain ⟨m,hi,minimal⟩ := Divisors.least ex
  have ge : 1200*k < m := Nat.lt_of_not_ge (fun l => Nat.not_lt_of_ge
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)) big) hi)
  cases m with
  | zero => omega
  | succ m =>
    have l := Nat.le_of_not_gt (fun h => Nat.not_succ_le_self m (minimal m h))
    have pick (i : Nat) : ∃ d, i < k →
        Ready N d ∧ ∃ a b, a+b = m+1+i ∧ d = 20021^a*20201^b := by
      by_cases lt : i < k
      · obtain ⟨d,r⟩ := interpolate (Nat.le_trans (Nat.mul_le_mul_left _
          (overlap (by omega : 1200*k ≤ m) lt)) l)
          (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
            (Nat.le_add_right (m+1) i))))
        exact ⟨d,fun _ => r⟩
      exact ⟨1,fun e => (lt e).elim⟩
    let f := fun i => Classical.choose (pick i)
    have spec (i : Nat) (hi : i ∈ List.range k) :
        Ready N (f i) ∧ ∃ a b, a+b = m+1+i ∧ f i = 20021^a*20201^b :=
      Classical.choose_spec (pick i) (List.mem_range.mp hi)
    refine ⟨(List.range k).map f,?_,by simp,?_⟩
    · rw [List.Nodup,List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro i j hi hj ne eq
      obtain ⟨_,a,b,u,e⟩ := spec i hi
      obtain ⟨_,c,d,v,g⟩ := spec j hj
      have := same_degree (e.symm.trans (eq.trans g))
      omega
    · intro d hd
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
      exact (spec i hi).1

end InertPowers
end Erdos1206.PrefixTree
