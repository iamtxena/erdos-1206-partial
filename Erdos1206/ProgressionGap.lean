/-!
Extra divisibility for a collision in a single reduced residue class.
The gap k between sums of bases is divisible by 2m². The positive
remainder r from the pair identity is divisible by 2m⁴, even at 2 and 3.
-/
namespace Erdos1206.ProgressionGap

private theorem odd {a m : Nat} (ha : m.Coprime a) (hm : m%2 = 0) : a%2 = 1 := by
  by_cases h : a%2 = 0
  · have := Nat.gcd_eq_one_iff.mp ha 2 (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

private theorem sq (a : Nat) : a^2%2 = a%2 := by
  rw [Nat.pow_mod]
  have h : ∀ i, i < 2 → i^2%2 = i := by decide
  exact h _ (Nat.mod_lt _ (by decide))

private theorem cop_three {m : Nat} (h : ¬ 3 ∣ m) : m.Coprime 3 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro i hi ht
  have hh : ∀ i, i < 4 → i ∣ 3 → i = 1 ∨ i = 3 := by decide
  rcases hh i (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) ht)) ht with he|he
  · exact he
  · exact False.elim (h (he ▸ hi))

/-- The gap k is a multiple of 2m², including for even m and 3 ∣ m. -/
theorem square_step {a m x u w k : Nat} (hm : 0 < m) (ha : m.Coprime a)
    (hs : a+m*u + (a+m*w) = a+(a+m*x)+k)
    (he : a^3 + (a+m*x)^3 = (a+m*u)^3 + (a+m*w)^3) (hk : k%6 = 0) :
    ∃ l, k = m^2*l ∧ l%2 = 0 := by
  have exp : 3*(a^2*k) + m^2*(3*a*(u^2+w^2)+m*(u^3+w^3)) =
      m^2*(3*a*x^2+m*x^3) := by grind
  have hd : m^2 ∣ a^2*k := by
    by_cases h : 3 ∣ m
    · obtain ⟨j,hj⟩ := h
      have hh : a^2*k + m^2*(a*(u^2+w^2)+j*(u^3+w^3)) =
          m^2*(a*x^2+j*x^3) := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
        rw [hj] at exp ⊢
        grind
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr
      rw [hh]
      exact Nat.dvd_mul_right _ _
    · apply ((cop_three h).pow_left 2).dvd_of_dvd_mul_left
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr
      rw [exp]
      exact Nat.dvd_mul_right _ _
  obtain ⟨l,hl⟩ := (Nat.Coprime.pow 2 2 ha).dvd_of_dvd_mul_left hd
  refine ⟨l,hl,?_⟩
  have hh : u+w = x+m*l := by
    apply Nat.eq_of_mul_eq_mul_left hm
    grind
  have h2 : 3*a^2*l + 3*a*(u^2+w^2)+m*(u^3+w^3) = 3*a*x^2+m*x^3 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hm)
    rw [hl] at exp
    grind
  by_cases hz : m%2 = 0
  · have ho := odd ha hz
    have hau : (u^2+w^2)%2 = x%2 := by
      rw [Nat.add_mod,sq,sq,← Nat.add_mod,hh,Nat.add_mod,Nat.mul_mod m,hz]
      omega
    have h := congrArg (· % 2) h2
    have hh1 : (3*a)%2 = 1 := by rw [Nat.mul_mod,ho]
    have hh2 : (3*a^2)%2 = 1 := by rw [Nat.mul_mod,sq,ho]
    have zm (z : Nat) : m*z%2 = 0 := by rw [Nat.mul_mod,hz,Nat.zero_mul]
    rw [Nat.add_mod,zm,Nat.add_mod (3*a*x^2),zm,Nat.add_mod (3*a^2*l),
      Nat.mul_mod (3*a^2),hh2,Nat.mul_mod (3*a) (u^2+w^2),hh1,hau,
      Nat.mul_mod (3*a) (x^2),hh1,sq] at h
    simp only [Nat.one_mul] at h
    omega
  · have h : m^2*l%2 = 0 := by omega
    rw [Nat.mul_mod,sq,show m%2 = 1 by omega,Nat.one_mul,Nat.mod_mod] at h
    exact h


-- For an even step m=2t write s=2S, l=2n, 4U=m²j. Work modulo 8.
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
private theorem small :
    ∀ t, t < 4 → ∀ S, S < 8 → ∀ x, x < 4 → ∀ y, y < 4 →
    ∀ n, n < 2 → ∀ j, j < 8 → x%2 = y%2 → S%2 = (1+t*x)%2 →
    x^2%8 = (y^2 + 4*(n*S) + t^2*j)%8 →
      3*(S*j)%8 = 4*(n*y^2)%8 → j = 0 := by decide +kernel

private theorem residue (t S x y n j : Nat)
    (hxy : x%2 = y%2) (hs : S%2 = (1+t*x)%2)
    (e : x^2 = y^2+4*(n*S)+t^2*j+16*(n^2*t^2))
    (f : 3*(S*j) = 64*(t^2*n^3)+12*(n*y^2)) : j%8 = 0 := by
  have step (x : Nat) : ∃ t, x^2 = (x%4)^2+8*t := by
    refine ⟨x%4*(x/4)+2*(x/4)^2,?_⟩
    have := Nat.mod_add_div x 4
    grind
  obtain ⟨tx,hx⟩ := step x
  obtain ⟨ty,hy⟩ := step y
  obtain ⟨tt,ht⟩ := step t
  have prod (u v : Nat) : u*v%8 = u%8*(v%8)%8 := Nat.mul_mod _ _ _
  have htj := prod (t^2) j
  rw [show t^2%8 = (t%4)^2%8 by omega, ← Nat.mul_mod,prod ((t%4)^2) j,
      ← Nat.mod_mod j 8, ← Nat.mul_mod] at htj
  have hs' : S%8%2 = (1+t%4*(x%4))%2 := by
    have eq : t*x = t%4*(x%4)+4*(t%4*(x/4)+(t/4)*x) := by
      have := Nat.mod_add_div t 4
      have := Nat.mod_add_div x 4
      grind
    omega
  have hnS : n*S%2 = n%2*(S%8)%2 := by
    rw [Nat.mul_mod, Nat.mul_mod (n%2) (S%8), Nat.mod_mod]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
  have hny : n*y^2%2 = n%2*(y%4)^2%2 := by
    rw [Nat.mul_mod, Nat.mul_mod (n%2) ((y%4)^2), Nat.mod_mod,show y^2%2 = (y%4)^2%2 by omega]
  have hsj := prod S j
  exact small (t%4) (by omega) (S%8) (by omega) (x%4) (by omega) (y%4) (by omega)
    (n%2) (by omega) (j%8) (by omega) (by omega) hs' (by omega) (by omega)

/-- For every even l=2n with 3 dividing m or l, the residual U is
a multiple of 2m². This strengthens the size test for l=2. -/
theorem remainder_dvd {a m x y s n U : Nat} (hm : 0 < m) (ha : m.Coprime a)
    (hs : s = 2*a + m*x) (hxy : x%2 = y%2) (ht : 3 ∣ m ∨ 3 ∣ 2*n)
    (e : x^2 = y^2+2*n*s+4*n^2*m^2+U)
    (f : 3*s*U = 2*n*m^2*(4*n^2*m^2+3*y^2)) : 2*m^2 ∣ U := by
  have hd : m^2 ∣ s*U := by
    rcases ht with ⟨t,het⟩|⟨t,het⟩
    · refine ⟨2*n*(4*n^2*3*t^2+y^2),?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
      rw [het] at f ⊢
      grind
    · refine ⟨t*(4*n^2*m^2+3*y^2),?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
      rw [het] at f
      grind
  have hc : m^2 ∣ 4*U := by
    apply (Nat.Coprime.pow 2 2 ha).dvd_of_dvd_mul_left
    have hu' := Nat.dvd_trans hd (Nat.dvd_mul_left _ (2*m*x))
    apply (Nat.dvd_add_iff_left hu').mpr
    rw [show a^2*(4*U)+2*m*x*(s*U) = s*(s*U)+m^2*(x^2*U) by rw [hs]; grind]
    exact Nat.dvd_add (Nat.dvd_trans hd (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  by_cases h : m%2 = 0
  · have ho := odd ha h
    obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero h
    obtain ⟨j,hj⟩ := hc
    let S := a + t*x
    have es : s = 2*S := by unfold S; grind
    have h1 : x^2 = y^2+4*(n*S)+t^2*j+16*(n^2*t^2) := by grind
    have h2 : 3*(S*j) = 64*(t^2*n^3)+12*(n*y^2) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*t^2 from
        Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pos_of_mul_pos_left hm)))
      rw [es] at f
      have hu : U = t^2*j := by grind
      rw [hu] at f
      grind
    obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero (residue t S x y n j hxy
      (by unfold S; omega) h1 h2)
    exact ⟨w,by rw [hw] at hj; grind⟩
  · have h2 : m.Coprime 2 := by
      apply Nat.gcd_eq_one_iff.mpr
      intro d hd h2
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      have := Nat.pos_of_dvd_of_pos h2 (by decide)
      by_cases he : d = 2
      · subst d; omega
      omega
    have h4 : m^2 ∣ U := (Nat.Coprime.pow 2 2 h2).dvd_of_dvd_mul_left hc
    have he : 2 ∣ U := by
      have := sq x
      have := sq y
      rw [show 2*n*s = 2*(n*s) by grind, show 4*n^2*m^2 = 4*(n^2*m^2) by grind] at e
      omega
    exact (h2.pow_left 2).symm.mul_dvd_of_dvd_of_dvd he h4

theorem remainder {a m x y s U : Nat} (hm : 0 < m) (ha : m.Coprime a)
    (hs : s = 2*a + m*x) (hxy : x%2 = y%2) (ht : 3 ∣ m) (hu : 0 < U)
    (e : x^2 = y^2+2*s+4*m^2+U) (f : 3*s*U = 2*m^2*(4*m^2+3*y^2)) :
    2*m^2 ≤ U := by
  exact Nat.le_of_dvd hu (remainder_dvd (n := 1) hm ha hs hxy (Or.inl ht)
    (by simpa) (by simpa))

/-- Both normalized parameters are even. The second parameter J is
defined by r=2m⁴J. There is no primitivity assumption on the four bases. -/
theorem parameters {a m x y u w k s r : Nat} (hm : 0 < m) (ha : m.Coprime a)
    (hs : a+m*u + (a+m*w) = a+(a+m*x)+k)
    (he : a^3 + (a+m*x)^3 = (a+m*u)^3 + (a+m*w)^3) (hk : k%6 = 0)
    (hp : 0 < k) (hy : w = u+y) (hs' : s = a+(a+m*x)) (hr : 0 < r)
    (hx : (m*x)^2 = (m*y)^2 + k*(s+k)+r) (hf : 3*s*r = k*(k^2+3*(m*y)^2)) :
    ∃ n J, 0 < n ∧ 0 < J ∧ (3 ∣ m ∨ 3 ∣ n) ∧ k = 2*m^2*n ∧ r = 2*m^4*J ∧
      x^2 = y^2+2*n*s+4*n^2*m^2+2*m^2*J ∧ 3*s*J = n*(4*n^2*m^2+3*y^2) := by
  obtain ⟨l,hl,hl2⟩ := square_step hm ha hs he hk
  obtain ⟨n,rfl⟩ := Nat.dvd_of_mod_eq_zero hl2
  have ht : 3 ∣ m ∨ 3 ∣ n := by
    by_cases h3 : 3 ∣ m
    · exact Or.inl h3
    have hd : 3 ∣ m^2*(2*n) := Nat.dvd_of_mod_eq_zero (by omega)
    exact Or.inr ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left
      (((cop_three h3).pow_left 2).symm.dvd_of_dvd_mul_left hd))
  have hxy : x%2 = y%2 := by
    have hxy' : u+(u+y) = x+m*(2*n) := by
      apply Nat.eq_of_mul_eq_mul_left hm
      rw [hy,hl] at hs
      grind
    rw [show m*(2*n) = 2*(m*n) by grind] at hxy'
    omega
  have hd : m^2 ∣ r := by
    apply (Nat.dvd_add_iff_right (show m^2 ∣ (m*y)^2 + k*(s+k) from
      ⟨y^2+2*n*(s+k),by rw [hl]; grind⟩)).mpr
    rw [← hx,Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  obtain ⟨U,hu⟩ := hd
  rw [hu,hl] at hx hf
  have h1 : x^2 = y^2+2*n*s+4*n^2*m^2+U := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hm)
    grind
  have h2 : 3*s*U = 2*n*m^2*(4*n^2*m^2+3*y^2) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hm)
    grind
  obtain ⟨J,hJ⟩ := remainder_dvd hm ha (by omega : s = 2*a + m*x) hxy
    (ht.imp_right (fun h => Nat.dvd_trans h (Nat.dvd_mul_left _ _))) h1 h2
  have hr' : r = 2*m^4*J := by rw [hu,hJ]; grind
  have hk' : k = 2*m^2*n := by rw [hl]; grind
  refine ⟨n,J,Nat.pos_of_mul_pos_left (hk' ▸ hp : 0 < 2*m^2*n),
    Nat.pos_of_mul_pos_left (hr' ▸ hr : 0 < 2*m^4*J),ht,hk',hr',by rwa [← hJ],?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (n := 2) hm))
  rw [hJ] at h2
  grind

/-- The gap bound in a reduced class, in terms of the two squared differences. -/
theorem normalized_bound {m x y s n J : Nat} (hn : 0 < n) (hj : 0 < J)
    (e : x^2 = y^2+2*n*s+4*n^2*m^2+2*m^2*J) (f : 3*s*J = n*(4*n^2*m^2+3*y^2)) :
    9*m^2*s + 14*m^4 ≤ 3*(m*x)^2 := by
  have hJ := Nat.le_mul_of_pos_right (m^2) hj
  have h : 9*s+14*m^2 ≤ 3*x^2 := by
    by_cases h : n = 1
    · subst n
      have := Nat.le_mul_of_pos_right s hj
      grind
    · have h' : 2 ≤ n := by omega
      have := Nat.mul_le_mul_right s h'
      have := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left h' 2)
      grind
  have := Nat.mul_le_mul_left (m^2) h
  grind

theorem bound {a m x y u w k s r : Nat} (hm : 0 < m) (ha : m.Coprime a)
    (hs : a+m*u + (a+m*w) = a+(a+m*x)+k)
    (he : a^3 + (a+m*x)^3 = (a+m*u)^3 + (a+m*w)^3) (hk : k%6 = 0)
    (hp : 0 < k) (hy : w = u+y) (hs' : s = a+(a+m*x)) (hr : 0 < r)
    (hx : (m*x)^2 = (m*y)^2 + k*(s+k)+r) (hf : 3*s*r = k*(k^2+3*(m*y)^2)) :
    9*m^2*s + 14*m^4 ≤ 3*(m*x)^2 := by
  obtain ⟨_,_,hn,hj,_,_,_,e,f⟩ := parameters hm ha hs he hk hp hy hs' hr hx hf
  exact normalized_bound hn hj e f

end Erdos1206.ProgressionGap
