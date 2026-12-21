/-!
Round 46 (Claude). The common-factor decomposition at the start of
Astra_23 §9 "Removing common factors before sieving", formalized.

Fix a shift `j` and a label `(n,J)`, and let `δ = |J - j n²|`
(encoded by the hypothesis `J = j*n^2 + δ ∨ J + δ = j*n^2`).
Put `d₀ = (n,J)`, `u = n/d₀`, `v₀ = δ/d₀`, `w = (d₀,v₀)`, `d = d₀/w`,
`v = v₀/w`. Then

* `n = w*d*u`, `δ = w^2*d*v` and `(v, d*u) = 1`, `(u, w) = 1`;
* `lcm(n, δ) = w^2*d*u*v` (so §9's `w²duv ≤ R` is exact, not lossy);
* `J = w^2*d*Y` with `Y = j*d*u^2 ± v`;
* `(Y, 2*d*u^2) ∣ 2` and `(J, 2n²) = w^2*d*(Y, 2*d*u^2)`.

The paper leaves `(u, w) = 1` implicit, and the lcm identity needs it.
The proof below derives it from `(u, J/d₀) = 1`.
-/
namespace Erdos1206.ShiftDecomp

/-- A common divisor of `u` and `K` divides `gcd u K`. -/
private theorem dvd_one_of {c u K : Nat} (h : Nat.Coprime u K) (hu : c ∣ u) (hK : c ∣ K) :
    c ∣ 1 := by
  have := Nat.dvd_gcd hu hK
  rwa [h.gcd_eq_one] at this

/-- From `K = A + B` or `K + B = A`, divisibility of `A` and `B` gives that of `K`,
and divisibility of `A` and `K` gives that of `B`. -/
private theorem dvd_K {c A B K : Nat} (h : K = A + B ∨ K + B = A) (hA : c ∣ A) (hB : c ∣ B) :
    c ∣ K := by
  rcases h with h|h
  · rw [h]; exact Nat.dvd_add hA hB
  · have : K = A - B := by omega
    rw [this]; exact Nat.dvd_sub hA hB

private theorem dvd_B {c A B K : Nat} (h : K = A + B ∨ K + B = A) (hA : c ∣ A) (hK : c ∣ K) :
    c ∣ B := by
  rcases h with h|h
  · have : B = K - A := by omega
    rw [this]; exact Nat.dvd_sub hK hA
  · have : B = A - K := by omega
    rw [this]; exact Nat.dvd_sub hA hK

/-- Core decomposition, stated with the quotients as explicit variables. -/
theorem decomp {n J j δ d₀ u K v₀ w d v : Nat}
    (hn : 0 < n)
    (hδ : J = j*n^2 + δ ∨ J + δ = j*n^2)
    (hd₀ : d₀ = Nat.gcd n J)
    (hu : n = d₀*u) (hK : J = d₀*K) (hv₀ : δ = d₀*v₀)
    (hw : w = Nat.gcd d₀ v₀) (hd : d₀ = w*d) (hv : v₀ = w*v) :
    Nat.Coprime u K ∧ (K = j*d₀*u^2 + v₀ ∨ K + v₀ = j*d₀*u^2) ∧
    Nat.Coprime d v ∧ Nat.Coprime u w ∧ Nat.Coprime u v₀ ∧ Nat.Coprime v (d*u) ∧
    n = w*d*u ∧ δ = w^2*d*v ∧ Nat.lcm n δ = w^2*d*u*v := by
  have d0pos : 0 < d₀ := by rw [hd₀]; exact Nat.gcd_pos_of_pos_left _ hn
  have wpos : 0 < w := by rw [hw]; exact Nat.gcd_pos_of_pos_left _ d0pos
  -- (u, K) = 1
  have cuK : Nat.Coprime u K := by
    have h1 : u = n / d₀ := by rw [hu, Nat.mul_div_cancel_left _ d0pos]
    have h2 : K = J / d₀ := by rw [hK, Nat.mul_div_cancel_left _ d0pos]
    rw [h1, h2, hd₀]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hd₀]; exact d0pos)
  -- K = j d₀ u² ± v₀
  have hKs : K = j*d₀*u^2 + v₀ ∨ K + v₀ = j*d₀*u^2 := by
    have e : j*n^2 = d₀*(j*d₀*u^2) := by rw [hu]; grind
    rcases hδ with h|h
    · left
      apply Nat.eq_of_mul_eq_mul_left d0pos
      rw [← hK, Nat.mul_add, ← e, ← hv₀]; exact h
    · right
      apply Nat.eq_of_mul_eq_mul_left d0pos
      rw [Nat.mul_add, ← hK, ← e, ← hv₀]; exact h
  -- (d, v) = 1
  have cdv : Nat.Coprime d v := by
    have h1 : d = d₀ / w := by rw [hd, Nat.mul_div_cancel_left _ wpos]
    have h2 : v = v₀ / w := by rw [hv, Nat.mul_div_cancel_left _ wpos]
    rw [h1, h2, hw]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hw]; exact wpos)
  -- (u, v₀) = 1
  have cuv0 : Nat.Coprime u v₀ := by
    apply Nat.eq_one_of_dvd_one
    have cu : Nat.gcd u v₀ ∣ u := Nat.gcd_dvd_left _ _
    have cv : Nat.gcd u v₀ ∣ v₀ := Nat.gcd_dvd_right _ _
    have cA : Nat.gcd u v₀ ∣ j*d₀*u^2 :=
      Nat.dvd_trans cu ⟨j*d₀*u, by rw [Nat.pow_two]; grind⟩
    exact dvd_one_of cuK cu (dvd_K hKs cA cv)
  -- (u, w) = 1
  have cuw : Nat.Coprime u w := by
    have wK : w ∣ K := by
      have w0 : w ∣ d₀ := by rw [hw]; exact Nat.gcd_dvd_left _ _
      have w1 : w ∣ v₀ := by rw [hw]; exact Nat.gcd_dvd_right _ _
      exact dvd_K hKs (Nat.dvd_trans w0 ⟨j*u^2, by grind⟩) w1
    exact Nat.Coprime.coprime_dvd_right wK cuK
  have cuv : Nat.Coprime u v := Nat.Coprime.coprime_dvd_right ⟨w, by rw [hv, Nat.mul_comm]⟩ cuv0
  have cvdu : Nat.Coprime v (d*u) := Nat.Coprime.mul_right cdv.symm cuv.symm
  have en : n = w*d*u := by rw [hu, hd]
  have eδ : δ = w^2*d*v := by rw [hv₀, hd, hv]; grind
  refine ⟨cuK, hKs, cdv, cuw, cuv0, cvdu, en, eδ, ?_⟩
  -- lcm(wdu, w²dv) = w²duv
  have hg : Nat.gcd n δ = w*d := by
    have : n = (w*d)*u := en
    have h2 : δ = (w*d)*(w*v) := by rw [eδ]; grind
    rw [this, h2, Nat.gcd_mul_left, (Nat.Coprime.mul_right cuw cuv).gcd_eq_one, Nat.mul_one]
  have wdpos : 0 < w*d := by
    rw [← hd]; exact d0pos
  have key := Nat.gcd_mul_lcm n δ
  rw [hg] at key
  apply Nat.eq_of_mul_eq_mul_left wdpos
  rw [key, en, eδ]
  grind

/-- With `Y = j*d*u^2 ± v`, the label satisfies `J = w^2*d*Y`, the
local factor `e₀ = (Y, 2*d*u^2)` divides 2, and `(J, 2n²) = w²d e₀`. -/
theorem polar {n J j δ d₀ u K v₀ w d v Y : Nat}
    (hn : 0 < n)
    (hδ : J = j*n^2 + δ ∨ J + δ = j*n^2)
    (hd₀ : d₀ = Nat.gcd n J)
    (hu : n = d₀*u) (hK : J = d₀*K) (hv₀ : δ = d₀*v₀)
    (hw : w = Nat.gcd d₀ v₀) (hd : d₀ = w*d) (hv : v₀ = w*v)
    (sgn : (J = j*n^2 + δ → Y = j*d*u^2 + v) ∧ (J + δ = j*n^2 → Y + v = j*d*u^2)) :
    J = w^2*d*Y ∧ Nat.gcd Y (2*d*u^2) ∣ 2 ∧
    Nat.gcd J (2*n^2) = w^2*d*Nat.gcd Y (2*d*u^2) := by
  have hY : Y = j*d*u^2 + v ∨ Y + v = j*d*u^2 := by
    rcases hδ with h|h
    · exact Or.inl (sgn.1 h)
    · exact Or.inr (sgn.2 h)
  obtain ⟨_, hKs, cdv, _, _, cvdu, en, _, _⟩ :=
    decomp hn hδ hd₀ hu hK hv₀ hw hd hv
  have d0pos : 0 < d₀ := by rw [hd₀]; exact Nat.gcd_pos_of_pos_left _ hn
  have wpos : 0 < w := by rw [hw]; exact Nat.gcd_pos_of_pos_left _ d0pos
  have eK : K = w*Y := by
    rcases hδ with h|h
    · have y := sgn.1 h
      rcases hKs with k|k
      · rw [k, y, hd, hv]; grind
      · -- both signs would force δ = 0
        have : v₀ = 0 := by
          have e1 : d₀*K = j*n^2 + d₀*v₀ := by rw [← hK, ← hv₀]; exact h
          have e2 : j*n^2 = d₀*(j*d₀*u^2) := by rw [hu]; grind
          have e3 : d₀*K + d₀*v₀ = d₀*(j*d₀*u^2) := by rw [← Nat.mul_add, k]
          have : d₀*v₀ = 0 := by omega
          rcases Nat.mul_eq_zero.mp this with z|z
          · omega
          · exact z
        have v0 : v = 0 := by
          rw [hv] at this; rcases Nat.mul_eq_zero.mp this with z|z
          · omega
          · exact z
        have : K = j*d₀*u^2 := by omega
        rw [this, y, v0, hd]; grind
    · have y := sgn.2 h
      rcases hKs with k|k
      · have : v₀ = 0 := by
          have e1 : d₀*K + d₀*v₀ = j*n^2 := by rw [← hK, ← hv₀]; exact h
          have e2 : j*n^2 = d₀*(j*d₀*u^2) := by rw [hu]; grind
          have e3 : d₀*K = d₀*(j*d₀*u^2) + d₀*v₀ := by rw [← Nat.mul_add, k]
          have : d₀*v₀ = 0 := by omega
          rcases Nat.mul_eq_zero.mp this with z|z
          · omega
          · exact z
        have v0 : v = 0 := by
          rw [hv] at this; rcases Nat.mul_eq_zero.mp this with z|z
          · omega
          · exact z
        have : K = j*d₀*u^2 := by omega
        have y' : Y = j*d*u^2 := by omega
        rw [this, y', hd]; grind
      · have e : w*Y + w*v = w*(j*d*u^2) := by rw [← Nat.mul_add, y]
        have : K + w*v = w*Y + w*v := by rw [e, ← hv, k, hd]; grind
        omega
  have eJ : J = w^2*d*Y := by rw [hK, eK, hd]; grind
  -- (Y, d u²) = 1
  have cY : Nat.Coprime Y (d*u^2) := by
    have cv2 : Nat.Coprime v (d*u^2) := by
      have cvu : Nat.Coprime v u := Nat.Coprime.coprime_dvd_right ⟨d, Nat.mul_comm _ _⟩ cvdu
      have cvd : Nat.Coprime v d := Nat.Coprime.coprime_dvd_right ⟨u, rfl⟩ cvdu
      rw [Nat.pow_two]
      exact Nat.Coprime.mul_right cvd (Nat.Coprime.mul_right cvu cvu)
    apply Nat.eq_one_of_dvd_one
    have c1 : Nat.gcd Y (d*u^2) ∣ Y := Nat.gcd_dvd_left _ _
    have c2 : Nat.gcd Y (d*u^2) ∣ d*u^2 := Nat.gcd_dvd_right _ _
    have c3 : Nat.gcd Y (d*u^2) ∣ j*d*u^2 := Nat.dvd_trans c2 ⟨j, by grind⟩
    have c4 : Nat.gcd Y (d*u^2) ∣ v := by
      rcases hY with h|h
      · exact dvd_B (Or.inl h) c3 c1
      · exact dvd_B (K := Y) (A := j*d*u^2) (Or.inr h) c3 c1
    have := Nat.dvd_gcd c4 c2
    rwa [cv2.gcd_eq_one] at this
  have e0 : Nat.gcd Y (2*d*u^2) ∣ 2 := by
    have h1 : Nat.gcd Y (2*d*u^2) ∣ 2*(d*u^2) := by
      rw [← Nat.mul_assoc]; exact Nat.gcd_dvd_right _ _
    have h2 : Nat.Coprime (Nat.gcd Y (2*d*u^2)) (d*u^2) :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) cY
    exact h2.dvd_of_dvd_mul_right h1
  refine ⟨eJ, e0, ?_⟩
  have : 2*n^2 = (w^2*d)*(2*d*u^2) := by rw [en]; grind
  rw [eJ, this, Nat.gcd_mul_left]

end Erdos1206.ShiftDecomp
