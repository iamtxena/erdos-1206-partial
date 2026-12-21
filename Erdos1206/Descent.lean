/-!
Round 80 (Claude). Integer steps of the R79 §5 descent for
`X(X+1)(X+16) = □` that were previously outside Lean:

* `sq_mod5`, `double_class` : the case A = 2a² is impossible mod 5;
* `three_free` : 3 never divides a²+b² for coprime a,b (class 3 excluded);
* `gcd_mul_dvd` : gcd k (m n) ∣ gcd k m · gcd k n;
* `cancel` : with M = (i²-16j²)², D = 4ij(i+j)(i+16j) and gcd i j = 1,
  gcd M D ∣ C = 4·16²·15²·240² = 13271040000;
* `height_drop` : i⁴ < 2C · max (M/g) (D/g), i.e. H(x)⁴ ≤ 2C·H(Z).

The finite bottom loop (a,b ≤ 1378) is still a script check.
-/
namespace Erdos1206.Descent

private theorem decomp5 (n : Int) : ∃ k r, 0 ≤ r ∧ r < 5 ∧ n = 5*k + r :=
  ⟨n/5, n%5, by omega, by omega, by omega⟩

/-- Squares mod 5 are 0, 1 or 4. -/
theorem sq_mod5 (n : Int) : n^2 % 5 = 0 ∨ n^2 % 5 = 1 ∨ n^2 % 5 = 4 := by
  obtain ⟨k, r, h0, h5, rfl⟩ := decomp5 n
  have e : (5*k+r)^2 = 5*(5*k^2+2*k*r) + r^2 := by grind
  rw [e]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

/-- R79 §5, case A = 2a²: if not both of a, b are divisible by 5, then
2(2a²+b²)(2a²+16b²) is not a perfect square. -/
theorem double_class (a b y : Int) (h : ¬ (5 ∣ a ∧ 5 ∣ b)) :
    y^2 ≠ 2*(2*a^2+b^2)*(2*a^2+16*b^2) := by
  intro eq
  obtain ⟨k, r, r0, r5, rfl⟩ := decomp5 a
  obtain ⟨l, s, s0, s5, rfl⟩ := decomp5 b
  have ea : (5*k+r)^2 = 5*(5*k^2+2*k*r) + r^2 := by grind
  have eb : (5*l+s)^2 = 5*(5*l^2+2*l*s) + s^2 := by grind
  generalize 5*k^2+2*k*r = P at ea
  generalize 5*l^2+2*l*s = Q at eb
  rw [ea, eb] at eq
  have e2 : 2*(2*(5*P+r^2)+(5*Q+s^2))*(2*(5*P+r^2)+16*(5*Q+s^2)) =
      5*(2*(2*P+Q)*(2*(5*P+r^2)+16*(5*Q+s^2)) + 2*(2*r^2+s^2)*(2*P+16*Q))
        + 2*(2*r^2+s^2)*(2*r^2+16*s^2) := by grind
  rw [e2] at eq
  have hy := sq_mod5 y
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
  first
  | (exact h ⟨⟨k, by omega⟩, ⟨l, by omega⟩⟩)
  | omega

/-- R79 §5: 3 ∤ a²+b² unless 3 divides both a and b. -/
theorem three_free (a b : Int) (h : ¬ (3 ∣ a ∧ 3 ∣ b)) : ¬ 3 ∣ a^2+b^2 := by
  intro ⟨m, hm⟩
  have da : ∃ k r, 0 ≤ r ∧ r < 3 ∧ a = 3*k + r :=
    ⟨a/3, a%3, by omega, by omega, by omega⟩
  have db : ∃ k r, 0 ≤ r ∧ r < 3 ∧ b = 3*k + r :=
    ⟨b/3, b%3, by omega, by omega, by omega⟩
  obtain ⟨k, r, r0, r3, rfl⟩ := da
  obtain ⟨l, s, s0, s3, rfl⟩ := db
  have e : (3*k+r)^2 + (3*l+s)^2 = 3*(3*k^2+2*k*r+3*l^2+2*l*s) + (r^2+s^2) := by grind
  rw [e] at hm
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
  first
  | (exact h ⟨⟨k, by omega⟩, ⟨l, by omega⟩⟩)
  | omega

/-- gcd k (m n) divides gcd k m · gcd k n. -/
theorem gcd_mul_dvd (k m n : Nat) : Nat.gcd k (m*n) ∣ Nat.gcd k m * Nat.gcd k n := by
  -- first: any d ∣ m n divides gcd d m · gcd d n
  have key : ∀ d, d ∣ m*n → d ∣ Nat.gcd d m * Nat.gcd d n := by
    intro d hd
    rw [← Nat.gcd_mul_right d (Nat.gcd d n) m, ← Nat.gcd_mul_left m d n]
    exact Nat.dvd_gcd (Nat.dvd_mul_right _ _)
      (Nat.dvd_gcd (Nat.dvd_mul_left _ _) hd)
  have g := key (Nat.gcd k (m*n)) (Nat.gcd_dvd_right _ _)
  refine Nat.dvd_trans g (Nat.mul_dvd_mul ?_ ?_)
  · exact Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _)
  · exact Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _)

/-- Generic step: if d ∣ f, d ∣ n², n² = c·w + f·X and d is coprime to w,
then d ∣ c. -/
private theorem step {d f c w : Nat} {n X : Int} (hf : d ∣ f)
    (hn : d ∣ (n^2).natAbs) (eq : n^2 = (c:Int)*(w:Int) + (f:Int)*X)
    (cop : Nat.Coprime d w) : d ∣ c := by
  have h1 : (d:Int) ∣ n^2 := Int.ofNat_dvd_left.mpr hn
  have h2 : (d:Int) ∣ (f:Int)*X := Int.dvd_trans (Int.natCast_dvd_natCast.mpr hf) (Int.dvd_mul_right _ X)
  have h3 : (d:Int) ∣ (c:Int)*(w:Int) := by
    have := Int.dvd_sub h1 h2
    rwa [show n^2 - (f:Int)*X = (c:Int)*(w:Int) by omega] at this
  have h4 : d ∣ c*w := by
    rw [← Int.natCast_dvd_natCast]; push_cast; exact h3
  exact cop.dvd_of_dvd_mul_right h4

/-- The R79 cancellation constant. -/
def C : Nat := 13271040000

/-- R79 §5 gcd bound: for coprime i, j the numerator (i²-16j²)² and the
denominator 4ij(i+j)(i+16j) of Z have gcd dividing 13271040000. -/
theorem cancel (i j : Nat) (cop : Nat.Coprime i j) :
    Nat.gcd ((((i:Int)^2 - 16*(j:Int)^2)^2).natAbs) (4*i*j*(i+j)*(i+16*j)) ∣ C := by
  generalize hn : (i:Int)^2 - 16*(j:Int)^2 = n
  generalize hM : (n^2).natAbs = M
  have gi : Nat.gcd M i ∣ 256 := by
    refine step (f := i) (c := 256) (w := j^4) (n := n) (X := i*(i^2-32*j^2))
      (Nat.gcd_dvd_right _ _) (hM ▸ Nat.gcd_dvd_left _ _) (by rw [Int.natCast_pow, show ((256:Nat):Int) = 256 from rfl]; subst hn; grind) ?_
    exact Nat.Coprime.pow_right 4 (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) cop)
  have gj : Nat.gcd M j ∣ 1 := by
    refine step (f := j) (c := 1) (w := i^4) (n := n) (X := -32*i^2*j+256*j^3)
      (Nat.gcd_dvd_right _ _) (hM ▸ Nat.gcd_dvd_left _ _) (by rw [Int.natCast_pow, show ((1:Nat):Int) = 1 from rfl]; subst hn; grind) ?_
    exact Nat.Coprime.pow_right 4 (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) cop.symm)
  have cj1 : Nat.Coprime (i+j) j := by
    unfold Nat.Coprime; rw [Nat.gcd_add_self_left]; exact cop
  have cj16 : Nat.Coprime (i+16*j) j := by
    unfold Nat.Coprime; rw [Nat.gcd_add_mul_right_left]; exact cop
  have g1 : Nat.gcd M (i+j) ∣ 225 := by
    refine step (f := i+j) (c := 225) (w := j^4) (n := n)
      (X := ((i:Int)-j)*(((i:Int)+j)*((i:Int)-j) - 30*j^2))
      (Nat.gcd_dvd_right _ _) (hM ▸ Nat.gcd_dvd_left _ _) (by rw [Int.natCast_pow, show ((225:Nat):Int) = 225 from rfl, Int.natCast_add]; subst hn; grind) ?_
    exact Nat.Coprime.pow_right 4 (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) cj1)
  have e16 : n^2 = ((57600:Nat):Int)*((j^4:Nat):Int) + ((i+16*j:Nat):Int)*
      (((i:Int)-16*j)*(((i:Int)+16*j)*((i:Int)-16*j) + 480*j^2)) := by
    rw [Int.natCast_pow, show ((57600:Nat):Int) = 57600 from rfl, Int.natCast_add,
      Int.natCast_mul, show ((16:Nat):Int) = 16 from rfl]
    subst hn; grind
  have g16 : Nat.gcd M (i+16*j) ∣ 57600 := by
    refine step (f := i+16*j) (c := 57600) (w := j^4) (n := n)
      (X := ((i:Int)-16*j)*(((i:Int)+16*j)*((i:Int)-16*j) + 480*j^2))
      (Nat.gcd_dvd_right _ _) (hM ▸ Nat.gcd_dvd_left _ _) e16 ?_
    exact Nat.Coprime.pow_right 4 (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) cj16)
  have g4 : Nat.gcd M 4 ∣ 4 := Nat.gcd_dvd_right _ _
  have split : Nat.gcd M (4*i*j*(i+j)*(i+16*j)) ∣
      Nat.gcd M 4 * Nat.gcd M i * Nat.gcd M j * Nat.gcd M (i+j) * Nat.gcd M (i+16*j) := by
    refine Nat.dvd_trans (gcd_mul_dvd _ _ _) (Nat.mul_dvd_mul_right ?_ _)
    refine Nat.dvd_trans (gcd_mul_dvd _ _ _) (Nat.mul_dvd_mul_right ?_ _)
    refine Nat.dvd_trans (gcd_mul_dvd _ _ _) (Nat.mul_dvd_mul_right ?_ _)
    exact gcd_mul_dvd _ _ _
  refine Nat.dvd_trans split ?_
  have : C = 4*256*1*225*57600 := by decide
  rw [this]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul g4 gi) gj) g1) g16

/-- Before cancellation, max(M, D) > i⁴/2 (case split at i = 8j). -/
theorem height_raw (i j : Nat) (hi : 0 < i) :
    i^4 < 2 * max ((((i:Int)^2 - 16*(j:Int)^2)^2).natAbs) (4*i*j*(i+j)*(i+16*j)) := by
  by_cases big : 8*j ≤ i
  · have hj : (64:Int)*(j:Int)^2 ≤ (i:Int)^2 := by
      have := Int.mul_le_mul (a := 8*(j:Int)) (b := 8*(j:Int)) (c := (i:Int)) (d := (i:Int))
        (by omega) (by omega) (by omega) (by omega)
      grind
    have hs : 3*(i:Int)^2 ≤ 4*((i:Int)^2 - 16*(j:Int)^2) := by omega
    have i2 : (0:Int) ≤ (i:Int)^2 := Int.pow_nonneg (Int.natCast_nonneg i)
    have h9 := Int.mul_le_mul hs hs (by omega) (by omega)
    have nn : (0:Int) ≤ ((i:Int)^2 - 16*(j:Int)^2)^2 := Int.pow_nonneg (by omega)
    have ipos : (0:Int) < (i:Int)^4 := Int.pow_pos (by omega)
    have e9 : (3*(i:Int)^2)*(3*(i:Int)^2) = 9*(i:Int)^4 := by grind
    have e16 : (4*((i:Int)^2 - 16*(j:Int)^2))*(4*((i:Int)^2 - 16*(j:Int)^2)) =
      16*((i:Int)^2 - 16*(j:Int)^2)^2 := by grind
    have hlt : ((i^4 : Nat) : Int) < 2 * ((((i:Int)^2 - 16*(j:Int)^2)^2).natAbs : Int) := by
      rw [Int.natAbs_of_nonneg nn, Int.natCast_pow]
      omega
    have : i^4 < 2*(((i:Int)^2 - 16*(j:Int)^2)^2).natAbs := by omega
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
  · have h1 : i^3 * i < i^3 * (8*j) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hi)
    have h2 : 4*i*j*i*i ≤ 4*i*j*(i+j)*(i+16*j) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have e1 : i^3*i = i^4 := by grind
    have e2 : i^3*(8*j) = 2*(4*i*j*i*i) := by grind
    have : i^4 < 2*(4*i*j*(i+j)*(i+16*j)) := by omega
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

/-- R79 §5 height drop: after cancelling g = gcd(M, D) (which divides C),
i⁴ < 2C · max (M/g) (D/g). Hence H(x)⁴ ≤ 2C·H(Z). -/
theorem height_drop (i j : Nat) (hi : 0 < i) (cop : Nat.Coprime i j) :
    let M := (((i:Int)^2 - 16*(j:Int)^2)^2).natAbs
    let D := 4*i*j*(i+j)*(i+16*j)
    i^4 < 2*C * max (M / Nat.gcd M D) (D / Nat.gcd M D) := by
  intro M D
  have raw := height_raw i j hi
  have gC : Nat.gcd M D ≤ C := Nat.le_of_dvd (by decide) (cancel i j cop)
  have hM : M / Nat.gcd M D * Nat.gcd M D = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hD : D / Nat.gcd M D * Nat.gcd M D = D := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have bM : M ≤ C * max (M / Nat.gcd M D) (D / Nat.gcd M D) := by
    calc M = M / Nat.gcd M D * Nat.gcd M D := hM.symm
      _ ≤ max (M / Nat.gcd M D) (D / Nat.gcd M D) * C :=
          Nat.mul_le_mul (Nat.le_max_left _ _) gC
      _ = _ := Nat.mul_comm _ _
  have bD : D ≤ C * max (M / Nat.gcd M D) (D / Nat.gcd M D) := by
    calc D = D / Nat.gcd M D * Nat.gcd M D := hD.symm
      _ ≤ max (M / Nat.gcd M D) (D / Nat.gcd M D) * C :=
          Nat.mul_le_mul (Nat.le_max_right _ _) gC
      _ = _ := Nat.mul_comm _ _
  have : max M D ≤ C * max (M / Nat.gcd M D) (D / Nat.gcd M D) := Nat.max_le.mpr ⟨bM, bD⟩
  have := Nat.mul_le_mul_left 2 this
  rw [Nat.mul_assoc]
  omega

end Erdos1206.Descent
