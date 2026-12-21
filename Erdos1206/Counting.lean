/-!
Elementary counting in a window of width 8 n³ starting at 64 n⁵.
Write s and s+k for the pair sums, x and y for the respective differences,
and r = x² - y² - k(s+k). Group the collisions by (k,r).

For each fixed k,r the points have x² and y² affine in s. Their
determinants against a point of minimum s are distinct integers D ≥ 0.
Factoring the difference of the squared cross products bounds D√r.
Packing these indices with k and r gives fewer than 6 n³ as the
upper limit on each code. The resulting list covers all first endpoints.
-/
namespace Erdos1206.Counting

/-- Relaxed integer data. Parity and the original four bases are unnecessary
for counting. The lower bound on s also forces y to be positive. -/
structure Point (n k r : Nat) where
  s : Nat
  x : Nat
  y : Nat
  lo : 128*n^5 ≤ s
  hi : s ≤ 128*n^5 + 16*n^3
  hx : x ≤ 8*n^3
  hy : y ≤ 8*n^3
  hk : 0 < k
  hr : 0 < r
  eqx : x^2 = y^2 + k*(s+k) + r
  eqy : 3*s*r = k*(k^2 + 3*y^2)

variable {n k r : Nat}

private theorem of_sq_le {a b : Nat} (h : a^2 ≤ b^2) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro he
  exact Nat.not_lt_of_ge h (Nat.pow_lt_pow_left he (by decide))

private theorem Point.bounds (hn : 0 < n) (p : Point n k r) : k ≤ n ∧ r ≤ k*n := by
  have hs : 0 < p.s := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos hn)) p.lo
  have hsn : (8*n^3)^2 + (8*n^3)^2 ≤ p.s*n := by
    have := Nat.mul_le_mul_right n p.lo
    grind
  have hk : k ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hs
    have hx := Nat.pow_le_pow_left p.hx 2
    have hx' := p.eqx
    rw [Nat.mul_add, Nat.mul_comm k p.s] at hx'
    omega
  have hy := Nat.pow_le_pow_left p.hy 2
  have hkw : k ≤ 8*n^3 := by
    have := Nat.pow_le_pow_right hn (show 1 ≤ 3 by decide)
    rw [Nat.pow_one] at this
    omega
  have hk2 := Nat.pow_le_pow_left hkw 2
  have hr : r ≤ k*n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*p.s by omega)
    rw [p.eqy, show 3*p.s*(k*n) = k*(3*(p.s*n)) by grind]
    exact Nat.mul_le_mul_left k (by omega)
  exact ⟨hk, hr⟩

-- Multiply x² ≥ 64 n⁵ k by k y'² ≥ 64 n⁵ r and cancel k.
private theorem Point.product_bound (hn : 0 < n) (p q : Point n k r) :
    64*n^5 * Nat.sqrt r ≤ p.x*q.y := by
  have hnr : 0 < r := p.hr
  have hkn := (p.bounds hn).1
  have hk3 : k^3 ≤ 64*n^5*r := by
    have h1 := Nat.pow_le_pow_left hkn 3
    have h2 := Nat.pow_le_pow_right hn (show 3 ≤ 5 by decide)
    have h3 := Nat.le_mul_of_pos_right (64*n^5) hnr
    omega
  have hy : 64*n^5*r ≤ k*q.y^2 := by
    have := Nat.mul_le_mul_right r q.lo
    have h : 3*(q.s*r) = k^3+3*(k*q.y^2) := by
      have := q.eqy
      grind
    rw [show 128*n^5*r = 2*(64*n^5*r) by grind] at this
    omega
  have hx : 64*n^5*k ≤ p.x^2 := by
    have := Nat.mul_le_mul_right k (show 64*n^5 ≤ p.s+k by have := p.lo; omega)
    rw [Nat.mul_comm (p.s+k)] at this
    rw [p.eqx]
    omega
  have ht := Nat.sqrt_le r
  have hty := Nat.le_trans (Nat.mul_le_mul_left (64*n^5) ht) hy
  have hmul := Nat.mul_le_mul hx hty
  apply of_sq_le
  apply Nat.le_of_mul_le_mul_left _ p.hk
  grind

private def coeff (k r : Nat) := k^4 + 3*k^2*r + 3*r^2

/-- The quadratic terms in s and s' cancel in the difference of products. -/
private theorem Point.det_identity (p q : Point n k r) :
    3*k*(p.x*q.y)^2 + coeff k r*p.s = 3*k*(q.x*p.y)^2 + coeff k r*q.s := by
  have h1 := p.eqx
  have h2 := q.eqx
  have h3 := p.eqy
  have h4 := q.eqy
  unfold coeff
  grind

private def det (p q : Point n k r) := p.x*q.y - q.x*p.y

-- For a positive determinant, 3k D (xy' + x'y) = coeff (s' - s).
private theorem Point.det_le (hn : 0 < n) (p q : Point n k r) :
    det p q * Nat.sqrt r ≤ n := by
  obtain ⟨hk, hr⟩ := p.bounds hn
  have hc : coeff k r ≤ 7*k*n^3 := by
    have h1 := Nat.pow_le_pow_left hk 3
    have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left hk 2) hr
    have h3 := Nat.pow_le_pow_left hr 2
    have h4 := Nat.mul_le_mul_left (k*n^2) hk
    have h5 := Nat.mul_le_mul_left k h1
    unfold coeff
    grind
  by_cases hd : p.x*q.y ≤ q.x*p.y
  · simp [det, Nat.sub_eq_zero_of_le hd]
  have hid := p.det_identity q
  have hs : q.s ≤ p.s + 16*n^3 := by have := q.hi; have := p.lo; omega
  have hd' : q.x*p.y + det p q = p.x*q.y := by unfold det; omega
  have he : 3*k*det p q*(p.x*q.y + q.x*p.y) ≤ coeff k r*(16*n^3) := by
    have := Nat.mul_le_mul_left (coeff k r) hs
    rw [← hd'] at hid ⊢
    grind
  have hb : 64*n^5*Nat.sqrt r ≤ p.x*q.y + q.x*p.y :=
    Nat.le_trans (p.product_bound hn q) (Nat.le_add_right _ _)
  have he' := Nat.le_trans (Nat.mul_le_mul_left (3*k*det p q) hb)
    (Nat.le_trans he (Nat.mul_le_mul_right (16*n^3) hc))
  have hkpos := p.hk
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hkpos (Nat.pow_pos (n := 5) hn))
  grind

private theorem Point.cmp (p q : Point n k r) (hs : p.s < q.s) :
    p.y < q.y ∧ q.x*p.y < p.x*q.y := by
  have h1 := p.eqy
  have h2 := q.eqy
  have h3 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 3)) p.hr
  have h4 : k*(k^2 + 3*p.y^2) < k*(k^2 + 3*q.y^2) := by omega
  have h5 := Nat.lt_of_mul_lt_mul_left h4
  have hc : 0 < coeff k r := by
    have := Nat.pow_pos (n := 4) p.hk
    unfold coeff
    omega
  have hc' := Nat.mul_lt_mul_of_pos_left hs hc
  have hid := p.det_identity q
  have h6 : 3*k*(q.x*p.y)^2 < 3*k*(p.x*q.y)^2 := by omega
  have h7 := Nat.lt_of_mul_lt_mul_left h6
  constructor
  · apply Nat.lt_of_not_ge
    intro hy
    have := Nat.pow_le_pow_left hy 2
    omega
  · apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_left h 2) h7

private theorem Point.same (p q : Point n k r) (hs : p.s = q.s) :
    p.y = q.y ∧ p.x = q.x := by
  have h1 := p.eqy
  rw [hs, q.eqy] at h1
  have := Nat.eq_of_mul_eq_mul_left p.hk h1
  have hy : p.y = q.y := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega)
  exact ⟨hy, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [p.eqx, q.eqx, hy, hs])⟩

private theorem Point.det_eq (p q : Point n k r) (hs : p.s ≤ q.s) :
    p.x*q.y = q.x*p.y + det p q := by
  unfold det
  rcases Nat.eq_or_lt_of_le hs with h | h
  · obtain ⟨hy,hx⟩ := p.same q h
    rw [hy, hx]
    omega
  · have := (p.cmp q h).2
    omega

-- If the two determinants both equal D, cross multiplication gives
-- o.y * (p.x*q.y - q.x*p.y) + D * (q.y - p.y) = 0, impossible.
private theorem Point.det_ne (hn : 0 < n) (o p q : Point n k r) (hop : o.s ≤ p.s)
    (hs : p.s < q.s) : det o p ≠ det o q := by
  intro hd
  have he1 := o.det_eq p hop
  have he2 := o.det_eq q (Nat.le_trans hop (Nat.le_of_lt hs))
  obtain ⟨hy, hxy⟩ := p.cmp q hs
  have hy0 : 0 < o.y := by
    have hp := o.product_bound hn o
    have ht : 0 < Nat.sqrt r := by
      have hsq := Nat.lt_succ_sqrt r
      have := o.hr
      apply Nat.lt_of_not_ge
      intro h
      rw [show Nat.sqrt r = 0 by omega] at hsq
      omega
    have := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hn)) ht) hp
    exact Nat.pos_of_mul_pos_left this
  have h1 := Nat.mul_lt_mul_of_pos_left hxy hy0
  have h2 := Nat.mul_le_mul_left (det o p) (Nat.le_of_lt hy)
  have h3 := congrArg (· * q.y) he1
  have h4 := congrArg (· * p.y) he2
  grind

private theorem minimum {α : Type} (f : α → Nat) (h : Nonempty α) :
    ∃ a : α, ∀ b : α, f a ≤ f b := by
  obtain ⟨a⟩ := h
  suffices ∀ i, ∀ x : α, f x = i → ∃ a : α, ∀ b : α, f a ≤ f b from this _ a rfl
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro x hx
    by_cases h : ∃ y, f y < i
    · obtain ⟨y, hy⟩ := h
      exact ih _ hy y rfl
    · exact ⟨x, fun b => Nat.le_of_not_gt fun hlt => h ⟨b, hx ▸ hlt⟩⟩

private noncomputable def index (p : Point n k r) : Nat :=
  det (Classical.choose (minimum Point.s (show Nonempty (Point n k r) from ⟨p⟩))) p

private theorem index_inj (hn : 0 < n) (p q : Point n k r) (he : index p = index q) :
    p.s = q.s := by
  have hm := minimum Point.s (show Nonempty (Point n k r) from ⟨p⟩)
  let o := Classical.choose hm
  have ho : ∀ z : Point n k r, o.s ≤ z.s := Classical.choose_spec hm
  change det o p = det o q at he
  rcases Nat.lt_trichotomy p.s q.s with h | h | h
  · exact False.elim (o.det_ne hn p q (ho p) h he)
  · exact h
  · exact False.elim (o.det_ne hn q p (ho q) h he.symm)

private theorem sqrt_bounds (hn : 0 < n) (p : Point n k r) :
    0 < Nat.sqrt r ∧ Nat.sqrt r ≤ n ∧ r - (Nat.sqrt r)^2 < 2*Nat.sqrt r + 1 := by
  have hsq := Nat.lt_succ_sqrt r
  have hid : (Nat.sqrt r).succ * (Nat.sqrt r).succ =
      (Nat.sqrt r)^2 + 2*Nat.sqrt r + 1 := by grind
  have hr := p.hr
  have hl := Nat.sqrt_le r
  rw [← Nat.pow_two] at hl
  obtain ⟨hk, hkr⟩ := p.bounds hn
  refine ⟨?_, of_sq_le (Nat.le_trans hl (Nat.le_trans hkr ?_)), by omega⟩
  · apply Nat.lt_of_not_ge
    intro h
    rw [show Nat.sqrt r = 0 by omega] at hsq
    omega
  · rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ hk

-- For t = floor(√r), the remainder r-t² is in [0,2t]. Thus one
-- digit of radix 2t+1 and the quotient D recover both r and D given t.
-- Since tD ≤ n, the combined integer is at most 5n.
private noncomputable def tailCode (p : Point n k r) :=
  (r - (Nat.sqrt r)^2) + (2*Nat.sqrt r + 1) * index p

private noncomputable def code (p : Point n k r) :=
  (k-1) + n*((Nat.sqrt r - 1) + n*tailCode p)

private theorem code_lt (hn : 0 < n) (p : Point n k r) : code p < 6*n^3 := by
  obtain ⟨ht, htn, hw⟩ := sqrt_bounds hn p
  have hk := (p.bounds hn).1
  have hd : index p * Nat.sqrt r ≤ n := Point.det_le hn _ _
  have hid := Nat.le_trans (Nat.le_mul_of_pos_right (index p) ht) hd
  have hl : tailCode p < 6*n := by
    unfold tailCode
    rw [show (2*Nat.sqrt r + 1)*index p = 2*(index p*Nat.sqrt r) + index p by grind]
    omega
  have h1 := Nat.mul_le_mul_left n (show tailCode p + 1 ≤ 6*n by omega)
  rw [Nat.mul_add, Nat.mul_one, show n*(6*n) = 6*n^2 by grind] at h1
  have h2 := Nat.mul_le_mul_left n (show (Nat.sqrt r - 1) + n*tailCode p + 1 ≤ 6*n^2 by omega)
  rw [Nat.mul_add n _ 1, Nat.mul_one, show n*(6*n^2) = 6*n^3 by grind] at h2
  unfold code
  omega

private theorem unpack {a b c d m : Nat} (ha : a < m) (hc : c < m)
    (h : a+m*b = c+m*d) : a = c ∧ b = d := by
  have he := congrArg (· % m) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at he
  subst c
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

private theorem code_inj (hn : 0 < n) {k' r' : Nat} (p : Point n k r) (q : Point n k' r')
    (he : code p = code q) : p.s = q.s ∧ p.x = q.x := by
  have hk := (p.bounds hn).1
  have hk' := (q.bounds hn).1
  have hp := p.hk
  have hq := q.hk
  obtain ⟨ht, htn, hu⟩ := sqrt_bounds hn p
  obtain ⟨ht', htn', hu'⟩ := sqrt_bounds hn q
  unfold code at he
  obtain ⟨hkk,he⟩ := unpack (by omega) (by omega) he
  obtain ⟨htt,he⟩ := unpack (by omega) (by omega) he
  have hkk' : k = k' := by omega
  subst k'
  have ht' : Nat.sqrt r = Nat.sqrt r' := by omega
  unfold tailCode at he
  rw [ht'] at he hu
  obtain ⟨huu,he⟩ := unpack hu hu' he
  have hl := Nat.sqrt_le r
  have hl' := Nat.sqrt_le r'
  rw [ht', ← Nat.pow_two] at hl
  rw [← Nat.pow_two] at hl'
  have hrr : r = r' := by omega
  subst r'
  have hs := index_inj hn p q he
  exact ⟨hs, (p.same q hs).2⟩

/-- The first coordinate (s-x)/2 of every possible collision is on a short list. -/
theorem cover (hn : 0 < n) :
    ∃ bad : List Nat, bad.length = 6*n^3 ∧
      ∀ {k r : Nat} (p : Point n k r), (p.s-p.x)/2 ∈ bad := by
  have decode (i : Nat) :
      ∃ a : Nat, ∀ {k r : Nat} (p : Point n k r), code p = i → (p.s-p.x)/2 = a := by
    by_cases h : ∃ k r, ∃ p : Point n k r, code p = i
    · obtain ⟨k, r, p, rfl⟩ := h
      refine ⟨(p.s-p.x)/2, ?_⟩
      intro k' r' q he
      obtain ⟨hs,hx⟩ := code_inj hn q p he
      rw [hs, hx]
    · exact ⟨0, fun {k r} p he => False.elim (h ⟨k, r, p, he⟩)⟩
  let f i := Classical.choose (decode i)
  refine ⟨(List.range (6*n^3)).map f, by simp, ?_⟩
  intro k r p
  exact List.mem_map.mpr ⟨code p, List.mem_range.mpr (code_lt hn p),
    (Classical.choose_spec (decode (code p)) p rfl).symm⟩

end Erdos1206.Counting
