import Erdos1206.Halving

/-!
The bottom check uses a proposed pair of consecutive squares. Only
the two strict inequalities matter, so it needs no correctness
assumption about the square root algorithm.
-/
namespace Erdos1206.Descent

private def between (n : Nat) :=
  let x := Nat.sqrt n
  decide (x^2 < n ∧ n < (x+1)^2)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem table : (List.range 88).all (fun a =>
    (List.range 88).all (fun b =>
      decide (a = 0 ∨ b = 0 ∨ a = 2*b) || between ((a^2+b^2)*(a^2+16*b^2)))) = true := by
  decide +kernel

theorem bottom {a b : Nat} (ha : 0 < a^2) (hb : 0 < b^2) (h : max (a^2) (b^2) ≤ 7680)
    (p : Sq ((a^2+b^2)*(a^2+16*b^2))) : a^2 = 4*b^2 := by
  have sm (n : Nat) (hn : n^2 ≤ 7680) : n < 88 := by
    by_cases q : 88 ≤ n
    · have := Nat.pow_le_pow_left q 2; omega
    · omega
  have ck := List.all_eq_true.mp (List.all_eq_true.mp table a
    (List.mem_range.mpr (sm a (by omega)))) b (List.mem_range.mpr (sm b (by omega)))
  simp only [Bool.or_eq_true,between,decide_eq_true_eq] at ck
  rcases ck with (ea|eb|e)|⟨l,u⟩
  · rw [ea] at ha; contradiction
  · rw [eb] at hb; contradiction
  · rw [e,Nat.mul_pow]
  · obtain ⟨z,hz⟩ := p
    rw [hz] at l u
    by_cases h : z ≤ Nat.sqrt (z^2)
    · have := Nat.pow_le_pow_left h 2; omega
    · have := Nat.pow_le_pow_left (show Nat.sqrt (z^2)+1 ≤ z by omega) 2; omega

private theorem reduced_point {A B : Nat} (ha : 0 < A) (hb : 0 < B) (co : A.Coprime B)
    (p : Point A B) : A = 4*B := by
  by_cases ne : A = 4*B
  · exact ne
  obtain ⟨a,b,rfl,rfl,prod⟩ := coordinates ha hb co p
  by_cases h : max (a^2) (b^2) ≤ 7680
  · exact bottom ha hb h prod
  obtain ⟨i,j,hj,hij,nij,cij,q,bd⟩ := step_bound ha hb co ne prod
  have down : max i j < max (a^2) (b^2) := by
    let H := max (a^2) (b^2)
    have hs : 7680*H < H^2 := by
      rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_pos_right (by unfold H; omega) (by unfold H; omega)
    by_cases e : H ≤ i
    · have := Nat.pow_le_pow_left e 2; unfold H at *; omega
    · unfold H at *; omega
  exact False.elim (nij (reduced_point (by omega) hj cij q))
termination_by max A B
decreasing_by grind

/-- The only positive rational abscissa on y² = X(X+1)(X+16) is 4. -/
theorem positive_point {A B : Nat} (ha : 0 < A) (hb : 0 < B) (p : Point A B) :
    A = 4*B := by
  obtain ⟨g,i,j,hg,rfl,rfl,co⟩ := reduce (n:=B) ha
  have h := reduced_point (Nat.pos_of_mul_pos_left ha) (Nat.pos_of_mul_pos_left hb) co (p.div hg)
  rw [h,Nat.mul_left_comm]

/-- At every rational w = p/q in (1,4) the mixed invariant
9w/((4w-1)(4-w)) is not a rational square. -/
theorem mixed_nonsquare {p q u v : Int} (hq : 0 < q) (lo : q < p) (hi : p < 4*q)
    (hv : v ≠ 0) : (4*p-q)*(4*q-p)*u^2 ≠ 9*p*q*v^2 := by
  intro h
  have hu : u ≠ 0 := by
    intro e
    have := Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide : (9:Int) ≠ 0)
      (by omega : p ≠ 0)) (by omega : q ≠ 0)) (show v^2 ≠ 0 by rw [Int.pow_succ,Int.pow_one]; exact Int.mul_ne_zero hv hv)
    simp [e] at h
    exact this h.symm
  let A := 4*(4*q-p)
  let B := 4*p-q
  have ha : 0 < A := by unfold A; omega
  have hb : 0 < B := by unfold B; omega
  have hs : Point A.toNat B.toNat := by
    refine clear_square (Int.natAbs_pos.mpr hu) ⟨(180*p*q*v).natAbs,?_⟩
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_mul,Int.natCast_add,Int.toNat_of_nonneg (Int.le_of_lt ha),
      Int.toNat_of_nonneg (Int.le_of_lt hb),Nat.pow_two]
    have eq := ShapeRecovery.SquareTest.mixed h
    unfold A B
    change (4*(4*q-p)*(4*(4*q-p)+(4*p-q))*(4*(4*q-p)+16*(4*p-q))*(4*p-q))*u^2 =
      (180*p*q*v)^2 at eq
    grind
  have result := positive_point (by omega) (by omega) hs
  unfold A B at *
  omega

end Erdos1206.Descent
