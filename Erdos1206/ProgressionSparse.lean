import Erdos1206.ProgressionMaximal

/-!
A label cover at arbitrary reduced steps suffices for summability.
Neither the rows nor their labels need to come from the full step.
-/
namespace Erdos1206.ProgressionSparse
open Collisions ProgressionCount ProgressionAverage ProgressionTail

variable {N A T V B t : Nat} {P : Quad → Prop}

/-- At large V use the unrestricted count. Otherwise project the
incidence cover to rows, which can repeat harmlessly. -/
theorem rows {S : Nat × Nat → Prop} (hn : 0 < N) (ht : FewDivisors (limit N) T)
    (hT : 0 < T) (ha : 0 < A) (hv : 1536*N*A ≤ V^2) (test : Count S A) :
    Count (fun w => Good N w ∧ ∃ m n J, 0 < m ∧ 0 < n ∧ 0 < J ∧ Reduced m w ∧
      S (n,J) ∧ Label m n J w) ((2*A+V)*T^4+V*T^8) := by
  rcases Nat.le_total V (limit N) with le|le
  · obtain ⟨l,hl,hm⟩ := ProgressionHeight.any_labels hn ht hT ha hv le test
    refine ⟨l.map Prod.snd,by rwa [List.length_map],?_⟩
    rintro w ⟨hw,m,n,J,h1,h2,h3,red,s,e⟩
    exact List.mem_map.mpr ⟨(m,w),hm _ ⟨h1,hw,red,n,J,h2,h3,s,e⟩,rfl⟩
  have large : 576*N^4 ≤ limit N := by
    have := Nat.pow_le_pow_right hn (show 4 ≤ 4*3 by decide)
    unfold limit
    rw [Nat.mul_pow,← Nat.pow_mul]
    omega
  have div : FewDivisors (576*N^4) T := fun a h b => ht a h (Nat.le_trans b large)
  have hc := Collisions.count div (Nat.pow_le_pow_right
    (Nat.mul_pos (by decide : 0 < 2) hn) (by decide : 2 ≤ 3))
  apply (hc.le ?_).mono (fun _ h => h.1)
  have lo : 6*N*(2*N) ≤ V := by
    have := Nat.pow_le_pow_right hn (show 2 ≤ 4 by decide)
    grind
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans lo (Nat.le_add_left _ _)))
    (Nat.le_add_right _ _)

/-- It suffices that each row on the scale admit one of the specified
labels at some reduced step, which can depend on the row. -/
def Sparse (t B : Nat) (P : Quad → Prop) :=
  ∀ U : Nat, 0 < U → ∃ S : Nat × Nat → Prop, Count S (B*(2*U)^(3*t-4)) ∧
    ∀ w, Good ((2*U)^(3*t)) w → U^(3*t) ≤ w.b → P w →
      ∃ m n J, 0 < m ∧ 0 < n ∧ 0 < J ∧ Reduced m w ∧ S (n,J) ∧ Label m n J w

theorem summable (ht : 3 ≤ t) (hs : Sparse t B P) :
    ∃ C : Nat, ∀ U N : Nat, 0 < U → ∃ l : List Quad,
      (∀ w, Good N w → U^(3*t) ≤ w.b → P w → w ∈ l) ∧ U*weight N l ≤ C*N := by
  apply summable_of_scales ht
  obtain ⟨C,hC⟩ := subpower ht
  refine ⟨82*(B+1)*C*2^(3*t-2),fun U hu => ?_⟩
  obtain ⟨T,hT,hk,ht'⟩ := hC U hu
  obtain ⟨S,hS,inc⟩ := hs U hu
  have hx := Nat.mul_pos (by decide : 0 < 2) hu
  have ha := Nat.mul_pos (Nat.succ_pos B) (Nat.pow_pos (n := 3*t-4) hx)
  let V := 40*(B+1)*(2*U)^(3*t-2)
  have hv : 1536*(2*U)^(3*t)*((B+1)*(2*U)^(3*t-4)) ≤ V^2 := by
    have e : ((2*U)^(3*t-2))^2 = (2*U)^(3*t)*(2*U)^(3*t-4) := by
      rw [← Nat.pow_mul,← Nat.pow_add,show (3*t-2)*2 = 3*t+(3*t-4) by omega]
    unfold V
    conv => rhs; rw [Nat.mul_pow,e]
    have := Nat.mul_le_mul_right ((2*U)^(3*t)*(2*U)^(3*t-4))
      (show 1536*(B+1) ≤ (40*(B+1))^2 by grind)
    grind
  have h := rows (Nat.pow_pos hx) ht' hT ha hv
    (hS.le (Nat.mul_le_mul_right _ (Nat.le_succ B)))
  refine ⟨_,h.mono (fun w hw => ⟨hw.1,inc w hw.1 hw.2.1 hw.2.2⟩),?_⟩
  have upper := Nat.mul_le_mul (Nat.mul_le_mul_left (B+1)
    (Nat.pow_le_pow_right hx (show 3*t-4 ≤ 3*t-2 by omega)))
    (Nat.pow_le_pow_right hT (by decide : 4 ≤ 8))
  have more := Nat.mul_le_mul_left V (Nat.pow_le_pow_right hT (by decide : 4 ≤ 8))
  have cost : (2*((B+1)*(2*U)^(3*t-4))+V)*T^4 + V*T^8 ≤
      82*(B+1)*(2*U)^(3*t-2)*(C*U) := by
    have := Nat.mul_le_mul_left (82*(B+1)*(2*U)^(3*t-2)) hk
    unfold V at *
    grind
  apply Nat.le_trans (Nat.mul_le_mul_left U cost)
  rw [Nat.mul_pow,show U^(3*t) = U^(3*t-2)*U^2 by
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]]
  grind

/-- A single arbitrary centre f(n) for each first label. -/
def Shifted (f : Nat → Nat) (t : Nat) (w : Quad) :=
  ∃ m n J R, 0 < m ∧ 0 < n ∧ 0 < J ∧ Reduced m w ∧ Label m n J w ∧
    ProgressionMaximal.Near f R (n,J) ∧ R^(3*t) ≤ w.b^(3*t-5)

theorem shifted_sparse (f : Nat → Nat) (ht : 3 ≤ t) : ∃ B, Sparse t B (Shifted f t) := by
  obtain ⟨C,hC⟩ := subpower ht
  refine ⟨3*C,fun U hu => ?_⟩
  obtain ⟨T,hT,hk,hdiv⟩ := hC U hu
  let R := (2*U)^(3*t-5)
  have hr : R ≤ limit ((2*U)^(3*t)) := by
    have := Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 2) hu)
      (show 3*t-5 ≤ 3*t*(4*3) by omega)
    unfold limit R
    conv => rhs; rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
    omega
  have he : FewDivisors R T := fun a ha hb => hdiv a ha (Nat.le_trans hb hr)
  refine ⟨_,(ProgressionMaximal.near_labels (f := f) he).le ?_,?_⟩
  · have := Nat.mul_le_mul_left R (Nat.le_trans
      (Nat.pow_le_pow_right hT (by decide : 2 ≤ 8)) hk)
    have := Nat.le_mul_of_pos_right R (Nat.pow_pos (n := 2) hT)
    rw [show (2*U)^(3*t-4) = R*(2*U) by unfold R; rw [← Nat.pow_succ]; congr 1; omega]
    grind
  rintro w hw _ ⟨m,n,J,r,hm,hn,hj,red,hl,⟨h0,h1,h2⟩,h3⟩
  have le : r ≤ R := by
    apply (Nat.pow_le_pow_iff_left (by omega : 3*t ≠ 0)).mp
    have := Nat.le_trans h3 (Nat.pow_le_pow_left hw.2.2.2.2.1 (3*t-5))
    rw [← Nat.pow_mul,Nat.mul_comm (3*t),Nat.pow_mul (2*U) (3*t-5)] at this
    exact this
  exact ⟨m,n,J,hm,hn,hj,red,⟨h0,Nat.le_trans h1 le,Nat.le_trans h2 le⟩,hl⟩

theorem dense (f : Nat → Nat) (ht : 3 ≤ t) :
    Density.Dense (Density.Free (fun b => ∃ w, Good b w ∧ w.b = b ∧ Shifted f t w)) := by
  obtain ⟨B,h⟩ := shifted_sparse f ht
  exact dense_of_summable (summable ht h)

end Erdos1206.ProgressionSparse
