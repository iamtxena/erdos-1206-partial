import Erdos1206.Density

/-!
A summable set B occupies o(X / log X) places along a subsequence
of dyadic prefixes. There is a finite proof with floor sums only.
-/
namespace Erdos1206.Dyadic
open Density Classical

-- The potential of a list at X is twice its weight minus the number
-- of its entries in [1,X], including repetitions.
private def phi (X : Nat) (l : List Nat) :=
  (l.map fun d => 2*(X/d) - 1).sum

private theorem upper (X : Nat) (l : List Nat) : phi X l ≤ 2*weight X l := by
  induction l with
  | nil => simp [phi,weight]
  | cons d l ih =>
    simp only [phi,weight,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem step (X : Nat) (l : List Nat) :
    2*phi X l + (l.filter fun d => 0 < d ∧ d ≤ X).length ≤ phi (2*X) l := by
  induction l with
  | nil => simp [phi]
  | cons d l ih =>
    have h : 2*(X/d) ≤ 2*X/d := by
      by_cases hz : d = 0
      · simp [hz]
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self X d)
    simp only [phi,List.map_cons,List.sum_cons] at ih ⊢
    rw [List.filter_cons]
    split
    · next hu =>
      have hd : 0 < d ∧ d ≤ X := of_decide_eq_true hu
      have := (Nat.le_div_iff_mul_le hd.1).mpr (show 1*d ≤ X by omega)
      rw [List.length_cons]
      omega
    · omega

-- On n consecutive scales starting at n, the normalized potential
-- gains at least 1/(4s) if the alleged lower bound holds throughout.
private theorem gain {s n : Nat} (hn : 0 < n) (l : List Nat)
    (h : ∀ j, n ≤ j → j < 2*n → 2*phi (2^j) l * (s*j) + 2^j ≤ phi (2^(j+1)) l * (s*j)) :
    4*s*(2^n*phi (2^n) l) + 2^(2*n) ≤ 4*s*phi (2^(2*n)) l := by
  have aux (i : Nat) (hi : i ≤ n) :
      4*s*n*(2^i*phi (2^n) l) + i*2^(n+i) ≤ 4*s*n*phi (2^(n+i)) l := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hu := ih (by omega)
      let j := n+i
      have h1 := h j (by unfold j; omega) (by unfold j; omega)
      have hd : 2*phi (2^j) l ≤ phi (2^(j+1)) l := by
        rw [Nat.pow_succ']
        exact Nat.le_trans (Nat.le_add_right _ _) (step (2^j) l)
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hd
      rw [hv,Nat.add_mul] at h1
      have h2 := Nat.mul_le_mul_left v
        (Nat.mul_le_mul_left s (show j ≤ 2*n by unfold j; omega))
      change 4*s*n*(2^i*phi (2^n) l) + i*2^j ≤ 4*s*n*phi (2^j) l at hu
      change 4*s*n*(2^(i+1)*phi (2^n) l) + (i+1)*2^(j+1) ≤ 4*s*n*phi (2^(j+1)) l
      rw [hv,Nat.pow_succ 2 i,Nat.pow_succ 2 j]
      grind
  have hu := aux n (Nat.le_refl _)
  rw [show n+n = 2*n by omega] at hu
  apply Nat.le_of_mul_le_mul_left _ hn
  grind

/-- The last exponent needed to force one small prefix. -/
def last (C s J : Nat) := 2^(8*s*C+1)*(J+1)

/-- The finite version uses only one covering list and one terminal weight. -/
theorem thin_upto {B : Nat → Prop} {C : Nat} (s J : Nat)
    (hb : ∃ l, (∀ b, B b → b ≤ 2^last C s J → b ∈ l) ∧
      weight (2^last C s J) l ≤ C*2^last C s J) :
    ∃ j, J ≤ j ∧ j ≤ last C s J ∧ s*j*(points B (2^j)).length < 2^j := by
  apply Classical.byContradiction
  intro hn
  let t := 8*s*C+1
  let u := J+1
  let z := 2^t*u
  obtain ⟨l,hl,hw⟩ := hb
  change weight (2^z) l ≤ C*2^z at hw
  have low (j : Nat) (hj : J ≤ j) (hle : j ≤ z) :
      2*phi (2^j) l * (s*j) + 2^j ≤ phi (2^(j+1)) l * (s*j) := by
    have hu : 2^j ≤ s*j*(points B (2^j)).length :=
      Nat.le_of_not_gt (fun h => hn ⟨j,hj,hle,h⟩)
    have hs : points B (2^j) ⊆ l.filter (fun d => 0 < d ∧ d ≤ 2^j) := by
      intro d hd
      obtain ⟨hp,hq,hb⟩ := mem.mp hd
      exact List.mem_filter.mpr ⟨hl d hb (Nat.le_trans hq (Nat.pow_le_pow_right (by decide) hle)),
        decide_eq_true ⟨hp,hq⟩⟩
    have h1 := Nat.mul_le_mul_left (s*j) ((nodup _ _).length_le_of_subset hs)
    have h2 := Nat.mul_le_mul_right (s*j) (step (2^j) l)
    rw [Nat.pow_succ']
    grind
  have grow (i : Nat) (hi : i ≤ t) :
      i*2^(2^i*u) ≤ 4*s*phi (2^(2^i*u)) l := by
    induction i with
    | zero => simp
    | succ i ih =>
      let n := 2^i*u
      have hp : 0 < n := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
      have hle : J ≤ n := Nat.le_trans (Nat.le_succ J)
        (Nat.le_mul_of_pos_left u (Nat.pow_pos (by decide)))
      have hhi : 2*n ≤ z := by
        have h1 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
        rw [Nat.pow_succ',Nat.mul_assoc] at h1
        exact h1
      have h1 := gain (s := s) hp l (fun j hj hj' => low j (by omega) (by omega))
      have h2 := Nat.mul_le_mul_left (2^n) (ih (by omega))
      change 2^n*(i*2^n) ≤ 2^n*(4*s*phi (2^n) l) at h2
      rw [Nat.pow_succ',Nat.mul_assoc]
      change (i+1)*2^(2*n) ≤ 4*s*phi (2^(2*n)) l
      rw [show 2*n = n+n by omega,Nat.pow_add] at h1 ⊢
      grind
  have h1 : t*2^z ≤ 4*s*phi (2^z) l := grow t (Nat.le_refl _)
  have h2 := Nat.mul_le_mul_left (4*s) (upper (2^z) l)
  have h3 := Nat.mul_le_mul_left (8*s) hw
  have h4 : 0 < 2^z := Nat.pow_pos (by decide)
  unfold t at h1
  grind

/-- Arbitrarily late prefixes at which the whole set B costs strictly
less than 2^j/(s*j) deletions. -/
theorem thin {B : Nat → Prop} {C : Nat} (hb : Budget B C) (s J : Nat) :
    ∃ j, J ≤ j ∧ s*j*(points B (2^j)).length < 2^j := by
  obtain ⟨j,hj,_,hs⟩ := thin_upto (B := B) (C := C) s J (hb _ (Nat.pow_pos (by decide)))
  exact ⟨j,hj,hs⟩

end Erdos1206.Dyadic
