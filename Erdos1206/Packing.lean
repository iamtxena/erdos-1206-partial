import Erdos1206.Blocks

/-!
Pack two shapes of dilated cube collisions, then recurse on multiples
of 27. In this file P is any predicate meeting every dilate of both
shapes. We apply the estimate to the complement of a cube-Sidon set.
-/
namespace Erdos1206
open Blocks

/-- Count integers in (N/120,N/12] that are not divisible by three. -/
def packingSize (N : Nat) := (2*(N/12)+2)/3 - (2*(N/120)+2)/3

private def scale (N k : Nat) :=
  let j := k + (2*(N/120)+2)/3
  3*(j/2) + 1 + j%2

private theorem scale_bounds {N k : Nat} (hk : k < packingSize N) :
    N < 120*scale N k ∧ 12*scale N k ≤ N ∧ scale N k % 3 ≠ 0 := by
  unfold packingSize at hk
  simp only [scale]
  omega

-- The powers of 3 dividing i, 9i, 10i, 12i separate all but i and 10i.
-- The ratio of any two scales is strictly below 10.
private theorem scale_inj {N k l x : Nat} (hk : k < packingSize N) (hl : l < packingSize N)
    (hx : x = scale N k ∨ x = 9*scale N k ∨ x = 10*scale N k ∨ x = 12*scale N k)
    (hy : x = scale N l ∨ x = 9*scale N l ∨ x = 10*scale N l ∨ x = 12*scale N l) :
    k = l := by
  have := scale_bounds hk
  have := scale_bounds hl
  have he : scale N k = scale N l := by omega
  simp only [scale] at he
  omega

namespace Packing

def Hits (P : Nat → Prop) : Prop :=
  (∀ i, 0 < i → P i ∨ P (9*i) ∨ P (10*i) ∨ P (12*i)) ∧
  (∀ j, 0 < j → P (51*j) ∨ P (64*j) ∨ P (75*j) ∨ P (82*j))

private def first (N x : Nat) :=
  ∃ i, 12*i ≤ N ∧ i % 3 ≠ 0 ∧ (x = i ∨ x = 9*i ∨ x = 10*i ∨ x = 12*i)

private def valid (N j : Nat) :=
  N < 612*j ∧ 82*j ≤ N ∧ j%3 ≠ 0 ∧ j%4 ≠ 0 ∧ j%5 ≠ 0

private def second (N x : Nat) :=
  ∃ j, valid N j ∧ (x = 51*j ∨ x = 64*j ∨ x = 75*j ∨ x = 82*j)

-- In the second shape all vertices exceed N/12. Those divisible by
-- three have valuation one and are not divisible by four. The others
-- are not divisible by five.
private theorem separate {N x : Nat} (h : first N x) (h' : second N x) : False := by
  obtain ⟨i,hi,hi',he⟩ := h
  obtain ⟨j,⟨h1,h2,h3,h4,h5⟩,he'⟩ := h'
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with he' | he' | he' | he' <;> omega

private theorem unique {N x j k : Nat} (hj : valid N j) (hk : valid N k)
    (he : x = 51*j ∨ x = 64*j ∨ x = 75*j ∨ x = 82*j)
    (he' : x = 51*k ∨ x = 64*k ∨ x = 75*k ∨ x = 82*k) : j = k := by
  let recover (x : Nat) :=
    if x%3 = 0 then (if x%5 = 0 then x/75 else x/51)
    else (if x%8 = 0 then x/64 else x/82)
  have aux (i : Nat) (hi : valid N i)
      (hx : x = 51*i ∨ x = 64*i ∨ x = 75*i ∨ x = 82*i) : recover x = i := by
    obtain ⟨_,_,h3,h4,h5⟩ := hi
    clear he he' hj hk
    unfold recover
    rcases hx with rfl | rfl | rfl | rfl
    · rw [ite_eq_left (by omega),ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (by omega),ite_eq_left (by omega)]; omega
    · rw [ite_eq_left (by omega),ite_eq_left (by omega)]; omega
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]; omega
  exact (aux j hj he).symm.trans (aux k hk he')

def extra (N : Nat) := (N/4920-(N/36720+1))*24

private theorem scales (N : Nat) : Many (valid N) (extra N) := by
  let R (i : Nat) := 0 < i ∧ i ≤ 60 ∧ i%3 ≠ 0 ∧ i%4 ≠ 0 ∧ i%5 ≠ 0
  have hr : Many R 24 := by
    refine ⟨[1,2,7,11,13,14,17,19,22,23,26,29,31,34,37,38,41,43,46,47,49,53,58,59],
      by decide,by decide,?_⟩
    unfold R
    decide
  let L := N/36720+1
  let u := N/4920-L
  have hb : Many (fun i => L ≤ i ∧ i < L+u) u :=
    ⟨List.range' L u,List.nodup_range',by simp,fun _ hi => List.mem_range'_1.mp hi⟩
  apply (prod hb hr).map (fun v => 60*v.1+v.2)
  · rintro ⟨i,r⟩ ⟨hi,hr⟩
    simp only [valid,R,u,L] at hi hr ⊢
    omega
  · rintro ⟨i,r⟩ ⟨_,hr⟩ ⟨j,s⟩ ⟨_,hs⟩ he
    simp only [R] at hr hs he
    congr 1 <;> omega

private theorem layer {P : Nat → Prop} (hp : Hits P) (N : Nat) :
    Many (fun x => 0 < x ∧ x ≤ N ∧ P x ∧ x%27 ≠ 0) (packingSize N + extra N) := by
  have ha : Many (fun x => first N x ∧ P x) (packingSize N) := by
    have pick (k : Nat) : ∃ x, (x = scale N k ∨ x = 9*scale N k ∨ x = 10*scale N k ∨
        x = 12*scale N k) ∧ P x := by
      rcases hp.1 (scale N k) (by simp only [scale]; omega) with h | h | h | h <;>
        exact ⟨_,by omega,h⟩
    have hi : Many (fun k => k < packingSize N) (packingSize N) :=
      ⟨List.range _,List.nodup_range,by simp,fun _ h => List.mem_range.mp h⟩
    apply hi.map (fun k => Classical.choose (pick k))
    · intro k hk
      obtain ⟨_,hl,hm⟩ := scale_bounds hk
      exact ⟨⟨_,hl,hm,(Classical.choose_spec (pick k)).1⟩,(Classical.choose_spec (pick k)).2⟩
    · intro k hk l hl he
      apply scale_inj hk hl (Classical.choose_spec (pick k)).1
      rw [he]
      exact (Classical.choose_spec (pick l)).1
  have hb : Many (fun x => second N x ∧ P x) (extra N) := by
    have pick (j : Nat) : ∃ x, valid N j →
        (x = 51*j ∨ x = 64*j ∨ x = 75*j ∨ x = 82*j) ∧ P x := by
      by_cases h : valid N j
      · rcases hp.2 j (by unfold valid at h; omega) with h | h | h | h <;>
          exact ⟨_,fun _ => ⟨by omega,h⟩⟩
      · exact ⟨0,fun h' => False.elim (h h')⟩
    apply (scales N).map (fun j => Classical.choose (pick j))
    · intro j hj
      exact ⟨⟨j,hj,(Classical.choose_spec (pick j) hj).1⟩,(Classical.choose_spec (pick j) hj).2⟩
    · intro j hj k hk he
      apply unique hj hk (Classical.choose_spec (pick j) hj).1
      rw [he]
      exact (Classical.choose_spec (pick k) hk).1
  apply (combine ha hb (fun _ hx hy => separate hx.1 hy.1)).mono (Nat.le_refl _)
  rintro x (⟨⟨i,hi,hi',he⟩,hp⟩ | ⟨⟨j,hj,he⟩,hp⟩)
  · exact ⟨by omega,by omega,hp,by omega⟩
  · unfold valid at hj
    exact ⟨by omega,by omega,hp,by omega⟩

def size (N : Nat) : Nat :=
  if N = 0 then 0 else packingSize N + extra N + size (N/27)
termination_by N
decreasing_by omega

theorem packed {P : Nat → Prop} (hp : Hits P) (N : Nat) :
    Many (fun x => 0 < x ∧ x ≤ N ∧ P x) (size N) := by
  induction N using Nat.strongRecOn generalizing P with
  | ind N ih =>
    rw [size]
    split
    · exact ⟨[],by simp⟩
    have ht : Hits (fun x => P (27*x)) := by
      constructor
      · intro i hi
        have h := hp.1 (27*i) (by omega)
        simpa only [Nat.mul_left_comm 27] using h
      · intro i hi
        have h := hp.2 (27*i) (by omega)
        simpa only [Nat.mul_left_comm 27] using h
    have hr : Many (fun x => 0 < x ∧ x ≤ N ∧ P x ∧ x%27 = 0) (size (N/27)) := by
      apply (ih (N/27) (by omega) ht).map (fun x => 27*x)
      · exact fun _ hx => ⟨by omega,by omega,hx.2.2,by omega⟩
      · intros; omega
    apply (combine (layer hp N) hr (fun _ hx hy => hx.2.2.2 hy.2.2.2)).mono (Nat.le_refl _)
    rintro x (h | h) <;> exact ⟨h.1,h.2.1,h.2.2.1⟩

private theorem contribution (N : Nat) :
    20409*N ≤ 362440*(packingSize N + extra N) + 20409*(N/27) + 19000000 := by
  unfold packingSize extra
  omega

theorem size_lower (N : Nat) :
    20409*N ≤ 362440*size N + 19000000*(N.log2+1) := by
  have aux (k n : Nat) (h : n < 27^k) : 20409*n ≤ 362440*size n + 19000000*k := by
    induction k generalizing n with
    | zero => rw [Nat.pow_zero] at h; omega
    | succ k ih =>
      by_cases hz : n = 0
      · omega
      rw [size,ite_eq_right hz]
      rw [Nat.pow_succ] at h
      have h1 := ih (n/27) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 27)).mpr h)
      have h2 := contribution n
      exact Nat.le_trans h2 (by grind)
  exact aux _ _ (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_left (by decide) _))

end Packing
end Erdos1206
