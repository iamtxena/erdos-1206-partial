import Erdos1206.PrimeCoupling

/-!
Prime witnesses to failure of closure. A certificate at a prime
propagates to its multiples. Accumulating one maximum along the
prime factor list is sufficient to exclude all child divisors.
-/
namespace Erdos1206.PrefixTree.PrimeEscape
open Sieve Collisions RowExcess PrimeCoupling
variable {N p b t d u : Nat} {c : Nat → Nat}

/-- Either the coordinate p already violates roughness, or there
is a row through b witnessing failure of closure at p. -/
def Valid (p b : Nat) : Prop := p*p ≤ b ∨ ¬Sealed b p

theorem descends (pu : 0 < u) (le : u*b ≤ N) (sealedRows : Sealed N (u*p)) :
    Sealed b p := by
  intro q g x hx y hy ne dx dy z hz
  have good : Good N (Narrow.dil u q) := by
    obtain ⟨a,r,s,l,m,e⟩ := g
    exact ⟨Nat.mul_pos pu a,Nat.mul_lt_mul_of_pos_left r pu,Nat.mul_le_mul_left u s,
      Nat.mul_lt_mul_of_pos_left l pu,Nat.le_trans (Nat.mul_le_mul_left u m) le,
      by simp [Narrow.dil,Nat.mul_pow,← Nat.mul_add,e]⟩
  have mem {v : Nat} (h : v ∈ support q) : u*v ∈ support (Narrow.dil u q) :=
    (List.mem_map (f := (u*·)) (l := support q)).mpr ⟨v,h,rfl⟩
  exact (Nat.mul_dvd_mul_iff_left pu).mp
    (sealedRows _ good _ (mem hx) _ (mem hy) (fun e => ne (Nat.eq_of_mul_eq_mul_left pu e))
      (Nat.mul_dvd_mul (Nat.dvd_refl u) dx) (Nat.mul_dvd_mul (Nat.dvd_refl u) dy) _ (mem hz))

theorem exclude (pr : Prime p) (ok : Valid p b) (le : u*b ≤ N) :
    ¬Node N (u*p) := by
  intro node
  have pu := Nat.pos_of_mul_pos_right node.pos
  rcases ok with r|escape
  · have m : p ≤ N/(u*p) := (Nat.le_div_iff_mul_le node.pos).mpr (by
      rw [Nat.mul_comm p, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ r) le)
    have h := (node.rough p (Nat.lt_trans Nat.zero_lt_one pr.1) m).symm.eq_one_of_dvd
      (Nat.dvd_mul_left p u)
    exact Nat.ne_of_gt pr.1 h
  exact escape (descends pu le node.closedRows)

/-- Factors are stored newest first. Correctness does not require
the factors to be ordered, nor the prime costs to be monotone. -/
def budget (c : Nat → Nat) : List Nat → Nat
  | [] => 1
  | q :: L => max (c q) (q * budget c L)

theorem divisor {L : List Nat} (pr : ∀ q ∈ L, Prime q)
    (ht : 1 < t) (dv : t ∣ L.prod) :
    ∃ p ∈ L, ∃ u, t = u*p ∧ u*c p ≤ budget c L := by
  induction L generalizing t with
  | nil => simp at dv; omega
  | cons q L ih =>
    have prime := pr q (.head _)
    have pos := Nat.lt_trans Nat.zero_lt_one prime.1
    have tail : ∀ s ∈ L, Prime s := fun s hs => pr s (.tail _ hs)
    rw [List.prod_cons] at dv
    obtain ⟨k,e⟩ := dv
    have qdv : q ∣ t*k := e ▸ Nat.dvd_mul_right q L.prod
    rcases prime.split qdv with h|h
    · obtain ⟨v,rfl⟩ := h
      rw [Nat.mul_assoc] at e
      have sub : v ∣ L.prod := ⟨k,Nat.eq_of_mul_eq_mul_left pos e⟩
      by_cases small : v = 1
      · exact ⟨q,.head _,1,by simp [small],by rw [Nat.one_mul,budget]; exact Nat.le_max_left _ _⟩
      have pv := Nat.pos_of_mul_pos_left (show 0 < q*v by omega)
      obtain ⟨p,hp,u,rfl,b⟩ := ih tail (by omega) sub
      exact ⟨p,.tail _ hp,q*u,(Nat.mul_assoc ..).symm,
        Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left q b)
          (Nat.le_max_right (c q) (q*budget c L))⟩
    obtain ⟨v,rfl⟩ := h
    rw [Nat.mul_left_comm] at e
    have sub : t ∣ L.prod := ⟨v,Nat.eq_of_mul_eq_mul_left pos e⟩
    obtain ⟨p,hp,u,rfl,b⟩ := ih tail ht sub
    exact ⟨p,.tail _ hp,u,rfl,Nat.le_trans b (Nat.le_trans
      (Nat.le_mul_of_pos_left _ pos) (Nat.le_max_right (c q) (q*budget c L)))⟩

theorem outside_of_budget {L : List Nat} (pr : ∀ p ∈ L, Prime p ∧ Valid p (c p))
    (ran : 0 < L.prod ∧ L.prod ≤ N) (le : budget c L ≤ N) :
    L.prod ∈ outside N := by
  refine mem_outside.mpr ⟨ran.1,ran.2,?_⟩
  intro t ht dv
  have child := mem_children.mp ht
  obtain ⟨p,hp,u,rfl,b⟩ := divisor (c := c) (fun q h => (pr q h).1) child.2.1 dv
  exact exclude (pr p hp).1 (pr p hp).2 (Nat.le_trans b le) child.1

theorem bound {D : List Nat} (Y : Nat → Nat) (fac : Nat → List Nat)
    (nd : D.Nodup) (ran : ∀ d ∈ D, 0 < d ∧ d ≤ N)
    (factors : ∀ d ∈ D, (fac d).prod = d ∧
      (∀ p ∈ fac d, Prime p ∧ Valid p (c p)) ∧ budget c (fac d) ≤ N)
    (cut : ∀ d ∈ D, Y d ≤ N ∧ FiniteSlices.RoughPart (Y d - 1) d) :
    Half.sum D (fun d => gain (Y d) (N/d)) ≤ loss best N := by
  apply outside_bound Y nd _ cut
  intro d hd
  obtain ⟨e,pr,le⟩ := factors d hd
  rw [← e]
  exact outside_of_budget pr (by rw [e]; exact ran d hd) le

theorem thirteen : Valid 13 39 := by
  right
  intro s
  let q : Quad := ⟨17,39,26,36⟩
  have g : Good 39 q := by unfold Good q; decide
  have h := s q g 26 (by unfold support q; decide) 39 (by unfold support q; decide)
    (by decide) (by decide) (by decide) 17 (by unfold support q; decide)
  exact (by decide : ¬13 ∣ 17) h

end Erdos1206.PrefixTree.PrimeEscape
