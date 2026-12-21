import Erdos1206.Sieve
import Erdos1206.Rulings

/-!
The local progression used in the second moment calculation. When m = 36d
and M = 6d, substitute (1 + Mu, Mv) into the integral binary quadratic F.
After removing the common residue and dividing by m, the resulting function
of v permutes every prime power for p | d and p ∤ F.b/3.
-/
namespace Erdos1206.Fibre
open Rulings Sieve

def poly (F : Bin) (d c e t u v : Int) :=
  c + e*u + t*v + d*val F (u,v)

theorem expand {F : Bin} {d c e t r : Int}
    (ha : F.a = 3*e) (hb : F.b = 3*t) (hc : F.a = r + 36*d*c) (u v : Int) :
    val F (1+6*d*u,6*d*v) = r + 36*d*poly F d c e t u v := by
  simp only [poly,val]
  grind

private theorem unit {p : Nat} {t d : Int} (hp : Prime p)
    (ht : ¬ (p:Int) ∣ t) (hd : (p:Int) ∣ d) (z : Int) :
    Nat.Coprime p (t+d*z).natAbs := by
  apply (hp.2 _ (Nat.gcd_dvd_left p (t+d*z).natAbs)).resolve_right
  intro he
  have g := Nat.gcd_dvd_right p (t+d*z).natAbs
  rw [he] at g
  have h : (p:Int) ∣ t+d*z :=
    Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using g)
  have := Int.dvd_sub h (Int.dvd_mul_of_dvd_left hd (c := z))
  exact ht (by simpa using this)

variable {p : Nat} {t d : Int}

theorem congr_iff (hp : Prime p) (ht : ¬ (p:Int) ∣ t) (hd : (p:Int) ∣ d)
    (F : Bin) (c e u v w : Int) (k : Nat) :
    poly F d c e t u v % (↑(p^k) : Int) = poly F d c e t u w % (↑(p^k) : Int) ↔
      v % (↑(p^k) : Int) = w % (↑(p^k) : Int) := by
  let z := 2*F.b*u + F.c*(v+w)
  have eq : poly F d c e t u v - poly F d c e t u w = (v-w)*(t+d*z) := by
    simp only [poly,val,z]
    grind
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero
    (m := v) (k := w),eq]
  constructor
  · intro h
    have hh := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero h)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
    apply Int.emod_eq_zero_of_dvd
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    exact ((unit hp ht hd z).pow_left k).dvd_of_dvd_mul_right hh
  · exact fun h => Int.emod_eq_zero_of_dvd
      (Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h))

private theorem onto {n : Nat} (hn : 0 < n) (f : Nat → Int)
    (hinj : ∀ i j : Nat, i < n → j < n → f i % n = f j % n → i = j)
    (a : Int) : ∃ i : Nat, i < n ∧ f i % n = a % n := by
  let g := fun x : Int => (x % n).toNat
  have hg (x : Int) : (g x : Int) = x % n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have small (x : Int) : g x ∈ List.range n := by
    apply List.mem_range.mpr
    have := Int.emod_lt_of_pos x (show (0:Int) < n by omega)
    have := hg x
    omega
  let l := (List.range n).map (fun i => g (f i))
  have hl : l.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt h
    simp only [l,List.length_map,List.length_range] at hi hj
    simp only [l,List.getElem_map,List.getElem_range] at h
    exact (Nat.ne_of_lt lt) (hinj i j hi hj (by rw [← hg,← hg,h]))
  have mem : g a ∈ l := by
    apply Classical.byContradiction
    intro hh
    have nd := List.nodup_cons.mpr (And.intro hh hl)
    have sub : g a :: l ⊆ List.range n := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact small _
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        exact small _
    have := nd.length_le_of_subset sub
    simp [l] at this
    omega
  obtain ⟨i,hi,he⟩ := List.mem_map.mp mem
  exact ⟨i,List.mem_range.mp hi,by rw [← hg,← hg,he]⟩

/-- Each target residue has a unique preimage among 0,...,p^k-1,
even for p = 2 or p = 3. -/
theorem permutation (hp : Prime p) (ht : ¬ (p:Int) ∣ t) (hd : (p:Int) ∣ d)
    (F : Bin) (c e u a : Int) (k : Nat) :
    ∃ i : Nat, i < p^k ∧ poly F d c e t u i % (↑(p^k) : Int) = a % (↑(p^k) : Int) ∧
      ∀ j : Nat, j < p^k → poly F d c e t u j % (↑(p^k) : Int) = a % (↑(p^k) : Int) → j = i := by
  let f (i : Nat) := poly F d c e t u i
  have inj (i j : Nat) (hi : i < p^k) (hj : j < p^k)
      (h : f i % (↑(p^k) : Int) = f j % (↑(p^k) : Int)) : i = j := by
    have he := (congr_iff hp ht hd F c e u i j k).mp h
    rwa [← Int.natCast_emod,← Int.natCast_emod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
      Int.natCast_inj] at he
  obtain ⟨i,hi,he⟩ := onto (n := p^k) (Nat.pow_pos (by have := hp.1; omega)) f inj a
  exact ⟨i,hi,he,fun j hj he' => inj j i hj hi (he'.trans he.symm)⟩

end Erdos1206.Fibre
