import Erdos1206.Powers

/-! Disjoint dilations of the three representations of 3367 as a cube difference. -/
namespace Erdos1206
open Sieve Powers

def triple3367 (t : Nat) := [2*t,15*t,9*t,16*t,33*t,34*t]

namespace Triples

def params : List (Nat × Nat) := [(2,3),(3,2),(5,1),(11,1),(17,1)]

def Allowed (t : Nat) := 0 < t ∧ ∀ z ∈ params, val z.1 t % (2*z.2) < z.2

private def coeff := [2,15,9,16,33,34]

private theorem valid {z : Nat × Nat} (hz : z ∈ params) : Prime z.1 := by
  have check : ∀ w ∈ params, 1 < w.1 ∧
      ∀ d ∈ List.range (w.1+1), d ∣ w.1 → d = 1 ∨ d = w.1 := by decide
  obtain ⟨hp,h⟩ := check z hz
  exact ⟨hp,fun d hd => h d (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd))) hd⟩

private def exactAt (p a j : Nat) := p^j ∣ a ∧ ¬ p^(j+1) ∣ a
private instance (p a j : Nat) : Decidable (exactAt p a j) := by unfold exactAt; infer_instance

private theorem certificate :
    ∀ a ∈ coeff, ∀ b ∈ coeff, a ≠ b →
      ∃ z ∈ params, ∃ i ∈ [0,1], (exactAt z.1 a i ∧ exactAt z.1 b (i+z.2)) ∨
                                   (exactAt z.1 b i ∧ exactAt z.1 a (i+z.2)) := by
  decide

private theorem value {p a j : Nat} (hp : Prime p) (ha : 0 < a) (hj : exactAt p a j) :
    val p a = j := by
  obtain ⟨b,hb,_,hnb⟩ := Powers.split hp ha
  have h (u v : Nat) (hu : p^u ∣ a) (hv : a = p^v*b) : u ≤ v := by
    apply Nat.le_of_not_gt
    intro he
    have d := Nat.dvd_trans (Nat.pow_dvd_pow p (show v+1 ≤ u from he)) hu
    rw [hv,Nat.pow_succ] at d
    exact hnb (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by have := hp.1; omega)) d)
  apply Nat.le_antisymm _ (h j _ hj.1 hb)
  apply Nat.le_of_not_gt
  intro e
  exact hj.2 (Nat.dvd_trans (Nat.pow_dvd_pow p e) ⟨b,hb⟩)

/-- For explicit scales only the exact exponents at the five primes
in the certificate need to be exhibited. -/
private theorem allowed_of_exponents {t : Nat} (indices : List Nat) (ht : 0 < t)
    (h : ∀ z ∈ params, ∃ i ∈ indices, exactAt z.1 t i ∧ i % (2*z.2) < z.2) :
    Allowed t := by
  refine ⟨ht,?_⟩
  intro z hz
  obtain ⟨i,_,hi,he⟩ := h z hz
  rwa [value (valid hz) ht hi]

theorem allowed_25 : Allowed 25 := allowed_of_exponents [0,2] (by decide) (by decide)
theorem allowed_64 : Allowed 64 := allowed_of_exponents [0,6] (by decide) (by decide)

theorem rejects_36 : ¬ Allowed 36 := by
  have hm : (3,2) ∈ params := by decide
  have h : val 3 36 = 2 := value (valid hm) (by decide) (by decide)
  intro a
  have hh : val 3 36 % 4 < 2 := a.2 (3,2) hm
  rw [h] at hh
  omega

private theorem separate {z : Nat × Nat} {t u a b i : Nat}
    (ht : Allowed t) (hu : Allowed u) (ha : 0 < a) (hb : 0 < b)
    (hz : z ∈ params) (h : exactAt z.1 a i ∧ exactAt z.1 b (i+z.2))
    (eq : a*t = b*u) : False := by
  have e := congrArg (val z.1) eq
  have hp := valid hz
  rw [Powers.add hp ha ht.1,Powers.add hp hb hu.1,value hp ha h.1,value hp hb h.2] at e
  have f : val z.1 t = z.2 + val z.1 u := by omega
  have lo := ht.2 z hz
  have hi := hu.2 z hz
  rw [f,← Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega :
      z.2 + val z.1 u % (2*z.2) < 2*z.2)] at lo
  omega

theorem unique {t u n : Nat} (ht : Allowed t) (hu : Allowed u)
    (hx : n ∈ triple3367 t) (hy : n ∈ triple3367 u) : t = u := by
  change n ∈ coeff.map (fun x => x*t) at hx
  change n ∈ coeff.map (fun x => x*u) at hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hy
  have pos : ∀ x ∈ coeff, 0 < x := by decide
  by_cases e : a = b
  · subst b
    exact Nat.eq_of_mul_eq_mul_left (pos a ha) he.symm
  obtain ⟨z,hz,i,_,h|h⟩ := certificate a ha b hb e
  · exact False.elim (separate ht hu (pos a ha) (pos b hb) hz h he.symm)
  · exact False.elim (separate hu ht (pos b hb) (pos a ha) hz h he)

/-- The half-period valuation conditions make all six bases
distinct across every positive scale on the list. -/
theorem disjoint {T : List Nat} (hd : T.Nodup) (h : ∀ t ∈ T, Allowed t) :
    (T.flatMap triple3367).Nodup := by
  induction T with
  | nil => simp
  | cons t T ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have ht := h t (.head _)
    have hT : ∀ u ∈ T, Allowed u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih hd hT,?_⟩
    · have hp := ht.1
      simp [triple3367]
      omega
    · rintro x hx _ hy rfl
      obtain ⟨u,hu,hy⟩ := List.mem_flatMap.mp hy
      exact hn (unique ht (hT u hu) hx hy ▸ hu)

end Triples
end Erdos1206
