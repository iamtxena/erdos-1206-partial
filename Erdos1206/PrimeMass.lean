import Erdos1206.PrimeCoupling
import Erdos1206.Normalized

/-!
The mass of the prime losses up to a finite height. A common period D
represents η_y by freq y D / D. The other denominator B clears h(h+1).
The error estimate here works on arbitrary ambient prefixes, in particular
on any subsequence approaching the upper density.
-/
namespace Erdos1206.PrefixTree.PrimeMass
open Sieve Density FiniteSlices RoughFrequency GlobalDensity GlobalDensity.PrimeLayers
open Classical
noncomputable section

variable {D H y p h N : Nat}

theorem freq_zero (D : Nat) : freq 0 D = D := by
  have e : points (RoughPart 0) D = List.range' 1 D := by
    apply List.filter_eq_self.mpr
    intro x _
    exact decide_eq_true (fun _ hp _ => Nat.lt_trans Nat.zero_lt_one hp.1)
  rw [freq,e,List.length_range']

/-- The factors 1 - 1/p, without choosing representatives of rational numbers. -/
theorem freq_step (hp : Prime p) (per : Period p D) :
    p * freq p D = (p-1) * freq (p-1) D := by
  have f (z X : Nat) : RoughSums.total z (fun _ => 1) X = freq z X := by
    change Half.sum _ (fun _ => 1) = _
    rw [Half.const,Nat.mul_one]; rfl
  have a := RoughSums.step hp (fun _ => 1) (p*D)
  have oldPer : Period (p-1) D :=
    fun q hq b => per q hq (Nat.le_trans b (Nat.sub_le _ _))
  have pos := Nat.lt_trans Nat.zero_lt_one hp.1
  rw [f,f,f,Nat.mul_div_cancel_left _ pos,freq_mul per,freq_mul oldPer] at a
  rw [Nat.sub_mul,Nat.one_mul,a,Nat.add_sub_cancel]

theorem freq_flat (hp : ¬Prime (y+1)) (D : Nat) : freq (y+1) D = freq y D := by
  simp only [freq,(RoughSums.unchanged hp).1]

/-- Count a complete period on either side of the endpoint N/h. -/
theorem endpoint (pos : 0 < D) (per : Period y D) (ph : 0 < h) (N : Nat) :
    N * freq y D ≤ h * D * (freq y (N/h) + freq y D) ∧
    h * D * freq y (N/h) ≤ (N + h * D) * freq y D := by
  let k := N/h/D
  have lo : k*D ≤ N/h := Nat.div_mul_le_self _ _
  have hi : N < h*D*(k+1) := by
    simp only [k,Nat.div_div_eq_div_mul]
    exact Nat.lt_mul_div_succ N (Nat.mul_pos ph pos)
  have lo' : h*D*k ≤ N := by
    simp only [k,Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have fl := freq_mono lo y
  rw [freq_mul per] at fl
  have fu : freq y (N/h) ≤ freq y ((k+1)*D) :=
    freq_mono (by rw [Nat.mul_comm]; exact Nat.le_of_lt (Nat.lt_mul_div_succ _ pos)) _
  rw [freq_mul per] at fu
  constructor
  · refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) ?_
    rw [Nat.mul_assoc (h*D),Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right fl _)
  · refine Nat.le_trans (Nat.mul_le_mul_left _ fu) ?_
    rw [← Nat.mul_assoc,Nat.mul_succ]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right lo' _)

def bucket (y N h : Nat) :=
  ((points (RoughPart y) N).filter (fun d => decide (N/d = h))).length

private theorem cover (y N : Nat) (ph : 0 < h) :
    freq y (N/h) ≤ bucket y N h + freq y (N/(h+1)) := by
  let A := (points (RoughPart y) N).filter (fun d => decide (N/d = h))
  change (points _ _).length ≤ A.length + (points _ _).length
  rw [← List.length_append]
  apply (Density.nodup _ _).length_le_of_subset
  intro d hd
  obtain ⟨l,u,r⟩ := Density.mem.mp hd
  have a : h ≤ N/d :=
    (Nat.le_div_iff_mul_le l).mpr (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le ph).mp u)
  rw [List.mem_append]
  by_cases e : N/d = h
  · exact Or.inl (List.mem_filter.mpr ⟨Density.mem.mpr
      ⟨l,Nat.le_trans u (Nat.div_le_self _ _),r⟩,decide_eq_true e⟩)
  exact Or.inr (Density.mem.mpr ⟨l,(Nat.le_div_iff_mul_le (Nat.succ_pos h)).mpr
    (by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le l).mp (by omega)),r⟩)

/-- The bucket contains at least (N/(h(h+1)D) - 2) complete periods'
worth of rough numbers. The uniform error below uses h ≤ H. -/
theorem bucket_lower (pos : 0 < D) (per : Period y D)
    (ph : 0 < h) (bh : h ≤ H) (N : Nat) :
    (N - 2 * (H*(H+1)) * D) * freq y D ≤ h*(h+1)*D * bucket y N h := by
  have a := Nat.mul_le_mul_left (h+1) (endpoint pos per ph N).1
  have b := Nat.mul_le_mul_left h (endpoint pos per (Nat.succ_pos h) N).2
  have c := Nat.mul_le_mul_left (h*(h+1)*D) (cover y N ph)
  have e : (h+1)*(h*D) = h*(h+1)*D := by ac_rfl
  rw [← Nat.mul_assoc (h+1) (h*D),e,Nat.mul_add,Nat.succ_mul] at a
  rw [← Nat.mul_assoc h ((h+1)*D),← Nat.mul_assoc,Nat.add_mul,Nat.mul_add h (N * _),
    ← Nat.mul_assoc h ((h+1)*D),← Nat.mul_assoc h (h+1) D] at b
  rw [Nat.mul_add (h*(h+1)*D)] at c
  have big := Nat.mul_le_mul_right (freq y D) (Nat.mul_le_mul_right D
    (Nat.mul_le_mul bh (Nat.succ_le_succ bh)))
  simp only [Nat.succ_eq_add_one] at big b
  rw [Nat.sub_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
  omega

theorem buckets (L : List Nat) (nd : L.Nodup) (p N : Nat) :
    Half.sum L (fun h => bucket (p-1) N h * gap p h) ≤ lossAt p N := by
  let A := points (RoughPart (p-1)) N
  have eq (h : Nat) : bucket (p-1) N h * gap p h =
      Half.sum A (fun d => if N/d = h then gap p h else 0) := by
    unfold bucket
    rw [← Half.const,Half.filter_sum]
  simp only [eq]
  rw [Half.transpose]
  exact Half.mono fun d _ => PrimeCoupling.at_most_one nd (N/d) (gap p)

def primes (H : Nat) := points (fun p => Prime p ∧ 0 < p) H
def heights (H : Nat) := List.range' 1 H

/-- With h(h+1) dividing B, this is B D μ_h for h ≤ H and a period D
for all primes up to H. Otherwise the factor B/(h(h+1)) rounds down. -/
def num (H D B h : Nat) :=
  Half.sum (primes H) (fun p => (B/(h*(h+1))) * freq (p-1) D * gap p h)

def partialMass (H D B : Nat) := Half.sum (heights H) (num H D B)

theorem term (pos : 0 < D) (per : Period H D)
    (ph : 0 < h) (bh : h ≤ H) (bp : p ≤ H) (B N : Nat) :
    (N - 2 * (H*(H+1)) * D) * (B/(h*(h+1)) * freq (p-1) D * gap p h) ≤
    B * D * (bucket (p-1) N h * gap p h) := by
  have per' : Period (p-1) D := fun q hq b => per q hq (by omega)
  have a := bucket_lower pos per' ph bh N
  calc
    _ = B/(h*(h+1)) * ((N - 2 * (H*(H+1)) * D) * freq (p-1) D) * gap p h := by ac_rfl
    _ ≤ B/(h*(h+1)) * (h*(h+1)*D * bucket (p-1) N h) * gap p h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = B/(h*(h+1)) * (h*(h+1)) * (D * (bucket (p-1) N h * gap p h)) := by ac_rfl
    _ ≤ B * (D * (bucket (p-1) N h * gap p h)) :=
      Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = _ := by ac_rfl

/-- Finite mass inequality at *every* N. The prefix error is independent
of N and no asymptotic distribution of the optimizing list is assumed. -/
theorem finite (pos : 0 < D) (per : Period H D) (B N : Nat) :
    (N - 2 * (H*(H+1)) * D) * partialMass H D B + B*D * best N ≤ B*D * N := by
  have b : (N - 2 * (H*(H+1)) * D) * partialMass H D B ≤ B*D * paid lossAt N 0 H := by
    unfold partialMass num
    rw [Half.transpose]
    change _ ≤ B*D * Half.sum (primes H) (fun p => lossAt p N)
    rw [← Half.mul,← Half.mul]
    apply Half.mono
    intro p hp
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (buckets (heights H) List.nodup_range' p N))
    rw [← Half.mul,← Half.mul]
    apply Half.mono
    intro h hh
    obtain ⟨l,u⟩ := List.mem_range'_1.mp hh
    exact term pos per l (by omega) (Density.mem.mp hp).2.1 B N
  have t := ledger (Nat.zero_le H) N
  rw [trivial_cut] at t
  have a : best N ≤ relaxed H N := by
    have e := decreasing (Nat.le_max_left H N) N
    rwa [at_top (Nat.le_max_right H N)] at e
  have d := Nat.mul_le_mul_left (B*D) (show paid lossAt N 0 H + best N ≤ N by omega)
  rw [Nat.mul_add] at d
  exact Nat.le_trans (Nat.add_le_add_right b _) d

/-- If a/b is attained from below arbitrarily far out, the partial
mass plus a/b cannot exceed one. No need to synchronize those prefixes
with any divisibility conditions. -/
theorem frequent (pos : 0 < D) (per : Period H D) (B a b : Nat)
    (often : ∀ L, ∃ N, L ≤ N ∧ a*N ≤ b*best N) :
    b * partialMass H D B + a * (B*D) ≤ b * (B*D) := by
  let e := 2 * (H*(H+1)) * D
  let w := partialMass H D B
  obtain ⟨N,hn,hit⟩ := often (e*(b*w)+1)
  have c := Nat.mul_le_mul_left b (finite pos per B N)
  rw [Nat.mul_add] at c
  have u : N * (b*w) ≤ b * ((N-e)*w) + e*(b*w) := by
    calc
      _ ≤ ((N-e)+e)*(b*w) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  have v : N * (a*(B*D)) ≤ b * (B*D * best N) := by
    calc
      _ = (B*D)*(a*N) := by ac_rfl
      _ ≤ (B*D)*(b*best N) := Nat.mul_le_mul_left _ hit
      _ = _ := by ac_rfl
  change b*((N-e)*w) + b*(B*D*best N) ≤ _ at c
  rw [show b*(B*D*N) = N*(b*(B*D)) by ac_rfl] at c
  change b*w + a*(B*D) ≤ b*(B*D)
  apply Nat.le_of_not_gt
  intro bad
  have l := Nat.mul_le_mul_left N (Nat.succ_le_of_lt bad)
  rw [Nat.mul_succ,Nat.mul_add N (b*w)] at l
  omega

theorem mass_le (pos : 0 < D) (per : Period H D) (B : Nat) :
    partialMass H D B ≤ B*D := by
  simpa using frequent pos per B 0 1 (fun L => ⟨L,Nat.le_refl _,by simp⟩)

open Normalized

/-- Cleared finite profile. For t ≤ log₂(H+1), the unlisted heights
contribute exactly their mass times t, hence the residual linear term. -/
def profile (H D B t : Nat) :=
  B*D + ((B*D - partialMass H D B)*t +
    Half.sum (heights H) (fun h => num H D B h * min t (h+1).log2))

theorem profile_mono (H D B : Nat) : Mono (profile H D B) := by
  intro t s le
  unfold profile
  apply Nat.add_le_add_left
  refine Nat.add_le_add (Nat.mul_le_mul_left _ le) (Half.mono ?_)
  intro h _
  exact Nat.mul_le_mul_left _ (by omega)

theorem profile_ratio (H D B : Nat) : Ratio (profile H D B) := by
  unfold profile
  apply ratio_add_const
  apply ratio_add_linear
  intro t s le
  rw [← Half.mul,← Half.mul]
  apply Half.mono
  intro h _
  rw [Nat.mul_left_comm, Nat.mul_left_comm s]
  apply Nat.mul_le_mul_left
  rcases Nat.le_total t (h+1).log2 with u|u
  · rw [Nat.min_eq_left u,Nat.mul_comm s]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  rw [Nat.min_eq_right u,Nat.min_eq_right (Nat.le_trans u le)]
  exact Nat.mul_le_mul_right _ le

/-- The residual term exactly cancels the future mass. This identity
makes the profile at t computable from weights at earlier times alone. -/
theorem profile_past (pos : 0 < D) (per : Period H D) (B t : Nat) :
    profile H D B t +
      Half.sum (heights H) (fun h => num H D B h * (t - (h+1).log2)) = B*D + B*D*t := by
  have eq :
      Half.sum (heights H) (fun h => num H D B h * min t (h+1).log2) +
      Half.sum (heights H) (fun h => num H D B h * (t - (h+1).log2)) = t * partialMass H D B := by
    unfold partialMass
    rw [← Half.add,← Half.mul]
    apply Half.congr_sum
    intro h _
    rw [← Nat.mul_add,Nat.mul_comm t]
    exact congrArg (num H D B h * ·) (by omega)
  have bd := Nat.mul_le_mul_right t (mass_le pos per B)
  rw [profile,Nat.sub_mul]
  rw [Nat.mul_comm t] at eq
  omega

/-- The normalized estimate with the prime-gap profile, for any
finite selection of the heights and any proposed integer budgets q. -/
theorem profile_tail (pos : 0 < D) {B : Nat} (pb : 0 < B)
    (H : Nat) (L : List Nat) (q : Nat → Nat) (K t : Nat)
    (cap : ∀ h ∈ L, K * (num H D B h * (h+1).log2) ≤ q h * profile H D B (h+1).log2) :
    K * Half.sum L (fun h => num H D B h * min t (h+1).log2) ≤
    Half.sum L q * profile H D B t := by
  refine tail_cap (profile_mono H D B) (profile_ratio H D B) L
    (fun h => (h+1).log2) (num H D B) q K t ?_ cap
  intro h _
  exact Nat.lt_of_lt_of_le (Nat.mul_pos pb pos) (Nat.le_add_right _ _)

end
end Erdos1206.PrefixTree.PrimeMass
