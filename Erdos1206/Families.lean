import Erdos1206.Moment

/-!
Pack arbitrary lists of families of pairs. Within each family any two pairs
give either equal sums or equal differences of cubes. Families and scales
can vary with the cofactor. For a fixed cofactor the finite certificate is
just duplicate-freeness of the list of all scaled coefficients.
-/
namespace Erdos1206.Families

abbrev Pair := Nat × Nat
abbrev Family := List Pair

def ends (p : Pair) : List Nat := [p.1, p.2]
def bases (l : Family) := l.flatMap ends
def support (L : List Family) := L.flatMap bases

def Compatible (p q : Pair) : Prop :=
  p.1^3 + p.2^3 = q.1^3 + q.2^3 ∨ p.2^3 + q.1^3 = q.2^3 + p.1^3

def Valid (l : Family) : Prop :=
  2 ≤ l.length ∧ (∀ p ∈ l, p.1 < p.2) ∧ (∀ p ∈ l, ∀ q ∈ l, Compatible p q)

def cost (L : List Family) := (L.map fun l => l.length - 1).sum
def bonus (L : List Family) := (L.map fun l => l.length - 2).sum

def scale (r : Nat) (l : Family) : Family :=
  l.map fun p => (p.1*r,p.2*r)

theorem scale_valid {r : Nat} {l : Family} (hr : 0 < r) (h : Valid l) :
    Valid (scale r l) := by
  refine ⟨by simpa [scale] using h.1,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact Nat.mul_lt_mul_of_pos_right (h.2.1 q hq) hr
  · intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    simp only [Compatible,Nat.mul_pow,← Nat.add_mul]
    exact (h.2.2 a ha b hb).imp (fun e => congrArg (· * r^3) e) (fun e => congrArg (· * r^3) e)

theorem size (l : Family) : (bases l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (ends p ++ bases l).length = _
    rw [List.length_append,ih,List.length_cons]
    simp [ends]; omega

theorem balance (L : List Family) (hv : ∀ l ∈ L, Valid l) :
    (support L).length + 2*bonus L = 4*cost L := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have h := (hv l (.head _)).1
    have := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))
    simp only [support,cost,bonus,List.flatMap_cons,List.length_append,size,
      List.map_cons,List.sum_cons] at this ⊢
    omega

def copies (F : Nat → List Family) (R : List Nat) :=
  R.flatMap (fun r => (F r).map (scale r))

theorem copies_valid {F : Nat → List Family} {R : List Nat}
    (h : ∀ r ∈ R, 0 < r ∧ ∀ l ∈ F r, Valid l) :
    ∀ l ∈ copies F R, Valid l := by
  intro l hl
  obtain ⟨r,hr,hf⟩ := List.mem_flatMap.mp hl
  obtain ⟨f,hff,rfl⟩ := List.mem_map.mp hf
  exact scale_valid (h r hr).1 ((h r hr).2 f hff)

theorem bonus_copies (F : Nat → List Family) (R : List Nat) :
    bonus (copies F R) = (R.map fun r => bonus (F r)).sum := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    simp [bonus,copies,scale,List.map_map,Function.comp_def] at ih ⊢
    exact ih

theorem scale_support (L : List Family) (r : Nat) :
    support (L.map (scale r)) = (support L).map (· * r) := by
  simp [support,bases,ends,scale,List.flatMap_map,List.map_flatMap]

private theorem scale_nodup (X : List Nat) (r : Nat) (hr : 0 < r) (hd : X.Nodup) :
    (X.map (· * r)).Nodup := by
  induction X with
  | nil => simp
  | cons x X ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    refine List.nodup_cons.mpr ⟨?_,ih ht⟩
    intro hy
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hy
    exact hn (Nat.eq_of_mul_eq_mul_right hr he ▸ hy)

private theorem separate {P a b r u : Nat} (ha : 0 < a) (da : a ∣ P) (db : b ∣ P)
    (hr : Nat.Coprime r P) (hu : Nat.Coprime u P) (e : a*r = b*u) : r = u := by
  have ab : a = b := by
    apply Nat.dvd_antisymm
    · exact (hu.coprime_dvd_right da).symm.dvd_of_dvd_mul_right ⟨r,e.symm⟩
    · exact (hr.coprime_dvd_right db).symm.dvd_of_dvd_mul_right ⟨u,e⟩
  subst b
  exact Nat.eq_of_mul_eq_mul_left ha e

/-- P may be any common multiple of the coefficients, for example a
power of the product of the selected primes. The family list may depend
on the cofactor, allowing different packings at different cutoffs N/r. -/
theorem disjoint {F : Nat → List Family} {R : List Nat} {P : Nat}
    (hd : R.Nodup) (hc : ∀ r ∈ R, 0 < r ∧ Nat.Coprime r P)
    (cert : ∀ r ∈ R, (support (F r)).Nodup ∧ ∀ x ∈ support (F r), 0 < x ∧ x ∣ P) :
    (support (copies F R)).Nodup := by
  have step (r : Nat) (T : List Nat) :
      support (copies F (r::T)) = (support (F r)).map (· * r) ++ support (copies F T) := by
    rw [← scale_support]
    simp only [copies,List.flatMap_cons,support,List.flatMap_append]
  induction R with
  | nil => simp [copies,support]
  | cons r R ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hp,hr⟩ := hc r (.head _)
    obtain ⟨hx,hx'⟩ := cert r (.head _)
    have h := ih hd (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      (fun u hu => cert u (List.mem_cons_of_mem _ hu))
    rw [step]
    refine List.nodup_append.mpr ⟨scale_nodup _ _ hp hx,h,?_⟩
    rintro a ha _ hb rfl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,hl,hy⟩ := List.mem_flatMap.mp hb
    obtain ⟨u,hu,hl⟩ := List.mem_flatMap.mp hl
    have hmem : x*r ∈ support ((F u).map (scale u)) :=
      List.mem_flatMap.mpr ⟨l,hl,hy⟩
    rw [scale_support] at hmem
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hmem
    have hu' := List.mem_cons_of_mem r hu
    have eq := separate (hx' x hx).1 (hx' x hx).2 ((cert u hu').2 y hy).2 hr (hc u hu').2 e.symm
    exact hn (eq ▸ hu)


theorem cost_copies (F : Nat → List Family) (R : List Nat) :
    cost (copies F R) = (R.map fun r => cost (F r)).sum := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    simp [cost,copies,scale,List.map_map,Function.comp_def] at ih ⊢
    exact ih

/-- A certificate combining a difference triple, a difference quadruple
and a sum triple. Their common values are 3367, 4118877 and 87539319. -/
def exampleRows : List Family :=
  [[(2,15),(9,16),(33,34)],
   [(51,162),(72,165),(115,178),(675,678)],
   [(167,436),(228,423),(255,414)]]

def exampleMod := 22781238505251217200

theorem example_cert :
    (∀ l ∈ exampleRows, Valid l) ∧ (support exampleRows).Nodup ∧
    (∀ x ∈ support exampleRows, 0 < x ∧ x ∣ exampleMod) ∧
    cost exampleRows = 7 ∧ bonus exampleRows = 4 := by
  unfold Valid Compatible
  decide +kernel

/-- Finite Abel summation for the cofactor construction. A gain of w
introduced at height b contributes w for every r with b*r ≤ N, even
if the actual family list changes again at the next height. -/
def score (N : Nat) (steps : List (Nat × Nat)) (r : Nat) :=
  (steps.map fun z => if z.1*r ≤ N then z.2 else 0).sum

theorem sum_scores (N : Nat) (steps : List (Nat × Nat)) (R : List Nat) :
    (R.map (score N steps)).sum =
      (steps.map fun z => z.2 * (R.filter fun r => z.1*r ≤ N).length).sum := by
  induction steps with
  | nil =>
    induction R with
    | nil => rfl
    | cons r R ih => simp [score] at ih ⊢; exact ih
  | cons z steps ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction R with
    | nil => simp
    | cons r R ih =>
      have step : score N (z::steps) r =
          (if z.1*r ≤ N then z.2 else 0) + score N steps r := rfl
      by_cases e : z.1*r ≤ N <;>
        simp only [List.map_cons,List.sum_cons,step,List.filter_cons,e,decide_true,decide_false,
          Bool.false_eq_true,ite_true,ite_false,List.length_cons,Nat.mul_succ] <;> omega

end Erdos1206.Families
