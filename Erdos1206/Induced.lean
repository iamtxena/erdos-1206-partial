import Erdos1206.CubeProgression
import Erdos1206.Selection
import Erdos1206.Slopes

/-!
Extract an induced matching from any matching of cube collisions.
A competing row visiting four blocks costs one in the scaled selection
budget. For two or three blocks, charge a pair of vertices in one block
and count the completions by divisors. No probabilistic assumptions on
the given matching or the assignment of its prime labels are needed.
-/
namespace Erdos1206.Induced
open Collisions Selection
variable {N D B : Nat}

def points (q : Quad) := [q.a,q.c,q.d,q.b]

private theorem sums {n : Nat} (divs : FewDivisors (2*N^3) D)
    (pos : 0 < n) (le : n ≤ 2*N^3) :
    Count (fun v : Nat × Nat => v.1 < v.2 ∧ v.1^3 + v.2^3 = n) D := by
  have info {x y : Nat} (lt : x < y) (eq : x^3+y^3 = n) :
      x+y ∣ n ∧ 4*n = (x+y)^3 + 3*(x+y)*(y-x)^2 := by
    obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    rw [ek] at eq ⊢
    rw [Nat.add_sub_cancel_left]
    exact ⟨⟨x^2 + x*k + k^2, by grind⟩,by grind⟩
  apply (divs n pos le).pull (fun v => v.1+v.2)
  · rintro ⟨x,y⟩ ⟨lt,eq⟩
    exact (info lt eq).1
  rintro ⟨x,y⟩ ⟨lt,eq⟩ ⟨u,v⟩ ⟨lt',eq'⟩ e
  have a := (info lt eq).2
  have b := (info lt' eq').2
  change x+y=u+v at e
  change x < y at lt
  change u < v at lt'
  dsimp only at a b
  rw [← e] at b
  have h := Nat.eq_of_mul_eq_mul_left (show 0 < 3*(x+y) by omega)
    (show 3*(x+y)*(y-x)^2 = 3*(x+y)*(v-u)^2 by omega)
  rw [Nat.pow_left_inj (by decide : 2 ≠ 0)] at h
  exact Prod.ext (show x=u by omega) (show y=v by omega)

private theorem differences {n : Nat} (divs : FewDivisors (2*N^3) D)
    (pos : 0 < n) (le : n ≤ 2*N^3) :
    Count (fun v : Nat × Nat => v.1 < v.2 ∧ v.2^3 = v.1^3 + n) D := by
  have info {x y : Nat} (lt : x < y) (eq : y^3=x^3+n) :
      y-x ∣ n ∧ 4*n = (y-x)^3 + 3*(y-x)*(x+y)^2 := by
    obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    rw [ek] at eq ⊢
    rw [Nat.add_sub_cancel_left]
    exact ⟨⟨3*x^2 + 3*x*k + k^2, by grind⟩,by grind⟩
  apply (divs n pos le).pull (fun v => v.2-v.1)
  · rintro ⟨x,y⟩ ⟨lt,eq⟩
    exact (info lt eq).1
  rintro ⟨x,y⟩ ⟨lt,eq⟩ ⟨u,v⟩ ⟨lt',eq'⟩ e
  have a := (info lt eq).2
  have b := (info lt' eq').2
  change y-x=v-u at e
  change x < y at lt
  change u < v at lt'
  dsimp only at a b
  rw [← e] at b
  have h := Nat.eq_of_mul_eq_mul_left (show 0 < 3*(y-x) by omega)
    (show 3*(y-x)*(x+y)^2 = 3*(y-x)*(u+v)^2 by omega)
  rw [Nat.pow_left_inj (by decide : 2 ≠ 0)] at h
  exact Prod.ext (show x=u by omega) (show y=v by omega)

/-- For a fixed pair, each of its six placements costs at most D. -/
theorem codegree (divs : FewDivisors (2*N^3) D) (x y : Nat) :
    Count (fun q => Good N q ∧ x ∈ points q ∧ y ∈ points q ∧ x < y) (6*D) := by
  by_cases ok : x < y ∧ y ≤ N
  · have h := Nat.pow_lt_pow_left ok.1 (by decide : 3 ≠ 0)
    have := Nat.pow_le_pow_left ok.2 3
    have sum := sums (n := x^3+y^3) divs (by omega) (by omega)
    have diff := differences (n := y^3-x^3) divs (by omega) (by omega)
    have ab : Count (fun q => Good N q ∧ q.a=x ∧ q.b=y) D := by
      apply sum.pull (fun q => (q.c,q.d))
      · rintro q ⟨g,rfl,rfl⟩
        exact ⟨g.strict,g.2.2.2.2.2.symm⟩
      rintro ⟨_,_,_,_⟩ ⟨_,rfl,rfl⟩ ⟨_,_,_,_⟩ ⟨_,e,f⟩ h
      simp only [Prod.mk.injEq] at h
      grind
    have cd : Count (fun q => Good N q ∧ q.c=x ∧ q.d=y) D := by
      apply sum.pull (fun q => (q.a,q.b))
      · rintro q ⟨g,rfl,rfl⟩
        exact ⟨by unfold Good at g; omega,g.2.2.2.2.2⟩
      rintro ⟨_,_,_,_⟩ ⟨_,rfl,rfl⟩ ⟨_,_,_,_⟩ ⟨_,e,f⟩ he
      simp only [Prod.mk.injEq] at he
      grind
    have ac : Count (fun q => Good N q ∧ q.a=x ∧ q.c=y) D := by
      apply diff.pull (fun q => (q.d,q.b))
      · rintro q ⟨g,rfl,rfl⟩
        dsimp only
        unfold Good at g
        omega
      rintro ⟨_,_,_,_⟩ ⟨_,rfl,rfl⟩ ⟨_,_,_,_⟩ ⟨_,e,f⟩ he
      simp only [Prod.mk.injEq] at he
      grind
    have ad : Count (fun q => Good N q ∧ q.a=x ∧ q.d=y) D := by
      apply diff.pull (fun q => (q.c,q.b))
      · rintro q ⟨g,rfl,rfl⟩
        dsimp only
        unfold Good at g
        omega
      rintro ⟨_,_,_,_⟩ ⟨_,rfl,rfl⟩ ⟨_,_,_,_⟩ ⟨_,e,f⟩ he
      simp only [Prod.mk.injEq] at he
      grind
    have cb : Count (fun q => Good N q ∧ q.c=x ∧ q.b=y) D := by
      apply diff.pull (fun q => (q.a,q.d))
      · rintro q ⟨g,rfl,rfl⟩
        dsimp only
        unfold Good at g
        omega
      rintro ⟨_,_,_,_⟩ ⟨_,rfl,rfl⟩ ⟨_,_,_,_⟩ ⟨_,e,f⟩ he
      simp only [Prod.mk.injEq] at he
      grind
    have db : Count (fun q => Good N q ∧ q.d=x ∧ q.b=y) D := by
      apply diff.pull (fun q => (q.a,q.c))
      · rintro q ⟨g,rfl,rfl⟩
        dsimp only
        unfold Good at g
        omega
      rintro ⟨_,_,_,_⟩ ⟨_,rfl,rfl⟩ ⟨_,_,_,_⟩ ⟨_,e,f⟩ he
      simp only [Prod.mk.injEq] at he
      grind
    apply ((ab.union (cd.union (ac.union (ad.union (cb.union db))))).le
      (show _ ≤ 6*D by omega)).mono
    rintro q ⟨g,u,v,lt⟩
    simp [points] at u v
    unfold Good at g ⊢
    grind
  · apply Count.empty
    rintro q ⟨g,_,v,lt⟩
    simp [points] at v
    unfold Good at g
    omega

/-- Block i has four distinct entries. Its index can be recovered
from any one of them using owner, which ensures disjointness. -/
structure Blocks (N : Nat) where
  ids : List Nat
  nd : ids.Nodup
  row : Nat → Quad
  valid : ∀ i ∈ ids, Good N (row i)
  owner : Nat → Nat
  recover : ∀ i ∈ ids, ∀ x ∈ points (row i), owner x = i

namespace Blocks
variable (M : Blocks N)

def union (A : List Nat) := A.flatMap fun i => points (M.row i)

def Clean (A : List Nat) :=
  ∀ q, Good N q → points q ⊆ M.union A → ∃ i ∈ A, q = M.row i

theorem locate {A : List Nat} (sub : A ⊆ M.ids) {x : Nat} (hx : x ∈ M.union A) :
    M.owner x ∈ A ∧ x ∈ points (M.row (M.owner x)) := by
  obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp hx
  rwa [M.recover i (sub hi) x e, and_iff_right hi]

private theorem unique {q r : Quad} (g : Good N q) (h : Good N r)
    (s : points q ⊆ points r) : q = r := by
  have a := s (show q.a ∈ points q by simp [points])
  have b := s (show q.b ∈ points q by simp [points])
  have c := s (show q.c ∈ points q by simp [points])
  have d := s (show q.d ∈ points q by simp [points])
  have := g.strict
  have := h.strict
  simp [points] at a b c d
  unfold Good at g h
  have ea : q.a = r.a := by omega
  have eb : q.b = r.b := by omega
  have ec : q.c = r.c := by omega
  have ed : q.d = r.d := by omega
  cases q; cases r; grind

private def Keep (q : Quad) (A : List Nat) : Prop :=
  A ⊆ M.ids → points q ⊆ M.union A → ∃ i ∈ A, q = M.row i

private theorem close_one (m : Nat) (q : Quad) :
    Enforce m (m^2) (fun A => Good N q → M.Keep q A) := by
  by_cases other : ∃ x ∈ points q, M.owner x ≠ M.owner q.a
  · obtain ⟨x,hx,ne⟩ := other
    apply (Enforce.edge (m := m) [M.owner x,M.owner q.a] (by simp [ne])
      (by simp) (by simp)).mono (by simp)
    intro A avoid _ sub all
    have a := (M.locate sub (all (show q.a ∈ points q by simp [points]))).1
    have b := (M.locate sub (all hx)).1
    exact False.elim (avoid (by simp [List.cons_subset,a,b]))
  · apply Enforce.empty
    intro A g sub all
    have a := (M.locate sub (all (show q.a ∈ points q by simp [points]))).1
    refine ⟨_,a,unique g (M.valid _ (sub a)) ?_⟩
    intro x hx
    have e : M.owner x = M.owner q.a :=
      Classical.byContradiction fun ne => other ⟨x,hx,ne⟩
    rw [← e]
    exact (M.locate sub (all hx)).2

private theorem close_pair (m x y : Nat) (divs : FewDivisors (2*N^3) D) :
    Enforce m (6*D*m^2) (fun A =>
      ∀ q, Good N q → x ∈ points q → y ∈ points q → x < y → M.Keep q A) := by
  obtain ⟨L,le,h⟩ := codegree divs x y
  apply (Enforce.forall_mem L (fun q A => Good N q → M.Keep q A)
    (fun q _ => M.close_one m q)).mono (Nat.mul_le_mul_right _ le)
  exact fun _ keep q g u v lt => keep q (h q ⟨g,u,v,lt⟩) g

private theorem far (m : Nat) (count : Count (Good N) B) :
    Enforce m B (fun A =>
      ∀ q, Good N q → ((points q).map M.owner).Nodup → M.Keep q A) := by
  obtain ⟨L,le,h⟩ := count
  have one (q : Quad) : Enforce m 1
      (fun A => ((points q).map M.owner).Nodup → M.Keep q A) := by
    by_cases nd : ((points q).map M.owner).Nodup
    · apply (Enforce.edge (m := m) _ nd (by simp [points]) (by simp [points])).mono
        (by simp [points])
      intro A avoid _ sub all
      apply False.elim
      apply avoid
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      exact (M.locate sub (all hx)).1
    · exact Enforce.empty (fun _ n => (nd n).elim)
  apply (Enforce.forall_mem L (fun q A => ((points q).map M.owner).Nodup → M.Keep q A)
    (fun q _ => one q)).mono (by simpa)
  exact fun _ keep q g => keep q (h q g)

private theorem repeated {q : Quad} (g : Good N q)
    (h : ¬ ((points q).map M.owner).Nodup) :
    ∃ x ∈ points q, ∃ y ∈ points q, x < y ∧ M.owner x = M.owner y := by
  apply Classical.byContradiction
  intro none
  apply h
  have diff (x y : Nat) (hx : x ∈ points q) (hy : y ∈ points q) (lt : x < y) :
      M.owner x ≠ M.owner y := fun e => none ⟨x,hx,y,hy,lt,e⟩
  have := g.strict
  unfold Good at g
  simp [points]
  repeat' first | constructor | apply diff <;> first | simp [points] | omega

/-- Finite form of the block alteration in (285). Here B counts all rows,
D bounds the divisors of positive integers through 2N³, and 1/m is
the sampling probability. -/
theorem extract (m : Nat) (hm : 0 < m) (count : Count (Good N) B)
    (divs : FewDivisors (2*N^3) D) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ M.ids ∧ M.Clean A ∧
      m^3 * M.ids.length ≤ m^4 * A.length + B + 96*M.ids.length*D*m^2 := by
  let R (x y : Nat) (A : List Nat) :=
    ∀ q, Good N q → x ∈ points q → y ∈ points q → x < y → M.Keep q A
  let C (i : Nat) (A : List Nat) :=
    ∀ x ∈ points (M.row i), ∀ y ∈ points (M.row i), R x y A
  have one (i : Nat) :
      Enforce m (4*(4*(6*D*m^2))) (C i) := by
    exact Enforce.forall_mem (points (M.row i))
      (fun x A => ∀ y ∈ points (M.row i), R x y A) fun x _ =>
        Enforce.forall_mem (points (M.row i)) (R x) fun y _ => M.close_pair m x y divs
  have near := Enforce.forall_mem M.ids C (fun i _ => one i)
  obtain ⟨A,nd,sub,⟨farA,nearA⟩,le⟩ :=
    ((M.far m count).both near).select hm _ M.nd
  refine ⟨A,nd,sub,?_,by grind⟩
  intro q g s
  by_cases h : ((points q).map M.owner).Nodup
  · exact farA q g h sub s
  obtain ⟨x,hx,y,hy,lt,eq⟩ := M.repeated g h
  obtain ⟨i,u⟩ := M.locate sub (s hx)
  have v := (M.locate sub (s hy)).2
  rw [← eq] at v
  exact nearA _ (sub i) x u y v q g hx hy lt sub s

/-- Unconditional version using the reduced-slope count of all rows. -/
theorem extract_slope (m : Nat) (hm : 0 < m) (pos : 0 < N)
    (divs : FewDivisors (Slopes.bound (2*N)) D) {R : Nat} (hr : 16*N ≤ R^3) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ M.ids ∧ M.Clean A ∧
      m^3 * M.ids.length ≤ m^4 * A.length + 6912*N*R*D^6 + 96*M.ids.length*D*m^2 := by
  apply M.extract m hm (Slopes.count pos divs hr)
  intro n hn le
  apply divs _ hn
  have p := Nat.pow_le_pow_right pos (by decide : 3 ≤ 12)
  unfold Slopes.bound
  rw [← Nat.mul_assoc,Nat.mul_pow]
  exact Nat.le_trans le (Nat.mul_le_mul (by decide) p)

end Blocks
end Erdos1206.Induced
