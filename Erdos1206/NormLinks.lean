import Erdos1206.Collisions
import Erdos1206.CoverWidth

/-!
The maximum of this conic of collisions is a quadratic norm.
The parameter change (i,j) ↦ (344i+459j,3i+4j) is unimodular.
For any divisor of a vertex z represented in the cone, dilating gives
a genuine row with maximum z. The norm composition step pairs two
representations of k*p and k*q agreeing modulo k.
-/
namespace Erdos1206.NormLinks
open Collisions

def a (i j : Nat) := 678*i^2 + 1882*i*j + 1288*j^2
def c (i j : Nat) := 6151*i^2 + 16896*i*j + 11585*j^2
def d (i j : Nat) := 7092*i^2 + 18862*i*j + 12526*j^2
def b (i j : Nat) := 8383*i^2 + 22584*i*j + 15209*j^2

theorem norm (i j : Nat) :
    (344*i+459*j)^2 = b i j + 12217*(3*i+4*j)^2 := by
  unfold b
  grind

theorem slope (i j : Nat) :
    13*(c i j + d i j) = 19*(a i j + b i j) := by
  unfold a b c d
  grind

theorem collision (i j : Nat) :
    (a i j)^3 + (b i j)^3 = (c i j)^3 + (d i j)^3 := by
  unfold a b c d
  grind

theorem ordered {i j : Nat} (h : 0 < i+j) :
    0 < a i j ∧ a i j < c i j ∧ c i j < d i j ∧ d i j < b i j := by
  have pos : 0 < i^2 + j^2 := by
    rcases Nat.eq_zero_or_pos i with hi|hi
    · have := Nat.pow_pos (n := 2) (show 0 < j by omega)
      omega
    · have := Nat.pow_pos (n := 2) hi
      omega
  unfold a b c d
  simp only [Nat.mul_assoc]
  omega

/-- All integral points in the indicated open sector have nonnegative
integral parameters. Either boundary ray works as well. -/
theorem sector {x y : Nat} (l : 344*y ≤ 3*x) (r : 4*x ≤ 459*y) :
    ∃ i j : Nat, x = 344*i+459*j ∧ y = 3*i+4*j :=
  ⟨459*y-4*x,3*x-344*y,by omega,by omega⟩

theorem at_divisor {x y h z N : Nat} (pos : 0 < z) (le : z ≤ N)
    (l : 344*y ≤ 3*x) (r : 4*x ≤ 459*y)
    (e : x^2 = h + 12217*y^2) (dv : h ∣ z) :
    ∃ row : Quad, Good N row ∧ row.b = z ∧
      13*(row.c+row.d) = 19*(row.a+row.b) := by
  obtain ⟨i,j,rfl,rfl⟩ := sector l r
  have eq : h = b i j := by have := norm i j; omega
  subst h
  obtain ⟨m,rfl⟩ := dv
  have pm := Nat.pos_of_mul_pos_left pos
  have ij : 0 < i+j := by
    apply Nat.lt_of_not_ge
    intro h
    simp [b, show i = 0 by omega, show j = 0 by omega] at pos
  obtain ⟨pa,ac,cd,db⟩ := ordered ij
  refine ⟨⟨a i j*m,b i j*m,c i j*m,d i j*m⟩, ?_,rfl,?_⟩
  · exact ⟨Nat.mul_pos pa pm,Nat.mul_lt_mul_of_pos_right ac pm,
      Nat.mul_le_mul_right _ (Nat.le_of_lt cd),Nat.mul_lt_mul_of_pos_right db pm,le,by
        simp only [Nat.mul_pow, ← Nat.add_mul, collision]⟩
  · simp only [← Nat.add_mul,← Nat.mul_assoc,slope]

def Nrm (x y : Int) := x^2 - 12217*y^2

theorem compose (x y u v : Int) :
    Nrm (x*u - 12217*y*v) (y*u - x*v) = Nrm x y * Nrm u v := by
  unfold Nrm
  grind

/-- Signed k is allowed. No factorization assumption on the quadratic ring. -/
theorem pair {x y u v p q k : Int} (hk : k ≠ 0)
    (h : Nrm x y = k*p) (g : Nrm u v = k*q)
    (hx : k ∣ u-x) (hy : k ∣ v-y) :
    ∃ s t : Int, k*s = x*u-12217*y*v ∧ k*t = y*u-x*v ∧ Nrm s t = p*q := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  let s := p+x*m-12217*y*n
  let t := y*m-x*n
  have eu : u = x+k*m := by omega
  have ev : v = y+k*n := by omega
  have es : k*s = x*u-12217*y*v := by unfold s; unfold Nrm at h; grind
  have et : k*t = y*u-x*v := by unfold t; grind
  refine ⟨s,t,es,et,?_⟩
  have step := compose x y u v
  rw [← es,← et,h,g] at step
  apply Int.eq_of_mul_eq_mul_left (show k*k ≠ 0 from Int.mul_ne_zero hk hk)
  unfold Nrm at *
  grind

/-- The three smaller entries occupy disjoint intervals after division
by the maximum. -/
theorem ranges {i j : Nat} (h : 0 < i+j) :
    2*a i j < b i j ∧ b i j < 2*c i j ∧ 5*c i j < 4*b i j ∧ 4*b i j < 5*d i j := by
  have pos := (ordered h).1
  unfold a b c d at *
  simp only [Nat.mul_assoc] at *
  omega

/-- All three ratios are strictly monotone on the same cone. -/
theorem strict {i j u v : Nat} (h : j*u < i*v) :
    a i j*b u v < a u v*b i j ∧ c i j*b u v < c u v*b i j ∧
    d u v*b i j < d i j*b u v := by
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  have pk : 0 < k := by omega
  have h1 (x y z : Nat) (py : 0 < y) : 0 < k*(x*i*u+y*(i*v+j*u)+z*j*v) :=
    Nat.mul_pos pk (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
      (Nat.mul_pos py (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _))) (Nat.le_add_left _ _))
        (Nat.le_add_right _ _))
  have aux {x y t : Nat} (pt : 0 < t) (e : x+t = y) : x < y := by omega
  unfold a b c d
  exact ⟨aux (h1 464854 485602 464854 (by decide)) (by grind),
    aux (h1 2724984 3566496 4664376 (by decide)) (by grind),
    aux (h1 2045582 2856770 3984974 (by decide)) (by grind)⟩

structure Point where
  i : Nat
  j : Nat
  m : Nat

def Point.row (P : Point) : Quad :=
  ⟨a P.i P.j*P.m,b P.i P.j*P.m,c P.i P.j*P.m,d P.i P.j*P.m⟩

def Point.tail (P : Point) := [P.row.a,P.row.c,P.row.d]
def earlier (P Q : Point) := P.j*Q.i < P.i*Q.j

theorem data {P : Point} (h : 0 < P.row.b) :
    Good P.row.b P.row ∧ P.row.c < P.row.d ∧
    2*P.row.a < P.row.b ∧ P.row.b < 2*P.row.c ∧
    5*P.row.c < 4*P.row.b ∧ 4*P.row.b < 5*P.row.d := by
  obtain ⟨i,j,m⟩ := P
  simp only [Point.row] at *
  have pm := Nat.pos_of_mul_pos_left h
  have ij : 0 < i+j := by
    apply Nat.lt_of_not_ge
    intro ne
    simp [b, show i = 0 by omega, show j = 0 by omega] at h
  obtain ⟨pa,ac,cd,db⟩ := ordered ij
  obtain ⟨ab,bc,cu,ud⟩ := ranges ij
  refine ⟨⟨Nat.mul_pos pa pm,Nat.mul_lt_mul_of_pos_right ac pm,
    Nat.mul_le_mul_right _ (Nat.le_of_lt cd),Nat.mul_lt_mul_of_pos_right db pm,
    Nat.le_refl _,by simp only [Nat.mul_pow, ← Nat.add_mul, collision]⟩,
    Nat.mul_lt_mul_of_pos_right cd pm,?_⟩
  simp only [← Nat.mul_assoc]
  exact ⟨Nat.mul_lt_mul_of_pos_right ab pm,Nat.mul_lt_mul_of_pos_right bc pm,
    Nat.mul_lt_mul_of_pos_right cu pm,Nat.mul_lt_mul_of_pos_right ud pm⟩

private theorem scale_lt {s t B D m n : Nat} (h : s*D < t*B)
    (pm : 0 < m) (pn : 0 < n) (eq : B*m = D*n) : s*m < t*n := by
  apply Nat.lt_of_mul_lt_mul_right (a := B*m)
  calc
    _ = s*D*(m*n) := by rw [eq]; ac_rfl
    _ < t*B*(m*n) := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos pm pn)
    _ = _ := by ac_rfl

theorem separate {P Q : Point} (p : 0 < P.row.b) (eq : P.row.b = Q.row.b)
    (dir : earlier P Q) : ∀ x ∈ P.tail, ∀ y ∈ Q.tail, x ≠ y := by
  have q := Nat.lt_of_lt_of_eq p eq
  have pm : 0 < P.m := Nat.pos_of_mul_pos_left p
  have pn : 0 < Q.m := Nat.pos_of_mul_pos_left q
  obtain ⟨ha,hc,hd⟩ := strict dir
  have la : P.row.a < Q.row.a := scale_lt ha pm pn eq
  have lc : P.row.c < Q.row.c := scale_lt hc pm pn eq
  have ld : Q.row.d < P.row.d := scale_lt hd pn pm eq.symm
  obtain ⟨_,_,p1,p2,p3,p4⟩ := data p
  obtain ⟨_,_,q1,q2,q3,q4⟩ := data q
  simp only [Point.tail,List.mem_cons,List.not_mem_nil,or_false]
  intro x hx y hy
  omega

/-- The whole list of triples is disjoint, with no greedy loss. -/
theorem matching {z : Nat} (pz : 0 < z) {L : List Point}
    (atZ : ∀ P ∈ L, P.row.b = z) (sort : L.Pairwise earlier) :
    (L.flatMap Point.tail).Nodup ∧ ∀ P ∈ L, Good z P.row := by
  have pos (P) (h : P ∈ L) : 0 < P.row.b := by rw [atZ P h]; exact pz
  refine ⟨?_,fun P hp => by rw [← atZ P hp]; exact (data (pos P hp)).1⟩
  induction L with
  | nil => simp
  | cons P L ih =>
    obtain ⟨first,sort⟩ := List.pairwise_cons.mp sort
    have pp := pos P (.head _)
    obtain ⟨g,lt,_⟩ := data pp
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih (fun Q h => atZ Q (.tail _ h)) sort (fun Q h => pos Q (.tail _ h)),?_⟩
    · have h := g.2.1
      simp [Point.tail, Nat.ne_of_lt h, Nat.ne_of_lt lt, Nat.ne_of_lt (Nat.lt_trans h lt)]
    · intro x hx y hy
      obtain ⟨Q,hQ,h⟩ := List.mem_flatMap.mp hy
      exact separate pp ((atZ P (.head _)).trans (atZ Q (.tail _ hQ)).symm) (first Q hQ) x hx y h

theorem discriminant (i j : Nat) :
    (6151*i+8448*j)^2 = 6151*c i j + 109369*j^2 := by
  unfold c
  grind

/-- A prime inert for the middle form cannot occur there when the
unscaled maximum is squarefree at the prime. The hypothesis on the
quadratic congruence is the homogeneous form of nonsplitting. -/
theorem inert_miss {i j p : Nat} (unit : p.Coprime 6151)
    (inert : ∀ x y : Nat, x^2 % p = 109369*y^2 % p → p ∣ x ∧ p ∣ y)
    (sq : ¬ p^2 ∣ b i j) : ¬ p ∣ c i j := by
  intro hc
  have m : (6151*i+8448*j)^2 % p = 109369*j^2 % p := by
    obtain ⟨t,ht⟩ := hc
    rw [discriminant,ht,Nat.mul_left_comm 6151 p,Nat.add_comm,Nat.add_mul_mod_self_left]
  obtain ⟨dv,dj⟩ := inert _ _ m
  have di := unit.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (Nat.dvd_trans
    dj (Nat.dvd_mul_left j 8448))).mpr dv)
  obtain ⟨u,rfl⟩ := di
  obtain ⟨v,rfl⟩ := dj
  exact sq ⟨b u v,by unfold b; grind⟩

open Partition

/-- A list shorter than a disjoint matching misses a whole triple. -/
theorem avoids_short {L : List Point} (nd : (L.flatMap Point.tail).Nodup)
    (D : List Nat) (lt : D.length < L.length) :
    ∃ P ∈ L, ∀ x ∈ P.tail, x ∉ D := by
  induction L generalizing D with
  | nil => simp at lt
  | cons P L ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    by_cases h : ∃ x ∈ P.tail, x ∈ D
    · obtain ⟨x,hx,xd⟩ := h
      obtain ⟨Q,hq,avoid⟩ := ih nd.2.1 (D.erase x) (by
        rw [List.length_erase_of_mem xd]
        have := List.length_pos_of_mem xd
        rw [List.length_cons] at lt
        omega)
      refine ⟨Q,.tail _ hq,fun y hy dy => avoid y hy ?_⟩
      exact (List.mem_erase_of_ne (Ne.symm (nd.2.2 x hx y
        (List.mem_flatMap.mpr ⟨Q,hq,hy⟩)))).mpr dy
    · exact ⟨P,.head _,fun x hx xd => h ⟨x,hx,xd⟩⟩

/-- No triple below z completes a cube collision with z. -/
def isolated (z : Nat) (S : List Nat) : Prop :=
  ∀ r : Quad, Good z r → r.b = z → ¬ [r.a,r.c,r.d] ⊆ S

/-- Bernoulli isolation upper bound. The population may omit z or
include it. One can apply this to the other vertices given z retained. -/
theorem isolate_bound {z : Nat} (pz : 0 < z) {L : List Point}
    (atZ : ∀ P ∈ L, P.row.b = z) (sort : L.Pairwise earlier)
    {V : List Nat} (nd : V.Nodup) (sub : ∀ x, 0 < x → x < z → x ∈ V)
    (u v : Nat) :
    ((u+v)^3)^L.length * mass u v V (isolated z) ≤
      ((u+v)^3-v^3)^L.length * (u+v)^V.length := by
  obtain ⟨flat,good⟩ := matching pz atZ sort
  let G := L.map Point.tail
  have cmp : mass u v V (isolated z) ≤ Z u v V G := by
    refine mass_mono u v V ?_
    intro A h e he
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp he
    exact h P.row (good P hP) (atZ P hP)
  refine Nat.le_trans (Nat.mul_le_mul_left _ cmp) (transversal_upper u v nd ?_ ?_)
  · intro e he
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp he
    have pos : 0 < P.row.b := by rw [atZ P hP]; exact pz
    obtain ⟨⟨pa,ac,_,db,_,_⟩,cd,_⟩ := data pos
    have eq := atZ P hP
    refine ⟨by simp [Point.tail,Nat.ne_of_lt ac,Nat.ne_of_lt cd,
      Nat.ne_of_lt (Nat.lt_trans ac cd)],?_,rfl⟩
    intro x hx
    simp only [Point.tail,List.mem_cons,List.not_mem_nil,or_false] at hx
    exact sub x (by omega) (by omega)
  · intro D lt
    obtain ⟨P,hP,miss⟩ := avoids_short flat D lt
    exact ⟨P.tail,List.mem_map_of_mem hP,miss⟩

end Erdos1206.NormLinks
