import Erdos1206.SmoothDensity

/-!
For each fixed density, dense subsets of arbitrarily long intervals have
dense divisor slices in a bounded range of lengths [M,H]. The density in
the slice is uniform in the requested minimum M. We use the decomposition
n = d*u with d supported on primes above Y and u on primes at most Y.
-/
namespace Erdos1206.FiniteSlices
open Sieve Density LogTickets DivisorSampling

def RoughPart (Y d : Nat) := ∀ p, Prime p → p ∣ d → Y < p

variable {N Y H M s k m u d n : Nat}

theorem split (Y : Nat) (hn : 0 < n) :
    ∃ d u, n = d*u ∧ RoughPart Y d ∧ SmallFactors Y u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : RoughPart Y n
    · refine ⟨n,1,by simp,h,fun p hp hd => ?_⟩
      have := Nat.le_of_dvd Nat.zero_lt_one hd
      have := hp.1
      omega
    unfold RoughPart at h
    obtain ⟨p,h⟩ := Classical.not_forall.mp h
    obtain ⟨hp,h⟩ := Classical.not_imp.mp h
    obtain ⟨⟨a,rfl⟩,h⟩ := Classical.not_imp.mp h
    have ha := Nat.pos_of_mul_pos_left hn
    have hl := Nat.mul_lt_mul_of_pos_right hp.1 ha
    obtain ⟨d,u,he,hd,hu⟩ := ih a (by omega) ha
    exact ⟨d,p*u,by rw [he]; grind,hd,small_mul (Nat.pos_of_mul_pos_right hn) (by omega) hu⟩

private theorem cop {v : Nat} (hpos : 0 < d) (hd : RoughPart Y d) (hu : SmallFactors Y v) :
    d.Coprime v := by
  apply Nat.gcd_eq_one_iff.mpr
  intro t ht hv
  by_cases h : 1 < t
  · obtain ⟨p,hp,hpt⟩ := Representative.factor h
    exact False.elim (Nat.not_lt_of_ge (hu p hp (Nat.dvd_trans hpt hv))
      (hd p hp (Nat.dvd_trans hpt ht)))
  have := Nat.pos_of_dvd_of_pos ht hpos
  omega

theorem unique {e v : Nat} (hp : 0 < d) (hp' : 0 < e) (hd : RoughPart Y d) (he : RoughPart Y e)
    (hu : SmallFactors Y u) (hv : SmallFactors Y v) (eq : d*u = e*v) : d = e :=
  Nat.dvd_antisymm ((cop hp hd hv).dvd_of_dvd_mul_right ⟨u,eq.symm⟩)
    ((cop hp' he hu).dvd_of_dvd_mul_right ⟨v,eq⟩)

/-- A large prime in the rough part forces many distinct small prime
divisors on typical inputs. This handles arbitrarily large fixed M. -/
theorem small_tail {K : Nat} (hk : K ≤ Y) (hs : Supply (fun _ => 0) (M+1) K (d*u))
    (hd : RoughPart Y d) (hu : 0 < u) (hn : M ≤ d*u) : M ≤ u := by
  by_cases h : 1 < d
  · obtain ⟨p,hp,hp'⟩ := Representative.factor h
    have hh := hs p hp (Nat.lt_of_le_of_lt hk (hd p hp hp'))
      (Nat.dvd_trans hp' (Nat.dvd_mul_right _ _))
    apply Nat.le_trans (Nat.le_succ M)
    apply Blocks.Many.le_count (hh.mono (Nat.le_refl _) ?_) (Count.interval u)
    rintro q ⟨hq,_,hle,hdiv⟩
    have dv : q ∣ u := (hq.split hdiv).resolve_left (fun a => by have := hd q hq a; omega)
    exact ⟨Nat.pos_of_dvd_of_pos dv hu,Nat.le_of_dvd hu dv⟩
  have := Nat.mul_le_mul_right u (show d ≤ 1 by omega)
  omega

/-- Exceptional high powers of a small prime. -/
def Spike (Y n : Nat) := ∃ p, 1 < p ∧ p ≤ Y ∧ ∃ i : Nat, Y*Y < p^i ∧ p^i ∣ n

theorem spikes (Y N : Nat) : Y*(points (Spike Y) N).length ≤ N := by
  have h : Count (fun n => (0 < n ∧ n ≤ N) ∧ Spike Y n) (Y*(N/(Y*Y))) := by
    apply (Count.interval Y).index (fun p n => 1 < p ∧ ∃ i : Nat, Y*Y < p^i ∧ p^i ∣ n)
    · rintro n ⟨_,p,hp,hle,h⟩
      exact ⟨p,⟨by omega,hle⟩,hp,h⟩
    · intro p h
      by_cases hp : 1 < p
      · obtain ⟨a,ha,hl⟩ := Divisors.least (P := fun a => Y*Y < p^a)
          ⟨Y*Y,Nat.lt_pow_self hp⟩
        have le : N/p^a ≤ N/(Y*Y) := by
          apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.lt_of_lt_of_le h.1 h.2)
            (Nat.lt_of_lt_of_le h.1 h.2))).mpr
          exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt ha)) (Nat.div_mul_le_self _ _)
        refine ⟨(List.range' 1 (N/p^a)).map (p^a * ·),by simpa,?_⟩
        rintro n ⟨⟨⟨hn,hb⟩,_⟩,_,i,hi,hdiv⟩
        obtain ⟨v,rfl⟩ := Nat.dvd_trans (Nat.pow_dvd_pow p (hl i hi)) hdiv
        have := Nat.pos_of_mul_pos_left hn
        have h1 := (Nat.le_div_iff_mul_le (Nat.pow_pos h.1 : 0 < p^a)).mpr
          (show v*p^a ≤ N by rwa [Nat.mul_comm])
        exact List.mem_map.mpr ⟨v,List.mem_range'_1.mpr (by omega),rfl⟩
      · exact Count.empty fun _ hn => hp hn.2.1
  have hm : Blocks.Many (fun n => (0 < n ∧ n ≤ N) ∧ Spike Y n) (points (Spike Y) N).length := by
    refine ⟨_,Density.nodup _ _,Nat.le_refl _,fun _ hn => ?_⟩
    obtain ⟨h1,h2,h3⟩ := Density.mem.mp hn
    exact ⟨⟨h1,h2⟩,h3⟩
  refine Nat.le_trans (Nat.mul_le_mul_left Y (hm.le_count h)) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_div_le _ _

def Big (Y H n : Nat) := ¬Spike Y n ∧ ∃ u, u ∣ n ∧ SmallFactors Y u ∧ H < u

private theorem big_hits (hn : 0 < n) (hb : n ≤ N)
    (hg : Big Y (2^(128*m*s)) n) :
    128*m*s ≤ hits ((tickets 1 N N).filter (fun d => decide (d ≤ Y*Y))) n := by
  obtain ⟨hsp,u,hu,hs,h⟩ := hg
  have up := Nat.pos_of_dvd_of_pos hu hn
  have ul := Nat.le_trans (Nat.le_of_dvd hn hu) hb
  have hl := lower (B := 1) up ul ul (Nat.le_of_lt h)
  rw [Nat.mul_one] at hl
  refine Nat.le_trans hl ?_
  let D := tickets 1 N N
  have bound (d) (hd : d ∈ D) (dv : d ∣ u) : d ≤ Y*Y := by
    obtain ⟨p,hp,hj⟩ := List.mem_flatMap.mp hd
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp hj
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht
    have pr := (Density.mem.mp hp).2.2
    have dp : p ∣ p^a := by simpa using Nat.pow_dvd_pow p (List.mem_range'_1.mp ha).1
    exact Nat.le_of_not_gt fun gt => hsp ⟨p,pr.1,hs p pr (Nat.dvd_trans dp dv),
      a,gt,Nat.dvd_trans dv hu⟩
  change hits D u ≤ hits (D.filter _) n
  revert bound
  induction D with
  | nil => simp [hits]
  | cons d D ih =>
    intro bound
    have step := ih (fun t ht => bound t (List.mem_cons_of_mem _ ht))
    unfold hits at *
    by_cases dv : d ∣ u
    · have h1 := bound d (.head _) dv
      simp [dv,h1,Nat.dvd_trans dv hu] at step ⊢
      exact step
    · by_cases h1 : d ≤ Y*Y <;> by_cases h2 : d ∣ n <;> simp [h1,h2,dv] at step ⊢ <;> omega

theorem big_tail (hm : 0 < m) (hy : Y = 2^(16*m)) (hn : Y*Y ≤ N) :
    s*(points (Big Y (2^(128*m*s))) N).length ≤ N := by
  let V := points (Big Y (2^(128*m*s))) N
  let D := (tickets 1 N N).filter (fun d => decide (d ≤ Y*Y))
  have hd (d) (h : d ∈ D) : 0 < d := pos _ _ _ d (List.mem_filter.mp h).1
  have h := mass_lower (D := D) (V := V) (H := 128*m*s) (fun x hx => by
    obtain ⟨hl,hu,hg⟩ := Density.mem.mp hx
    exact big_hits hl hu hg)
  have hsub : V.Sublist (List.range' 1 N) := List.filter_sublist
  have hle : mass V D ≤ mass (List.range' 1 N) D := by
    unfold mass
    suffices ∀ {A B : List Nat}, A.Sublist B → A.sum ≤ B.sum from this (hsub.map _)
    intro A B hs
    induction hs with
    | slnil => exact Nat.le_refl _
    | cons a _ ih => rw [List.sum_cons]; exact Nat.le_add_left_of_le ih
    | cons_cons a _ ih => rw [List.sum_cons,List.sum_cons]; exact Nat.add_le_add_left ih _
  rw [total N hd] at hle
  have hy2 : Y*Y ≤ 2^(32*m) := by rw [hy,← Nat.pow_add,show 16*m+16*m = 32*m by omega]; exact Nat.le_refl _
  have hw : weight (Y*Y) D ≤ Y*Y*(32*m*2) := by
    unfold D
    rw [truncate_weight]
    exact weight_upper hn hy2
  have hs := Nat.le_trans (rescale (D := D) (Y := Y*Y)
    (fun d ht => of_decide_eq_true (List.mem_filter.mp ht).2) N) (Nat.mul_le_mul_left _ hw)
  have py : 0 < Y := hy ▸ Nat.two_pow_pos _
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos py py) (by omega : 0 < 128*m))
  have h1 := Nat.mul_le_mul_left (Y*Y) (Nat.le_trans h hle)
  change Y*Y*(128*m)*(s*V.length) ≤ _
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans h1
    (Nat.le_trans hs (Nat.le_of_eq (by grind))))

private theorem disjoint {D : List Nat} (nd : D.Nodup)
    (hd : ∀ d ∈ D, 0 < d ∧ RoughPart Y d) (X : Nat → Nat)
    (hx : ∀ d ∈ D, X d ≤ N/d) :
    (D.flatMap (fun d => (points (SmallFactors Y) (X d)).map (d * ·))).length ≤ N := by
  let F d := (points (SmallFactors Y) (X d)).map (d * ·)
  have ni : (D.flatMap F).Nodup := by
    clear hx
    induction D with
    | nil => simp
    | cons d D ih =>
      have ⟨hp,hr⟩ := hd d (.head _)
      obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_,ih nd (fun t ht => hd _ (List.mem_cons_of_mem _ ht)),?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro i j hi hj hij he
        simp only [F,List.length_map] at hi hj
        simp only [F,List.getElem_map] at he
        exact List.pairwise_iff_getElem.mp (Density.nodup _ _) i j hi hj hij
          (Nat.eq_of_mul_eq_mul_left hp he)
      · rintro a ha _ hb rfl
        obtain ⟨e,he,hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp hb
        obtain ⟨hp',hr'⟩ := hd e (List.mem_cons_of_mem _ he)
        have eq' := unique hp' hp hr' hr (Density.mem.mp hv).2.2 (Density.mem.mp hu).2.2 eq
        exact hn (eq' ▸ he)
  have hs : D.flatMap F ⊆ List.range' 1 N := by
    intro x h
    obtain ⟨d,hdm,hx'⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx'
    obtain ⟨hl,hu,_⟩ := Density.mem.mp hu
    have hh := (Nat.le_div_iff_mul_le (hd d hdm).1).mp (Nat.le_trans hu (hx d hdm))
    rw [Nat.mul_comm] at hh
    exact List.mem_range'_1.mpr ⟨Nat.mul_pos (hd d hdm).1 hl,by omega⟩
  simpa only [List.length_range'] using ni.length_le_of_subset hs

private theorem compare {a b : Nat} {D : List Nat} (F G : Nat → List Nat)
    (h : ∀ d ∈ D, a*(F d).length ≤ b*(G d).length) :
    a*(D.flatMap F).length ≤ b*(D.flatMap G).length := by
  induction D with
  | nil => simp
  | cons d D ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (h d (.head _)) (ih fun t ht => h _ (List.mem_cons_of_mem _ ht))

def cost (k : Nat) := (2*(128*(8*k)))^(128*(8*k))

/-- A relative density above a/b by 5/(8k) gives a bounded slice
with relative density above a/b by 1/(8k), measured against the smooth
population. Both the minimum slice length M and k are arbitrary. -/
theorem relative_slice (hk : 0 < k) (a b M : Nat) :
    ∃ H U : Nat, 0 < U ∧ ∀ N, U ≤ N → ∀ A : List Nat, A.Nodup →
      (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) → (8*k*a+5*b)*N < 8*k*b*A.length →
      ∃ d X Y : Nat, 0 < d ∧ M ≤ X ∧ X ≤ H ∧ d*X ≤ N ∧ X ≤ Y^(8*(8*k)) ∧
        X ≤ cost k * (points (SmallFactors Y) X).length ∧
        ∃ B : List Nat, B.Nodup ∧ (∀ x ∈ B, 1 ≤ x ∧ x ≤ X ∧ d*x ∈ A ∧ SmallFactors Y x) ∧
          (8*k*a+b)*(points (SmallFactors Y) X).length < 8*k*b*B.length := by
  let s := 8*k
  let g (_ : Nat) := 0
  have hs : 0 < s := by unfold s; omega
  obtain ⟨K,hK,T,ht⟩ := supply (m := M+1) (g := g) (fun _ => by simp [g]) s
  let m := K+s
  let Y := 2^(16*m)
  let H := 2^(128*m*s)
  have hm : 0 < m := by unfold m; omega
  have ly : 16*m < Y := Nat.lt_two_pow_self
  have sy : s ≤ Y := by unfold m at *; omega
  have ky : K ≤ Y := by unfold m at *; omega
  refine ⟨H,1+T+Y*Y+s*M,by omega,fun N hn A ha hb den => ?_⟩
  let X d := min H (N/d)
  let D := points (fun d => RoughPart Y d ∧ M ≤ X d) N
  let V d := points (SmallFactors Y) (X d)
  let W d := (V d).filter (fun u => decide (d*u ∈ A))
  let C := D.flatMap (fun d => (W d).map (d * ·))
  let E := points (fun n => ¬ Supply g (M+1) K n) N
  let P := points (Spike Y) N
  let Q := points (Big Y H) N
  have sub : A ⊆ List.range' 1 M ++ (E ++ (P ++ (Q ++ C))) := by
    intro n h
    obtain ⟨hl,hu⟩ := hb n h
    apply List.mem_append.mpr
    by_cases small : n ≤ M
    · exact Or.inl (List.mem_range'_1.mpr (by omega))
    right
    apply List.mem_append.mpr
    by_cases ok : Supply g (M+1) K n
    · right
      apply List.mem_append.mpr
      by_cases bad : Spike Y n
      · exact Or.inl (Density.mem.mpr ⟨hl,hu,bad⟩)
      right
      apply List.mem_append.mpr
      obtain ⟨d,u,rfl,hd,hu'⟩ := split Y hl
      have hp := Nat.pos_of_mul_pos_right hl
      have up := Nat.pos_of_mul_pos_left hl
      by_cases hlt : H < u
      · exact Or.inl (Density.mem.mpr ⟨hl,hu,bad,u,Nat.dvd_mul_left _ _,hu',hlt⟩)
      have lu := small_tail ky ok hd up (by omega)
      have xu : u ≤ X d := Nat.le_min.mpr ⟨by omega,(Nat.le_div_iff_mul_le hp).mpr
        (by rwa [Nat.mul_comm])⟩
      have mem : d ∈ D := Density.mem.mpr
        ⟨hp,Nat.le_trans (Nat.le_mul_of_pos_right _ up) hu,hd,Nat.le_trans lu xu⟩
      exact Or.inr (List.mem_flatMap.mpr ⟨d,mem,List.mem_map.mpr ⟨u,List.mem_filter.mpr
        ⟨Density.mem.mpr ⟨up,xu,hu'⟩,decide_eq_true h⟩,rfl⟩⟩)
    · exact Or.inl (Density.mem.mpr ⟨hl,hu,ok⟩)
  have large : (s*a+b)*N < s*b*C.length := by
    have h1 : s*E.length ≤ N := ht N (by omega)
    have h2 : s*P.length ≤ N := Nat.le_trans (Nat.mul_le_mul_right _ sy) (spikes Y N)
    have h3 : s*Q.length ≤ N := big_tail hm rfl (by omega)
    have h4 := ha.length_le_of_subset sub
    simp only [List.length_append,List.length_range'] at h4
    have h5 := Nat.mul_le_mul_left s h4
    simp only [Nat.mul_add] at h5
    have h6 : s*A.length ≤ 4*N+s*C.length := by omega
    have h7 := Nat.mul_le_mul_right b h6
    change (s*a+5*b)*N < s*b*A.length at den
    rw [Nat.add_mul, Nat.mul_right_comm s A.length, Nat.mul_right_comm 4, Nat.mul_right_comm s C.length] at h7
    rw [Nat.add_mul,Nat.mul_assoc 5] at den
    rw [Nat.mul_assoc 4] at h7
    rw [Nat.add_mul]
    omega
  have hx (d) (_ : d ∈ D) : X d ≤ N/d := Nat.min_le_right _ _
  have dp (d) (hd : d ∈ D) : 0 < d ∧ RoughPart Y d :=
    ⟨(Density.mem.mp hd).1,(Density.mem.mp hd).2.2.1⟩
  apply Classical.byContradiction
  intro no
  have le : s*b*C.length ≤ (s*a+b)*N := by
    refine Nat.le_trans (compare (b := s*a+b) (fun d => (W d).map (d * ·))
      (fun d => (V d).map (d * ·)) ?_) ?_
    · intro d hd
      have hp := (dp d hd).1
      have hu : X d ≤ H := Nat.min_le_left _ _
      have h1 := (Nat.le_div_iff_mul_le hp).mp (hx _ hd)
      rw [Nat.mul_comm] at h1
      have cap : X d ≤ cost k * (V d).length := by
        apply density hm rfl rfl
        rw [← Nat.pow_mul,show m*(128*s) = 128*m*s by grind]
        exact hu
      have ux : X d ≤ Y^(8*(8*k)) := by
        unfold Y
        rw [← Nat.pow_mul,show 16*m*(8*(8*k)) = 128*m*s by unfold s; grind]
        exact hu
      rw [List.length_map,List.length_map]
      apply Nat.le_of_not_gt
      intro gt
      refine no ⟨d,X d,Y,hp,(Density.mem.mp hd).2.2.2,hu,h1,ux,cap,W d,
        List.Nodup.sublist List.filter_sublist (Density.nodup _ _),?_,gt⟩
      intro x h
      obtain ⟨h,hh⟩ := List.mem_filter.mp h
      obtain ⟨l,r,small⟩ := Density.mem.mp h
      exact ⟨l,r,of_decide_eq_true hh,small⟩
    · exact Nat.mul_le_mul_left _ (disjoint (Density.nodup _ _) dp X hx)
  exact Nat.not_lt_of_ge le large

/-- The factor 8 k times cost k does not depend on M. The ambient
set A and its elements are completely arbitrary. -/
theorem dense_slice (hk : 0 < k) (M : Nat) :
    ∃ H U : Nat, ∀ N, U ≤ N → ∀ A : List Nat, A.Nodup →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → N ≤ k*A.length →
      ∃ d X : Nat, 0 < d ∧ M ≤ X ∧ X ≤ H ∧ d*X ≤ N ∧
        ∃ B : List Nat, B.Nodup ∧ (∀ x ∈ B, 1 ≤ x ∧ x ≤ X ∧ d*x ∈ A) ∧
          X ≤ 8*k*cost k * B.length := by
  obtain ⟨H,U,hU,hu⟩ := relative_slice hk 0 1 M
  refine ⟨H,U,fun N hn A ha hb den => ?_⟩
  have gt : (8*k*0+5*1)*N < 8*k*1*A.length := by
    rw [Nat.mul_one (8*k),Nat.mul_assoc 8 k A.length]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    omega
  obtain ⟨d,X,Y,hd,lo,hi,le,_,cap,B,nd,b,bd⟩ := hu N hn A ha hb gt
  refine ⟨d,X,hd,lo,hi,le,B,nd,fun x hx => ⟨(b x hx).1,(b x hx).2.1,(b x hx).2.2.1⟩,?_⟩
  simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.mul_one] at bd
  rw [Nat.mul_comm (8*k),Nat.mul_assoc]
  exact Nat.le_trans cap (Nat.mul_le_mul_left _ (Nat.le_of_lt bd))

end Erdos1206.FiniteSlices
