import Erdos1206.ClosureFactors
import Erdos1206.NormCount

/-! Finite bounds for the number of moduli obstructing closure. -/
namespace Erdos1206.PrefixTree.ClosureFactors
open Sieve ThinCopies

variable {B D h w K X R m : Nat}

private theorem signed (h : Nat) : Count (fun x : Int => x.natAbs ≤ h) (2*h+1) := by
  refine ⟨(List.range (2*h+1)).map fun j : Nat => (j:Int)-h,by simp,?_⟩
  intro x hx
  exact List.mem_map.mpr ⟨(x+h).toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem fixed_sum (few : FewDivisors B D) (pos : 0 < m) (small : m ≤ B)
    (R : Nat) :
    Count (fun w => 0 < w ∧ ∃ x y : Int, ∃ a : Code w m x y, a.d ≤ R ∧ quad x y ≤ B)
      (R * (D * (D*(D*6)))) := by
  apply (Count.interval R).index (fun d w => ∃ x y : Int, ∃ a : Code w m x y,
    a.d = d ∧ quad x y ≤ B)
  · rintro w ⟨pw,x,y,a,le,b⟩
    exact ⟨_,⟨Nat.pos_of_mul_pos_left (show 0 < a.c*a.d by rwa [a.modulus]),le⟩,x,y,a,rfl,b⟩
  intro d hd
  apply (few m pos small).index (fun s w => ∃ x y : Int, ∃ a : Code w m x y,
    a.d = d ∧ a.s = s ∧ quad x y ≤ B)
  · rintro w ⟨_,x,y,a,rfl,b⟩
    exact ⟨a.s,⟨a.t,a.product.symm⟩,x,y,a,rfl,rfl,b⟩
  intro s hs
  let n := d^3*(m/s)
  have dn := Nat.pos_of_dvd_of_pos hs pos
  have pn : 0 < n := Nat.mul_pos (Nat.pow_pos hd.1) (Nat.div_pos (Nat.le_of_dvd pos hs) dn)
  have eq {w : Nat} {x y : Int} (a : Code w m x y) (i : a.d = d) (j : a.s = s) :
      quad x y = n := by
    unfold n
    have e : s*a.t = m := j ▸ a.product
    rw [a.quadratic,i,show m/s = a.t from (congrArg (·/s) e.symm).trans (Nat.mul_div_cancel_left _ dn)]
  by_cases b : n ≤ B
  · rw [← Nat.mul_one (D*(D*6))]
    apply (Eisenstein.norm_count few pn b).index (fun z w =>
      ∃ a : Code w m z.1 z.2, a.d = d ∧ a.s = s)
    · rintro w ⟨_,x,y,a,i,j,_⟩
      have l : (Eisenstein.norm (x,y)).natAbs = n := eq a i j
      refine ⟨(x,y),?_,a,i,j⟩
      rw [← l,Int.natAbs_of_nonneg (Eisenstein.norm_nn _)]
    · intro z _
      apply Count.single
      rintro w ⟨_,a,i,j⟩ w' ⟨_,a',i',j'⟩
      exact a.unique a' pos (i.trans i'.symm) (j.trans j'.symm)
  · apply Count.empty
    rintro w ⟨_,x,y,a,i,j,l⟩
    exact b ((eq a i j) ▸ l)

def obstruction (h K X w : Nat) :=
  Bad h w ∧ w ≤ X ∧ ∀ p, Prime p → p ∣ w → 5 ≤ p ∧ K < p

/-- Two bounds on the index d. The first is useful for all large
moduli. The second saves a full factor K for rough moduli. -/
theorem bad_count (few : FewDivisors (2*h^3+3*(h+1)^2*X^2) D)
    (bound : 3*(h+1)^2*X^2 ≤ R^3 ∨ (3*(h+1)^2 ≤ K ∧ X ≤ K*R)) :
    Count (obstruction h K X) ((2*h+1)*((2*h+1)*(R*(D*(D*(D*6)))))) := by
  let B := 2*h^3+3*(h+1)^2*X^2
  let good := fun (u v : Int) (w : Nat) =>
    0 < (u^3+v^3).natAbs ∧ ∃ x y : Int, ∃ a : Code w (u^3+v^3).natAbs x y,
      a.d ≤ R ∧ quad x y ≤ B
  apply (signed h).index (fun u w => ∃ v, v.natAbs ≤ h ∧ good u v w)
  · rintro w ⟨bad,b,r⟩
    obtain ⟨u,v,x,y,bu,bv,pm,bx,by',⟨a⟩⟩ := bad_code bad (fun p hp dv => (r p hp dv).1)
    have pw := bad.1
    have ub : 3*(h+1)^2*w^2 ≤ 3*(h+1)^2*X^2 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left b 2)
    refine ⟨u,bu,v,bv,pm,x,y,a,?_,?_⟩
    · rcases bound with l|⟨l,o⟩
      · exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
          (Nat.le_trans (a.size pm bx by').1 (Nat.le_trans ub l))
      obtain ⟨p,hp,v⟩ := Representative.factor pw
      have kw := Nat.lt_of_lt_of_le (r p hp v).2 (Nat.le_of_dvd (by omega : 0 < w) v)
      have := rough_bound a (by omega) pm bx by' (by omega) (fun p hp v => (r p hp v).2)
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le this (Nat.le_trans b o)))
    · have l := Int.natAbs_add_le (x^2-x*y) (y^2)
      have k := Int.natAbs_sub_le (x^2) (x*y)
      rw [Int.natAbs_pow] at l
      rw [Int.natAbs_pow,Int.natAbs_mul] at k
      have := Nat.pow_le_pow_left bx 2
      have := Nat.pow_le_pow_left by' 2
      have := Nat.mul_le_mul bx by'
      rw [← Nat.pow_two] at this
      rw [Nat.mul_pow (h+1) w] at *
      rw [Nat.mul_assoc 3] at ub
      unfold B quad
      omega
  intro u bu
  apply (signed h).index (fun v w => good u v w) (fun _ x => x.2)
  intro v bv
  have mb : (u^3+v^3).natAbs ≤ B := by
    have b := Int.natAbs_add_le (u^3) (v^3)
    rw [Int.natAbs_pow,Int.natAbs_pow] at b
    have := Nat.pow_le_pow_left bu 3
    have := Nat.pow_le_pow_left bv 3
    unfold B
    omega
  by_cases pos : 0 < (u^3+v^3).natAbs
  · apply (fixed_sum few pos mb R).mono
    intro w x
    exact ⟨Nat.lt_trans Nat.zero_lt_one x.1.1.1.1,x.2.2⟩
  · exact Count.empty (fun _ x => pos x.2.1)

/-- For inputs bounded by A times a fixed positive power, one can take a
common divisor bound linear in the base of that power. -/
private theorem fewPower (A t : Nat) (pt : 0 < t) :
    ∃ C, ∀ T, FewDivisors (A*T^t) (C*T) := by
  let c := ((t:Nat)^t)^(2^t-2)
  refine ⟨c*A,?_⟩
  intro T n p b
  obtain ⟨l,len,cov⟩ := Divisors.cover t pt n p
  refine ⟨l,(Nat.pow_le_pow_iff_left (Nat.ne_of_gt pt)).mp ?_,cov⟩
  rw [Nat.mul_pow]
  exact Nat.le_trans len (Nat.le_trans (Nat.mul_le_mul_left c b) (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.ne_of_gt pt) _)))

def avoid (h w : Nat) :=
  (1 < w ∧ w ≤ h+4) ∨ (Bad h w ∧ ∀ p, Prime p → p ∣ w → 5 ≤ p)

theorem avoid_gt (b : avoid h w) : 1 < w := b.elim And.left (fun a => a.1.1)

private theorem round9 {U : Nat} (p : 0 < U) :
    ∃ T : Nat, 0 < T ∧ U ≤ T^9 ∧ T^9 ≤ 2^9*U := by
  obtain ⟨T,lo,hi⟩ := Divisors.least (P := fun t => U ≤ t^9)
    ⟨U,Nat.le_self_pow (by decide) _⟩
  cases T with
  | zero => simp at lo; omega
  | succ T =>
    refine ⟨_,Nat.succ_pos _,lo,?_⟩
    by_cases z : T = 0
    · subst T; simp; omega
    have := Nat.le_of_not_ge (fun h => Nat.not_succ_le_self T (hi T h))
    have l := Nat.pow_le_pow_left (show T+1 ≤ 2*T by omega) 9
    rw [Nat.mul_pow] at l
    exact Nat.le_trans l (Nat.mul_le_mul_left _ (by omega))

/-- The excluded divisors, including all small nontrivial divisors,
have a power saving for every fixed length. -/
theorem avoid_sparse (h : Nat) : Sparse (avoid h) := by
  let A := 2*h^3+3*(h+1)^2*2^8
  obtain ⟨C,fc⟩ := fewPower A 72 (by decide)
  let F := (2*h+1)*((2*h+1)*(A*(C*(C*(C*6)))))
  refine ⟨(h+4)+F*(2^9)^3,?_⟩
  intro U pu
  obtain ⟨T,p,lo,hi⟩ := round9 pu
  have b : 2*h^3+3*(h+1)^2*((2*U)^4)^2 ≤ A*T^72 := by
    unfold A
    rw [Nat.add_mul,← Nat.pow_mul,Nat.mul_pow,← Nat.mul_assoc (3*(h+1)^2) (2^8) (U^8)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos p))
      (Nat.mul_le_mul_left _ (by simpa only [← Nat.pow_mul] using Nat.pow_le_pow_left lo 8))
  have few : FewDivisors (2*h^3+3*(h+1)^2*((2*U)^4)^2) (C*T) :=
    fun m pm le => fc T m pm (Nat.le_trans le b)
  have size : 3*(h+1)^2*((2*U)^4)^2 ≤ (A*T^24)^3 := by
    rw [Nat.mul_pow A,← Nat.pow_mul T]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) b)
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  have count := bad_count (K := 0) few (.inl size)
  have e : (2*h+1)*((2*h+1)*((A*T^24)*(C*T*(C*T*(C*T*6))))) = F*(T^9)^3 := by
    unfold F
    rw [← Nat.pow_mul,show 9*3 = 24+3 from rfl,Nat.pow_add,Nat.pow_succ T 2,Nat.pow_two T]
    ac_rfl
  rw [e] at count
  apply Count.le (Count.mono ((Count.interval (h+4)).union count) ?_)
  · rw [Nat.add_mul,Nat.mul_assoc F]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos pu))
      (Nat.mul_le_mul_left _ (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hi _))
  rintro w ⟨a,_,s⟩
  rcases a with ⟨u,v⟩|⟨bad,k⟩
  · exact Or.inl ⟨by omega,v⟩
  exact Or.inr ⟨bad,Nat.le_of_lt s,fun p hp dv => ⟨k p hp dv,Nat.lt_trans Nat.zero_lt_one hp.1⟩⟩

end Erdos1206.PrefixTree.ClosureFactors

namespace Erdos1206.PrefixTree
open ClosureFactors

/-- Fixed-height frequencies in (369) have positive lower density.
This is unconditional. The constant here depends on h. -/
theorem many_nodes {h : Nat} (p : 0 < h) :
    ∃ k M : Nat, 0 < k ∧ ∀ N, M ≤ N →
      N ≤ k*((scales N).filter (fun t => N/t == h)).length := by
  obtain ⟨k,M,u,w⟩ := ThinCopies.window_for p (avoid_sparse h) (fun _ b => avoid_gt b)
  refine ⟨k,M,u,?_⟩
  intro N n
  obtain ⟨L,nd,sz,f⟩ := w N n
  apply Nat.le_trans sz
  apply Nat.mul_le_mul_left
  apply nd.length_le_of_subset
  intro t ht
  obtain ⟨⟨lo,hi⟩,free⟩ := f t ht
  have pt := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have size := (Nat.div_lt_iff_lt_mul pt).mpr hi
  have len := (Nat.le_div_iff_mul_le pt).mpr (show h*t ≤ N by rwa [Nat.mul_comm])
  have eq : N/t = h := by omega
  have rough (d : Nat) (dv : d ∣ t) (b : 1 < d) : h+4 < d :=
    Nat.lt_of_not_ge fun le => free d (.inl ⟨b,le⟩) dv
  refine List.mem_filter.mpr ⟨mem_scales.mpr (of_free pt
    (Nat.le_trans (Nat.le_mul_of_pos_right _ p) lo) ?_ ?_),beq_iff_eq.mpr eq⟩
  · intro i pi bi
    apply Nat.gcd_eq_one_iff.mpr
    intro d dt di
    have := Nat.le_of_dvd pi di
    have := Nat.pos_of_dvd_of_pos di pi
    exact Classical.byContradiction fun ne =>
      Nat.not_lt_of_ge (by omega) (rough d dt (by omega))
  · rw [eq]
    intro d bad dv
    exact free d (.inr ⟨bad,fun l hl dl => by
      have := rough l (Nat.dvd_trans dl dv) hl.1
      omega⟩) dv

end Erdos1206.PrefixTree
