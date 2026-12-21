import Erdos1206.Conic

/-!
For a³ + b³ = c³ + d³ and a < c ≤ d < b, write
u = a+b, v = b-d, w = b-c, k = c+d-a-b. All four are positive.
The equation in u,v,w is symmetric and k divides 12uvw. Factoring k
accordingly, one of the three factors g has (k/g)³ ≤ k² ≤ 4N².
We can therefore specify one of u,v,w, a divisor g, and the short
quotient k/g. For fixed u and k the two remaining variables lie on
a conic. This gives a count of order N^(5/3+ε).
-/

namespace Erdos1206.Collisions

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Good (N : Nat) (q : Quad) : Prop :=
  0 < q.a ∧ q.a < q.c ∧ q.c ≤ q.d ∧ q.d < q.b ∧ q.b ≤ N ∧
  q.a^3+q.b^3 = q.c^3+q.d^3

structure Param where
  u : Nat
  v : Nat
  w : Nat
  k : Nat

def params (q : Quad) : Param :=
  ⟨q.a+q.b,q.b-q.d,q.b-q.c,q.c+q.d-(q.a+q.b)⟩

def Shape (N : Nat) (p : Param) : Prop :=
  0 < p.k ∧ 0 < p.u ∧ p.u+p.k ≤ 2*N ∧ p.v ≤ p.w ∧ p.v+p.k ≤ 2*N ∧ p.w ≤ 2*N ∧
  12*p.u*p.v*p.w + 6*p.k*(p.u*p.v+p.u*p.w+p.v*p.w) =
    p.k^3 + 3*p.k*(p.u^2+p.v^2+p.w^2)

private def Short (R u k : Nat) : Prop :=
  ∃ g, g ∣ 12*u ∧ ∃ j, (0 < j ∧ j ≤ R) ∧ k = g*j

private def Restricted (N R : Nat) (p : Param) := Shape N p ∧ Short R p.u p.k

theorem gap {a b c d : Nat} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (he : a^3+b^3 = c^3+d^3) : a+b < c+d := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hdb)
  have ha : a < d := by omega
  have hp : 0 < v := by omega
  have h1 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left ha (by decide : 2 ≠ 0)) hp
  have h2 := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (n := 2) hp)
  have hc : (a+v)^3 < c^3 := by rw [hv] at he; grind
  have := Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (Nat.pow_le_pow_left h 3) hc)
  omega

theorem symmetric {N : Nat} {q : Quad} (h : Good N q) :
    let p := params q
    12*p.u*p.v*p.w + 6*p.k*(p.u*p.v+p.u*p.w+p.v*p.w) =
      p.k^3 + 3*p.k*(p.u^2+p.v^2+p.w^2) := by
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨_,hac,hcd,hdb,_,he⟩ := h
  change a < c at hac
  change c ≤ d at hcd
  change d < b at hdb
  change a^3+b^3 = c^3+d^3 at he
  have hg := gap hac hcd hdb he
  let u := a+b
  let v := b-d
  let w := b-c
  let k := c+d-(a+b)
  have hu : u = a+b := rfl
  have hv : b = d+v := by unfold v; omega
  have hw : b = c+w := by unfold w; omega
  have hk : c+d = a+b+k := by unfold k; omega
  change 12*u*v*w+6*k*(u*v+u*w+v*w) = k^3+3*k*(u^2+v^2+w^2)
  grind

theorem params_inj {N : Nat} {q q' : Quad} (h : Good N q) (h' : Good N q')
    (he : params q = params q') : q = q' := by
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨a',b',c',d'⟩ := q'
  simp only [Good] at h h'
  have := gap h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2
  have := gap h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.2
  simp only [params,Param.mk.injEq] at he
  congr 1 <;> omega

private theorem short_of_max {R u k i j l : Nat} (hk : 0 < k) (hr : k^2 ≤ R^3)
    (he : k = i*j*l) (hd : i ∣ 12*u) (hj : j ≤ i) (hl : l ≤ i) : Short R u k := by
  have hp : 0 < j*l := Nat.pos_of_mul_pos_left (show 0 < i*(j*l) by rw [← Nat.mul_assoc,← he]; exact hk)
  refine ⟨i,hd,j*l,⟨hp,?_⟩,by rw [he,Nat.mul_assoc]⟩
  have h1 := Nat.mul_le_mul hj hl
  have h2 := Nat.mul_le_mul_right ((j*l)^2) h1
  have h3 : (j*l)^3 ≤ k^2 := by rw [he]; grind
  exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans h3 hr)
    (Nat.pow_lt_pow_left h (by decide))

private theorem short {R N : Nat} (hr : (2*N)^2 ≤ R^3) {p : Param} (h : Shape N p) :
    Short R p.u p.k ∨ Short R p.v p.k ∨ Short R p.w p.k := by
  obtain ⟨hk,_,hu,_,_,_,he⟩ := h
  have h1 : p.k ∣ 12*p.u*p.v*p.w := by
    have h2 : p.k ∣ 6*p.k*(p.u*p.v+p.u*p.w+p.v*p.w) :=
      Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
    apply (Nat.dvd_add_iff_left h2).mpr
    rw [he]
    exact ⟨p.k^2+3*(p.u^2+p.v^2+p.w^2),by grind⟩
  obtain ⟨ij,l,hij,hl,hijl⟩ := Nat.dvd_mul.mp h1
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hij
  have hkr := Nat.le_trans (Nat.pow_le_pow_left (show p.k ≤ 2*N by omega) 2) hr
  rcases Nat.le_total j i with h | h
  · rcases Nat.le_total l i with hh | hh
    · exact Or.inl (short_of_max hk hkr hijl.symm hi h hh)
    · exact Or.inr (Or.inr (short_of_max (j := i) (l := j) hk hkr (by grind)
        (Nat.dvd_trans hl (Nat.dvd_mul_left _ _)) hh (by omega)))
  · rcases Nat.le_total l j with hh | hh
    · exact Or.inr (Or.inl (short_of_max (j := i) (l := l) hk hkr (by grind)
        (Nat.dvd_trans hj (Nat.dvd_mul_left _ _)) h hh))
    · exact Or.inr (Or.inr (short_of_max (j := i) (l := j) hk hkr (by grind)
        (Nat.dvd_trans hl (Nat.dvd_mul_left _ _)) (by omega) hh))

def first (q : Quad) := params q
def second (q : Quad) : Param :=
  let p := params q
  ⟨p.v,p.w,p.u,p.k⟩
def third (q : Quad) : Param :=
  let p := params q
  ⟨p.w,p.v,p.u,p.k⟩

private theorem classify {R N : Nat} (hr : (2*N)^2 ≤ R^3) {q : Quad} (h : Good N q) :
    Restricted N R (first q) ∨ Restricted N R (second q) ∨ Restricted N R (third q) := by
  have he := symmetric h
  obtain ⟨ha,hac,hcd,hdb,hb,hc⟩ := h
  have := gap hac hcd hdb hc
  have h1 : Shape N (params q) := by
    refine ⟨?_,?_,?_,?_,?_,?_,he⟩ <;> simp only [params] <;> omega
  rcases short hr h1 with hs | hs | hs
  · exact Or.inl ⟨h1,hs⟩
  · refine Or.inr (Or.inl ⟨?_,hs⟩)
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [second,params] at he ⊢ <;> first | omega | grind
  · refine Or.inr (Or.inr ⟨?_,hs⟩)
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [third,params] at he ⊢ <;> first | omega | grind

private def coord (p : Param) : Conic.Pair := (3*p.u*(p.v+p.w+p.k),p.w-p.v)

private def rhs (u k : Nat) := 3*u*((u+k)^3-u^3)

private theorem eqn {N : Nat} {p : Param} (h : Shape N p) :
    Conic.Eqn (9*p.u*(p.u+p.k)) (rhs p.u p.k) (coord p) := by
  obtain ⟨hk,_,_,hv,_,_,he⟩ := h
  have hw : p.w = p.v + (p.w-p.v) := by omega
  have hu : p.u^3 ≤ (p.u+p.k)^3 := Nat.pow_le_pow_left (by omega) _
  have hh := Nat.sub_add_cancel hu
  simp only [Conic.Eqn,rhs,coord]
  grind

private theorem fixed {T N u k : Nat} (ht : FewDivisors (576*N^4) T)
    (hu : 0 < u) (hk : 0 < k) (hub : u+k ≤ 2*N) :
    Count (fun p => Shape N p ∧ p.u = u ∧ p.k = k) (T*(T*T)) := by
  have hp : 0 < rhs u k := Nat.mul_pos (Nat.mul_pos (by decide) hu)
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by decide)))
  have hb : rhs u k ≤ 576*N^4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (show u ≤ 2*N by omega))
      (Nat.le_trans (Nat.sub_le ((u+k)^3) (u^3)) (Nat.pow_le_pow_left hub 3))
    unfold rhs
    grind
  apply (Conic.count ht hp hb (9*u*(u+k))
    (Nat.mul_pos (Nat.mul_pos (by decide) hu) (by omega))).pull coord
  · rintro p ⟨h,rfl,rfl⟩
    refine ⟨eqn h,?_⟩
    obtain ⟨_,_,_,_,h1,h2,_⟩ := h
    have := Nat.pow_le_pow_left (Nat.mul_le_mul
      (Nat.mul_le_mul_left 3 (show p.u ≤ 2*N by omega))
      (show p.v+p.w+p.k ≤ 4*N by omega)) 2
    simp only [coord]
    grind
  · rintro ⟨u,v,w,k⟩ ⟨h,rfl,rfl⟩ ⟨u',v',w',k'⟩ ⟨h',hu',hk'⟩ he
    simp only [coord,Prod.mk.injEq,Shape] at h h' hu' hk' he
    subst u' k'
    have := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hu) he.1
    congr 1 <;> omega

private theorem restricted {T N : Nat} (ht : FewDivisors (576*N^4) T) (R : Nat) :
    Count (Restricted N R) (2*N*(T*(R*(T*(T*T))))) := by
  apply (Count.interval (2*N)).index (fun u p => p.u = u)
  · rintro p ⟨⟨_,hu,hb,_⟩,_⟩
    exact ⟨p.u,⟨hu,by omega⟩,rfl⟩
  rintro u ⟨hu,hb⟩
  have h12 : 12*u ≤ 576*N^4 := by
    have := Nat.pow_le_pow_right (show 0 < N by omega) (show 1 ≤ 4 by decide)
    rw [Nat.pow_one] at this
    omega
  apply (ht (12*u) (by omega) h12).index (fun g p => ∃ j, (0 < j ∧ j ≤ R) ∧ p.k = g*j)
  · rintro p ⟨⟨_,hs⟩,rfl⟩
    exact hs
  intro g hg
  apply (Count.interval R).index (fun j p => p.k = g*j)
  · exact fun _ hp => hp.2
  rintro j ⟨hj,_⟩
  have hk := Nat.mul_pos (Nat.pos_of_dvd_of_pos hg (by omega)) hj
  by_cases h : u+g*j ≤ 2*N
  · exact (fixed ht hu hk h).mono (fun p hp => ⟨hp.1.1.1.1,hp.1.1.2,hp.2⟩)
  · apply Count.empty
    rintro p ⟨⟨⟨⟨hshape,_⟩,rfl⟩,_⟩,he⟩
    have := hshape.2.2.1
    omega

/-- All collisions, including the case c=d. Only the divisor bound and
an upper bound for the cube root of 4N² enter the estimate. -/
theorem count {N T R : Nat} (ht : FewDivisors (576*N^4) T) (hr : (2*N)^2 ≤ R^3) :
    Count (Good N) (6*N*R*T^4) := by
  have hc := restricted ht R
  have a : Count (fun q => Good N q ∧ Restricted N R (first q)) (2*N*(T*(R*(T*(T*T))))) :=
    hc.pull first (fun _ h => h.2) (fun _ h _ h' => params_inj h.1 h'.1)
  have b : Count (fun q => Good N q ∧ Restricted N R (second q)) (2*N*(T*(R*(T*(T*T))))) := by
    apply hc.pull second (fun _ h => h.2)
    intro q h q' h' he
    apply params_inj h.1 h'.1
    simp only [second,params,Param.mk.injEq] at he ⊢
    exact ⟨he.2.2.1,he.1,he.2.1,he.2.2.2⟩
  have c : Count (fun q => Good N q ∧ Restricted N R (third q)) (2*N*(T*(R*(T*(T*T))))) := by
    apply hc.pull third (fun _ h => h.2)
    intro q h q' h' he
    apply params_inj h.1 h'.1
    simp only [third,params,Param.mk.injEq] at he ⊢
    exact ⟨he.2.2.1,he.2.1,he.1,he.2.2.2⟩
  apply ((a.union (b.union c)).le (show _ ≤ 6*N*R*T^4 from by grind)).mono
  intro q h
  rcases classify hr h with h1 | h2 | h3
  · exact Or.inl ⟨h,h1⟩
  · exact Or.inr (Or.inl ⟨h,h2⟩)
  · exact Or.inr (Or.inr ⟨h,h3⟩)

end Erdos1206.Collisions
