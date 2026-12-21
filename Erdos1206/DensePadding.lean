import Erdos1206.RootSeeds

/-!
For a direct child, discard the first prime of the scale. All remaining
factors may be appended using the dense-divisor rule. This allows padding
over a growing range of primes, with no unique factorization of the
scale into a padding and a label required.
-/
namespace Erdos1206.PrefixTree.DensePadding

variable {N h p a v : Nat}

/-- No proper nonunit divisor can be rough. If it contains p then its
complement is at least p. Otherwise the dense tail rules it out. -/
theorem child (node : Node N (p*a)) (hp : Sieve.Prime p)
    (least : ∀ k, 1 < k → k ∣ p*a → p ≤ k)
    (room : h*(p*a) ≤ N) (dense : DenseDivisors (h*p) a) :
    Child N (p*a) := by
  have pp := hp.1
  have pa := Nat.pos_of_mul_pos_left node.pos
  have le := Nat.le_mul_of_pos_right p pa
  refine ⟨node,by omega,?_⟩
  intro u c pu du
  apply Nat.le_of_not_gt
  intro lt
  by_cases d : p ∣ u
  · obtain ⟨k,e⟩ := du
    have pk : 1 < k := by
      apply Nat.lt_of_not_ge
      intro hk
      have := Nat.mul_le_mul_left u hk
      omega
    have b := least k pk ⟨u,by rw [e,Nat.mul_comm]⟩
    have z : p ≤ N/u := (Nat.le_div_iff_mul_le c.pos).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left u b) (e ▸ node.bound))
    have no := (c.rough p (by omega) z).symm.eq_one_of_dvd d
    omega
  · have co : u.Coprime p := by
      apply Nat.gcd_eq_one_iff.mpr
      intro r ru rp
      exact (hp.2 r rp).resolve_right (fun e => d (e ▸ ru))
    apply dense u pu (co.dvd_of_dvd_mul_left du)
    intro i pi hi
    rw [Nat.mul_assoc h] at hi
    exact c.rough i pi ((Nat.le_div_iff_mul_le c.pos).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_trans hi room))

/-- The label may itself be composite and need not be coprime to a. -/
theorem append_label (node : Node N (p*(a*v))) (hp : Sieve.Prime p)
    (least : ∀ k, 1 < k → k ∣ p*(a*v) → p ≤ k)
    (room : h*(p*(a*v)) ≤ N) (dense : DenseDivisors (h*p) a)
    (size : v ≤ h*p*a) : Child N (p*(a*v)) := by
  have pos := Nat.pos_of_mul_pos_left node.pos
  exact child node hp least room (dense.extend (Nat.pos_of_mul_pos_right pos)
    (Nat.pos_of_mul_pos_left pos) size)

/-! The lower estimate for squarefree padding uses a tilted jump probability.
At x = a/b put f(x) = x - (53/500)x/(2x+3) - (25/2)x/(x+15).
The inequality below clears the denominator in
(313/200) f(x) - (1+x) f'(x) + (2/3) (f(x+1) - f(x)) > 0. -/

private def pos (x y : Nat) :=
  1356000*x^7 + 21884932*x^6*y + 106250760*x^3*y^4 +
  109134225*x^2*y^5 + 17820000*y^7

private def neg (x y : Nat) :=
  2368600*x^5*y^2 + 93054557*x^4*y^3 + 46737000*x*y^6

private theorem large (u y : Nat) (hy : 0 < y) : neg (u+y) y < pos (u+y) y := by
  have eq : pos (u+y) y = neg (u+y) y +
      (1356000*u^7 + 31376932*u^6*y + 157416992*u^5*y^2 + 270836423*u^4*y^3 +
       195505172*u^3*y^4 + 202623143*u^2*y^5 + 247024094*u*y^6 + 114285760*y^7) := by
    unfold pos neg
    grind
  have := Nat.pow_pos (n := 7) hy
  omega

private theorem small (x u : Nat) (hy : 0 < x+u) : neg x (x+u) < pos x (x+u) := by
  have eq : pos x (x+u) = neg x (x+u) +
      (114285760*x^7 + 552976226*x^6*u + 1120479539*x^5*u^2 + 1112250733*x^4*u^3 +
       574566885*x^3*u^4 + 202932225*x^2*u^5 + 78003000*x*u^6 + 17820000*u^7) := by
    unfold pos neg
    grind
  have : 0 < x^7 ∨ 0 < u^7 := (show 0 < x ∨ 0 < u by omega).imp Nat.pow_pos Nat.pow_pos
  omega

theorem scalar (a b : Nat) (hb : 0 < b) :
    let s := 2*a+3*b
    let t := a+15*b
    let r := s+2*b
    let w := t+b
    300000*(a+b)*s^2*t^2*r*w + a*(49767*b*s*t^2+5868750*b*t*s^2)*r*w +
      b^3*(63600*s*t^2*w+37500000*t*s^2*r) <
    (469500*a+200000*b)*s^2*t^2*r*w +
      (a+b)*b^2*(95400*t^2+56250000*s^2)*r*w := by
  intro s t r w
  have h : neg a b < pos a b := by
    rcases Nat.le_total a b with l|l
    · simpa only [Nat.add_sub_of_le l] using small a (b-a) (by omega)
    · simpa only [Nat.sub_add_cancel l] using large (a-b) b hb
  have e : (469500*a+200000*b)*s^2*t^2*r*w +
      (a+b)*b^2*(95400*t^2+56250000*s^2)*r*w + neg a b =
      300000*(a+b)*s^2*t^2*r*w + a*(49767*b*s*t^2+5868750*b*t*s^2)*r*w +
      b^3*(63600*s*t^2*w+37500000*t*s^2*r) + pos a b := by
    unfold pos neg
    dsimp [w,r,t,s]
    grind
  omega

end Erdos1206.PrefixTree.DensePadding

namespace Erdos1206.PrefixTree.DensePadding
/-! For the tilted upper bound on the reciprocal mass with few prime
factors, put s = x/y. This is the cleared two-panel trapezoid bound
(1+s/5)(1+4/(s+2)+1/(s+1))/4 ≤ 21/25 + (1-4s/5)/5. -/
theorem jump_scalar (x y : Nat) (hy : 0 < y) (le : 4*x ≤ 5*y) :
    5*(5*y+x)*((x+y)*(x+2*y)+4*y*(x+y)+y*(x+2*y)) <
      4*(26*y-4*x)*(x+y)*(x+2*y) := by
  let z := 5*y-4*x
  have eq : z+4*x = 5*y := Nat.sub_add_cancel le
  have id :
      125*(8*y^3+40*x*y^2) = 125*(21*x^3+9*x^2*y) +
        (187*x^3 + 1759*x^2*z + 296*x*z^2 + 8*z^3) := by
    grind
  have pp : 0 < x^3 ∨ 0 < z^3 := (show 0 < x ∨ 0 < z by omega).imp Nat.pow_pos Nat.pow_pos
  have w : 26*y-4*x + 4*x = 26*y := by omega
  have e :
      4*(26*y-4*x)*(x+y)*(x+2*y) + (21*x^3+9*x^2*y) =
      5*(5*y+x)*((x+y)*(x+2*y)+4*y*(x+y)+y*(x+2*y)) + (8*y^3+40*x*y^2) := by
    grind
  omega

end Erdos1206.PrefixTree.DensePadding

namespace Erdos1206.PrefixTree.DensePadding
private theorem coprime_factor {a b c : Nat} (ha : a ∣ b) (hb : Nat.Coprime b c) :
    Nat.Coprime a c := by
  apply Nat.gcd_eq_one_iff.mpr
  intro r ra rc
  exact Nat.gcd_eq_one_iff.mp hb r (Nat.dvd_trans ra ha) rc

/-- At least two distinct rough parts in the same dyadic length band.
If they carry the dilated bases d*x at m or more scales starting with 1,
one can divide all parts by a single factor D of d. The resulting parts
divide their original bases x, with lengths and roughness preserved.
The bound at the largest scale and divisibility at scale 1 suffice. -/
theorem strip {ι : Type} (i₀ : ι) {x T : ι → Nat} {d N m h : Nat}
    (other : ∀ i, ∃ j, T i ≠ T j)
    (pd : 0 < d) (px : ∀ i, 0 < x i) (pt : ∀ i, 0 < T i)
    (mult : 2 ≤ m)
    (fit : ∀ i, m*(d*x i) ≤ N) (div : ∀ i, T i ∣ d*x i)
    (band : ∀ i, h ≤ N/T i ∧ N/T i < 2*h)
    (rough : ∀ i k, 0 < k → k ≤ N/T i → Nat.Coprime (T i) k) :
    ∃ (D : Nat) (t : ι → Nat), 0 < D ∧ D ∣ d ∧
      ∀ i, D*t i = T i ∧ 1 < t i ∧ t i ∣ x i ∧
        m*x i ≤ N/D ∧ N/D/t i = N/T i ∧
        ∀ k, 0 < k → k ≤ N/D/t i → Nat.Coprime (t i) k := by
  have cross (i j : ι) : Nat.gcd (T i) d ∣ Nat.gcd (T j) d := by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    obtain ⟨c,e⟩ := div j
    have cp : 0 < c := Nat.pos_of_mul_pos_left (e ▸ Nat.mul_pos pd (px j) : 0 < T j*c)
    have w : m*c ≤ N/T j := (Nat.le_div_iff_mul_le (pt j)).mpr (by
      rw [Nat.mul_assoc,Nat.mul_comm c,← e]
      exact fit j)
    have sm : c ≤ N/T i := by
      have := Nat.le_trans (Nat.mul_le_mul_right c mult) w
      have := band j
      have := band i
      omega
    apply (coprime_factor (Nat.gcd_dvd_left _ _) (rough i c cp sm)).dvd_of_dvd_mul_right
    rw [← e]
    exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _)
  let D := Nat.gcd (T i₀) d
  let t := fun i => T i/D
  have dp : 0 < D := Nat.gcd_pos_of_pos_left _ (pt i₀)
  have dd : D ∣ d := Nat.gcd_dvd_right _ _
  have g (i : ι) : Nat.gcd (T i) d = D := Nat.dvd_antisymm (cross i i₀) (cross i₀ i)
  have eq (i : ι) : D*t i = T i :=
    Nat.mul_div_cancel' (g i ▸ Nat.gcd_dvd_left (T i) d : D ∣ T i)
  have tp (i : ι) : 0 < t i := Nat.pos_of_mul_pos_left (by rw [eq i]; exact pt i : 0 < D*t i)
  refine ⟨D,t,dp,dd,fun i => ⟨eq i,?_,?_,?_,?_,?_⟩⟩
  · obtain ⟨j,ne⟩ := other i
    apply Nat.lt_of_not_ge
    intro le
    have one : t i = 1 := by have := tp i; omega
    have a : T i = D := by rw [← eq i,one,Nat.mul_one]
    have b : 2 ≤ t j := by
      have diff : t j ≠ 1 := fun e => ne (by rw [a,← eq j,e,Nat.mul_one])
      have := tp j
      omega
    have hi := Nat.lt_mul_of_div_lt (band i).2 (pt i)
    have lo := (Nat.le_div_iff_mul_le (pt j)).mp (band j).1
    rw [a, Nat.mul_comm 2, Nat.mul_assoc,Nat.mul_comm 2] at hi
    rw [← eq j] at lo
    exact (Nat.not_le_of_lt hi) (Nat.le_trans
      (Nat.mul_le_mul_left h (Nat.mul_le_mul_left D b)) lo)
  · apply Nat.dvd_of_mul_dvd_mul_left dp
    rw [eq,← g,← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.dvd_mul_right _ _) (div i)
  · apply (Nat.le_div_iff_mul_le dp).mpr
    rw [Nat.mul_assoc,Nat.mul_comm (x i)]
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd pd dd))) (fit i)
  · rw [Nat.div_div_eq_div_mul,eq]
  · intro k pk hk
    rw [Nat.div_div_eq_div_mul,eq] at hk
    exact coprime_factor (show t i ∣ T i by rw [← eq]; exact Nat.dvd_mul_left _ _)
      (rough i k pk hk)

private theorem common_factor (J : List Nat) (k : Nat) :
    k ∣ J.foldr Nat.gcd 0 ↔ ∀ j ∈ J, k ∣ j := by
  induction J with
  | nil => simp
  | cons j J ih =>
    rw [List.foldr_cons,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left _ _),
      Nat.dvd_trans h (Nat.gcd_dvd_right _ _)⟩,fun h => Nat.dvd_gcd h.1 h.2⟩

private theorem scale_factor (J : List Nat) (x : Nat) :
    (J.map (· * x)).foldr Nat.gcd 0 = J.foldr Nat.gcd 0 * x := by
  induction J with
  | nil => simp
  | cons j J ih => rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih,Nat.gcd_mul_right]

/-- A possibly nonconsecutive set of scales reduces to a single
divisor assignment at a common height. Distinct parts stay distinct,
and the lengths are unchanged. Only the rough condition is retained. -/
theorem strip_scales {ι : Type} (i₀ : ι) {x T : ι → Nat} {J : List Nat} {N h : Nat}
    (other : ∀ i, ∃ j, T i ≠ T j)
    (px : ∀ i, 0 < x i) (pt : ∀ i, 0 < T i)
    (nd : J.Nodup) (pos : ∀ j ∈ J, 0 < j) (mult : 2 ≤ J.length)
    (sites : ∀ i, ∀ j ∈ J, j*x i ≤ N ∧ T i ∣ j*x i)
    (band : ∀ i, h ≤ N/T i ∧ N/T i < 2*h)
    (rough : ∀ i k, 0 < k → k ≤ N/T i → Nat.Coprime (T i) k) :
    ∃ (D : Nat) (t : ι → Nat), 0 < D ∧ (∀ j ∈ J, D ∣ j) ∧
      ∀ i, D*t i = T i ∧ 1 < t i ∧ t i ∣ x i ∧
        J.length*x i ≤ N/D ∧ N/D/t i = N/T i ∧
        ∀ k, 0 < k → k ≤ N/D/t i → Nat.Coprime (t i) k := by
  let d := J.foldr Nat.gcd 0
  have dv : ∀ j ∈ J, d ∣ j := (common_factor J d).mp (Nat.dvd_refl _)
  have pd : 0 < d := by
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < J.length))
    exact Nat.pos_of_dvd_of_pos (dv _ hj) (pos _ hj)
  have div (i : ι) : T i ∣ d*x i := by
    unfold d
    rw [← scale_factor,common_factor]
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact (sites i j hj).2
  have fit (i : ι) : J.length * (d*x i) ≤ N := by
    have dp := Nat.mul_pos pd (px i)
    have inj : (J.map (· / d)).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ nd
      intro a b ha hb ne eq
      exact ne (by rw [← Nat.div_mul_cancel (dv _ ha),eq,Nat.div_mul_cancel (dv _ hb)])
    have sub : J.map (· / d) ⊆ List.range' 1 (N/(d*x i)) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      have p := Nat.div_pos (Nat.le_of_dvd (pos _ hj) (dv _ hj)) pd
      have e : j/d ≤ N/(d*x i) := (Nat.le_div_iff_mul_le dp).mpr (by
        rw [← Nat.mul_assoc,Nat.div_mul_cancel (dv _ hj)]
        exact (sites i j hj).1)
      exact List.mem_range'_1.mpr ⟨p,by omega⟩
    have le := inj.length_le_of_subset sub
    rw [List.length_map,List.length_range'] at le
    exact (Nat.le_div_iff_mul_le dp).mp le
  obtain ⟨D,t,p,b,r⟩ := strip i₀ other pd px pt mult fit div band rough
  exact ⟨D,t,p,fun j hj => Nat.dvd_trans b (dv j hj),r⟩

end Erdos1206.PrefixTree.DensePadding
