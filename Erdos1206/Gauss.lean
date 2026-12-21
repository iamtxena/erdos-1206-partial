import Erdos1206.Eisenstein

/-!
The Eisenstein ring is Euclidean. Two applications of Bézout split
any pair of nonzero elements whose norms are in the ratio p : q.
We also give an explicit integral basis for the kernel of a primitive
two by two matrix modulo a divisor of its determinant.
-/

namespace Erdos1206.Eisenstein

variable {a b c d u v x y : E} {p q m : Nat}

theorem norm_scale (n : Int) (a : E) : norm (smul n a) = n^2 * norm a := by
  simp only [norm,smul]; grind

theorem norm_nn (a : E) : 0 ≤ norm a := by
  by_cases h : a = (0,0)
  · rw [h]; decide
  exact Int.le_of_lt (norm_pos h)

theorem emul_comm (a b : E) : mul a b = mul b a := by
  simp only [mul,Prod.mk.injEq]; constructor <;> grind

theorem emul_assoc (a b c : E) : mul (mul a b) c = mul a (mul b c) := by
  simp only [mul,Prod.mk.injEq]; constructor <;> grind

theorem emul_bar (a b : E) : mul (bar a) (mul a b) = smul (norm a) b := by
  simp only [mul,bar,smul,norm,Prod.mk.injEq]; constructor <;> grind

theorem bar_mul (a b : E) : bar (mul a b) = mul (bar a) (bar b) := by
  simp only [mul,bar,Prod.mk.injEq]; constructor <;> grind

theorem bar_bar (a : E) : bar (bar a) = a := by
  simp [bar]

theorem emul_cancel (ha : a ≠ (0,0)) (h : mul a b = mul a c) : b = c := by
  have hn := norm_pos ha
  have e := congrArg (mul (bar a)) h
  rw [emul_bar,emul_bar] at e
  exact Prod.ext (Int.eq_of_mul_eq_mul_left (by omega : norm a ≠ 0) (congrArg Prod.fst e))
    (Int.eq_of_mul_eq_mul_left (by omega : norm a ≠ 0) (congrArg Prod.snd e))

theorem nearest (x : Int) {n : Int} (hn : 0 < n) :
    ∃ k : Int, -n ≤ 2*(x-n*k) ∧ 2*(x-n*k) ≤ n := by
  have h := Int.emod_add_mul_ediv x n
  have := Int.emod_nonneg x (by omega : n ≠ 0)
  have := Int.emod_lt x (by omega : n ≠ 0)
  by_cases le : 2*(x%n) ≤ n
  · exact ⟨x/n,by omega⟩
  · refine ⟨x/n+1,?_⟩
    rw [Int.mul_add,Int.mul_one]
    omega

private theorem remainder_small {n i j : Int} (hn : 0 < n)
    (hi : -n ≤ 2*i ∧ 2*i ≤ n) (hj : -n ≤ 2*j ∧ 2*j ≤ n) :
    norm (i,j) < n^2 := by
  have a := Int.mul_nonneg (by omega : 0 ≤ n+2*i) (by omega : 0 ≤ n-2*i)
  have b := Int.mul_nonneg (by omega : 0 ≤ n+2*j) (by omega : 0 ≤ n-2*j)
  have c := Int.sq_nonneg (i+j)
  have d := Int.mul_pos hn hn
  simp only [norm]
  grind

/-- Rounding in the integral basis, with no division by a nonunit in O. -/
theorem euclidean (a : E) (hb : b ≠ (0,0)) :
    ∃ q r : E, a = add (mul b q) r ∧ norm r < norm b := by
  have pos := norm_pos hb
  obtain ⟨s,hs⟩ := nearest (mul (bar b) a).1 pos
  obtain ⟨t,ht⟩ := nearest (mul (bar b) a).2 pos
  let r := add a (smul (-1) (mul b (s,t)))
  refine ⟨(s,t),r,?_,?_⟩
  · apply Prod.ext <;> simp only [r,smul,add] <;> grind
  have e : mul (bar b) r =
      ((mul (bar b) a).1-norm b*s,(mul (bar b) a).2-norm b*t) := by
    simp only [r,add,smul,mul,bar,norm,Prod.mk.injEq]; constructor <;> grind
  have h : norm (mul (bar b) r) < norm b ^2 := e ▸ remainder_small pos hs ht
  rw [norm_mul,norm_bar,show norm b^2 = norm b*norm b by grind] at h
  exact Int.lt_of_mul_lt_mul_left h (by omega)

def Bez (a b : E) := ∃ i j : E, add (mul a i) (mul b j) = (1,0)

/-- Extended Euclid in quotient form. -/
theorem split_gcd (a b : E) : ∃ d u v : E, a = mul d u ∧ b = mul d v ∧ Bez u v := by
  by_cases h : b = (0,0)
  · subst b
    exact ⟨a,(1,0),(0,0),by simp [mul],by simp [mul],(1,0),(0,0),by decide⟩
  obtain ⟨q,r,ha,hr⟩ := euclidean a h
  obtain ⟨d,u,v,hb,hv,i,j,hij⟩ := split_gcd b r
  refine ⟨d,add (mul u q) v,u,?_,hb,j,add i (smul (-1) (mul q j)),?_⟩
  · rw [ha,hb,hv]
    simp only [add,mul,Prod.mk.injEq]; constructor <;> grind
  · simp only [add,mul,smul,Prod.mk.injEq] at hij ⊢
    constructor <;> grind
termination_by (norm b).natAbs
decreasing_by have := norm_nn r; omega

theorem Bez.right (h : Bez (mul c a) b) : Bez a b := by
  obtain ⟨s,t,e⟩ := h
  rw [emul_comm c,emul_assoc] at e
  exact ⟨_,_,e⟩

theorem Bez.left (h : Bez a (mul c b)) : Bez a b := by
  obtain ⟨s,t,e⟩ := h
  rw [emul_comm c,emul_assoc] at e
  exact ⟨_,_,e⟩

theorem Bez.prod (h : Bez a b) (k : Bez a c) : Bez a (mul b c) := by
  obtain ⟨s,t,e⟩ := h
  obtain ⟨i,j,f⟩ := k
  refine ⟨add s (mul i (mul b t)), mul t j,?_⟩
  have g : add (mul a (add s (mul i (mul b t)))) (mul (mul b c) (mul t j)) =
      add (mul a s) (mul (add (mul a i) (mul c j)) (mul b t)) := by
    simp only [mul,add,Prod.mk.injEq]; constructor <;> grind
  rw [g,f]
  simpa [mul] using e

private theorem cop_norms (h : Bez a b) (k : Bez a (bar b)) :
    (norm a).natAbs.Coprime (norm b).natAbs := by
  obtain ⟨s,t,e⟩ := h.prod k
  rw [show mul b (bar b) = (norm b,0) by
    simp only [mul,bar,norm,Prod.mk.injEq]; constructor <;> grind] at e
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd he
  obtain ⟨f,hf⟩ := Int.ofNat_dvd_left.mpr hd
  obtain ⟨g,hg⟩ := Int.ofNat_dvd_left.mpr he
  have hn := norm_mul a s
  rw [hf] at hn
  rw [hg] at e
  generalize mul a s = z at e hn
  simp only [add,mul,Prod.mk.injEq] at e
  have e1 : z.1 = 1-d*g*t.1 := by grind
  have e2 : z.2 = -((d:Int)*g*t.2) := by grind
  have h1 : (d:Int) ∣ 1 := by
    refine ⟨f*norm s+g*(2*t.1-t.2)-d*g^2*norm t,?_⟩
    rw [show norm z = 1-d*g*(2*t.1-t.2)+d^2*g^2*norm t by
      unfold norm; rw [e1,e2]; grind] at hn
    grind
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp h1)

private theorem norm_ratio (cp : p.Coprime q) (ca : (norm a).natAbs.Coprime (norm b).natAbs)
    (na : a ≠ (0,0)) (e : (q:Int)*norm a = p*norm b) (_hp : 0 < p) :
    norm a = p ∧ norm b = q := by
  have en := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at en
  have d : p ∣ (norm a).natAbs := cp.dvd_of_dvd_mul_left ⟨_,en⟩
  have f : (norm a).natAbs ∣ p := ca.dvd_of_dvd_mul_right
    (by rw [← en]; exact Nat.dvd_mul_left _ _)
  have g := Nat.dvd_antisymm d f
  have ha := norm_pos na
  have h : norm a = p := by omega
  rw [h,Int.mul_comm] at e
  exact ⟨h,(Int.eq_of_mul_eq_mul_left (by omega : (p:Int) ≠ 0) e).symm⟩

/-- A common factor and a conjugate pair account for the entire extra norm.
The factors can be found by two Euclidean algorithms, even at 2 and 3. -/
theorem split_pair (cp : p.Coprime q) (hp : 0 < p) (ha : a ≠ (0,0))
    (e : (q:Int)*norm a = p*norm b) :
    ∃ A B L M : E, norm A = p ∧ norm B = q ∧
      a = mul (mul (bar A) L) M ∧ b = mul (mul B L) (bar M) := by
  obtain ⟨L,u,v,hu,hv,h⟩ := split_gcd a b
  obtain ⟨M,w,z,hw,hz,k⟩ := split_gcd u (bar v)
  have hz' : v = mul (bar M) (bar z) := by rw [← bar_mul,← hz,bar_bar]
  rw [hw,hz'] at h
  have hc := cop_norms h.right.left (b := bar z) (by rw [bar_bar]; exact k)
  rw [hw] at hu
  rw [hz'] at hv
  have n := norm_pos ha
  rw [hu,norm_mul,norm_mul] at n
  have nl : L ≠ (0,0) := by intro hl; rw [hl] at n; simp [norm] at n
  have nm : M ≠ (0,0) := by intro hm; rw [hm] at n; simp [norm] at n
  have nw : w ≠ (0,0) := by intro h0; rw [h0] at n; simp [norm] at n
  have er : (q:Int)*norm w = p*norm (bar z) := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (norm_pos nl))
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (norm_pos nm))
    rw [hu,hv,norm_mul,norm_mul,norm_mul,norm_mul,norm_bar M] at e
    grind
  obtain ⟨h1,h2⟩ := norm_ratio cp hc nw er hp
  refine ⟨bar w,bar z,L,M,by rwa [norm_bar],h2,?_,?_⟩
  · rw [hu,bar_bar,emul_assoc,emul_comm w,emul_assoc]
  · rw [hv,emul_assoc,emul_comm (bar z),emul_assoc]

def content (u : E) := Nat.gcd u.1.natAbs u.2.natAbs

theorem content_dvd (u : E) : Div (content u) u :=
  ⟨Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _),
   Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)⟩

theorem dvd_content (h : Div m u) : m ∣ content u :=
  Nat.dvd_gcd (Int.ofNat_dvd_left.mp h.1) (Int.ofNat_dvd_left.mp h.2)

theorem content_bez (u : E) : ∃ i j : Int, u.1*i+u.2*j = content u := by
  obtain ⟨s,t,e⟩ := Labels.bezout u.1.natAbs u.2.natAbs
  unfold content
  rcases Int.natAbs_eq u.1 with h|h <;> rcases Int.natAbs_eq u.2 with k|k
  · exact ⟨s,t,by grind⟩
  · exact ⟨s,-t,by grind⟩
  · exact ⟨-s,t,by grind⟩
  · exact ⟨-s,-t,by grind⟩

theorem content_one (h : ∀ d, Div d u → d = 1) : content u = 1 :=
  h _ (content_dvd _)

/-- An integral vector parallel to a primitive vector is an integer multiple. -/
theorem parallel (hu : content u = 1) (hd : det u v = 0) :
    ∃ k : Int, v = smul k u := by
  obtain ⟨s,t,e⟩ := content_bez u
  rw [hu] at e
  unfold det at hd
  refine ⟨v.1*s+v.2*t,?_⟩
  apply Prod.ext <;> simp only [smul] <;> grind

/-- Bézout on the first column and m gives a triangular basis directly.
No pivot or nonvanishing hypothesis is needed. -/
theorem kernel_columns (hm : 0 < m) (hd : (m:Int) ∣ det u v) :
    ∃ x y : E, Div m (lin u v x) ∧ Div m (lin u v y) ∧ det x y = m := by
  let g := Nat.gcd (content u) m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  obtain ⟨k,hk⟩ : g ∣ m := Nat.gcd_dvd_right _ _
  have dg : Div g u := by
    have d : g ∣ content u := Nat.gcd_dvd_left _ _
    exact ⟨Int.ofNat_dvd_left.mpr (Nat.dvd_trans d (Nat.gcd_dvd_left _ _)),
           Int.ofNat_dvd_left.mpr (Nat.dvd_trans d (Nat.gcd_dvd_right _ _))⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := dg
  obtain ⟨i,j,e⟩ := content_bez u
  obtain ⟨s,t,f⟩ := Labels.bezout (content u) m
  change s*↑(content u)+t*↑m = (g:Int) at f
  obtain ⟨r,hr⟩ := hd
  unfold det at hr
  have eq : (m:Int) = g*k := by exact_mod_cast hk
  let z := -s*(i*v.1+j*v.2)
  refine ⟨(k,0),(z,g),⟨⟨a,?_⟩,⟨b,?_⟩⟩,⟨⟨t*v.1-s*j*r,?_⟩,⟨t*v.2+s*i*r,?_⟩⟩,?_⟩
  · simp only [lin,add,smul,ha,eq]; grind
  · simp only [lin,add,smul,hb,eq]; grind
  · simp only [lin,add,smul,z]
    rw [← f,← e]
    grind
  · simp only [lin,add,smul,z]
    rw [← f,← e]
    grind
  · simp only [det]; grind

theorem kernel_span (hp : ∀ d, Div d u → Div d v → d = 1)
    (hm : 0 < m) (hx : Div m (lin u v x)) (hy : Div m (lin u v y)) (e : det x y = m) :
    ∀ z, Div m (lin u v z) ↔ ∃ w, z = lin x y w := by
  intro z
  refine ⟨fun hz => ?_,?_⟩
  · obtain ⟨s,hs⟩ := kernel_det hp hz hy
    obtain ⟨t,ht⟩ := kernel_det hp hx hz
    refine ⟨(s,t),?_⟩
    unfold det at hs ht e
    apply Prod.ext <;> apply Int.eq_of_mul_eq_mul_left (by omega : (m:Int) ≠ 0) <;>
      simp only [lin,add,smul] <;> grind
  · rintro ⟨w,rfl⟩
    rw [show lin u v (lin x y w) = lin (lin u v x) (lin u v y) w by
      simp only [lin,smul,add,Prod.mk.injEq]; constructor <;> grind]
    exact ⟨Int.dvd_add (Int.dvd_mul_of_dvd_right hx.1) (Int.dvd_mul_of_dvd_right hy.1),
      Int.dvd_add (Int.dvd_mul_of_dvd_right hx.2) (Int.dvd_mul_of_dvd_right hy.2)⟩

/-- Full basis statement. Determinant divisibility gives both coefficients. -/
theorem kernel_basis (hp : ∀ d, Div d u → Div d v → d = 1)
    (hm : 0 < m) (hd : (m:Int) ∣ det u v) :
    ∃ x y : E, det x y = m ∧ ∀ z, Div m (lin u v z) ↔ ∃ w, z = lin x y w := by
  obtain ⟨x,y,hx,hy,e⟩ := kernel_columns hm hd
  exact ⟨x,y,e,kernel_span hp hm hx hy e⟩

theorem lattice_basis (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q)
    (hm : 0 < m) (hd : (m:Int) ∣ (p:Int)^3-(q:Int)^3) :
    ∃ x y : E, det x y = m ∧ ∀ z, Div m (T p q a b z) ↔ ∃ w, z = lin x y w := by
  apply kernel_basis (fun _ => primitive ha hb cop) hm
  rw [determinant ha hb]
  exact Int.dvd_neg.mp (by rw [Int.neg_sub]; exact hd)

end Erdos1206.Eisenstein
