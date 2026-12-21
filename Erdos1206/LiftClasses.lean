import Erdos1206.Modulus

/-!
The fibre over a signed primitive point of the conic. At a fixed modulus
two factorizations differ by units only. Moving the ramified factor changes
the modulus by exactly three and gives the only other possible class.
-/
namespace Erdos1206.Eisenstein

variable {a b L M H J u v g z a' b' L' M' : E} {p q m n : Nat}

private theorem sc_mul (s : Int) (a b : E) :
    mul a (smul s b) = smul s (mul a b) := by
  simp only [mul,smul,Prod.mk.injEq]; constructor <;> grind

private theorem scale_dvd (k : Nat) (a : E) : Div k (smul k a) :=
  ⟨⟨a.1,rfl⟩,⟨a.2,rfl⟩⟩

/-- If u,v are coprime of equal norm then uv is a multiple of that
integer norm. Hence any common multiple is also divisible by it. -/
private theorem common_norm (nz : g ≠ (0,0)) (bez : Bez u v) (eq : norm u = norm v)
    (hu : ∃ r, z = mul (mul g u) r) (hv : ∃ s, z = mul (mul g v) s) :
    Div (norm u).natAbs z := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hv
  rw [emul_assoc] at hr hs
  have he := emul_cancel nz (hr.symm.trans hs)
  obtain ⟨i,j,e⟩ := bez
  have de : mul u r = mul (mul u v) (add (mul i s) (mul j r)) := by
    have d : mul u r = mul (add (mul u i) (mul v j)) (mul u r) := by rw [e]; simp [mul]
    have w : mul (add (mul u i) (mul v j)) (mul u r) =
        add (mul (mul u i) (mul u r)) (mul (mul v j) (mul u r)) := by
      simp only [mul,add,Prod.mk.injEq]; constructor <;> grind
    rw [d,w]
    conv => lhs; arg 1; arg 2; rw [he]
    simp only [mul,add,Prod.mk.injEq]; constructor <;> grind
  have uv : mul u v = smul (norm u) (add (mul (bar i) v) (mul (bar j) u)) := by
    have f : mul u v = mul (bar (add (mul u i) (mul v j))) (mul u v) := by
      rw [e]; simp [bar,mul]
    rw [f]
    have w : mul (bar (add (mul u i) (mul v j))) (mul u v) =
        add (smul (norm u) (mul (bar i) v)) (smul (norm v) (mul (bar j) u)) := by
      simp only [mul,add,smul,norm,bar,Prod.mk.injEq]; constructor <;> grind
    rw [w,← eq]
    simp only [add,smul,Prod.mk.injEq]; constructor <;> grind
  rw [hr,de,uv,emul_comm (smul _ _),sc_mul,sc_mul]
  have := norm_nn u
  rw [show norm u = ((norm u).natAbs : Int) from by omega] -- normalize the scalar
  exact scale_dvd _ _

/-- Two common divisors of a jointly primitive pair of equal prescribed
norm differ by a unit. No prime factorization in O is needed. -/
theorem common_associate (hj : Joint H J) (nz : L ≠ (0,0)) (eq : norm L = norm L')
    (h : ∃ r, H = mul L r) (j : ∃ r, J = mul L r)
    (h' : ∃ r, H = mul L' r) (j' : ∃ r, J = mul L' r) :
    ∃ u, norm u = 1 ∧ L' = mul u L := by
  obtain ⟨g,u,v,hu,hv,bez⟩ := split_gcd L L'
  have ng : g ≠ (0,0) := by
    intro e; apply nz; rw [hu,e]; simp [mul]
  rw [hu,hv,norm_mul,norm_mul] at eq
  have ne := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (norm_pos ng)) eq
  rw [hu] at h j
  rw [hv] at h' j'
  have co := hj _ (common_norm ng bez ne h h') (common_norm ng bez ne j j')
  have := norm_nn u
  have nu : norm u = 1 := by omega
  refine ⟨mul v (bar u),by rw [norm_mul,norm_bar,← ne,nu]; decide,?_⟩
  rw [hv,hu,emul_comm g u,emul_assoc,emul_bar,nu,emul_comm g]
  simp [smul]

/-- A lift includes the given signed pair, so independent sign changes
on H and J are never identified here. -/
structure Lift (p q : Nat) (H J : E) (m : Nat) (a b L M : E) : Prop where
  na : norm a = p
  nb : norm b = q
  out : H = outer a L M
  inn : J = inner b L M
  pos : 0 < m
  lin : T p q a b L = smul m M

def Represents (p q : Nat) (H J : E) (m : Nat) : Prop :=
  ∃ a b L M, Lift p q H J m a b L M

theorem Lift.contents (f : Lift p q H J m a b L M) (hj : Joint H J) :
    content L = 1 ∧ content M = 1 := by
  rw [f.out,f.inn] at hj
  exact factors_primitive hj

theorem Lift.products (f : Lift p q H J m a b L M) :
    (m:Int)*plus p q H J = ((p:Int)^3-(q:Int)^3)*norm L ∧ minus p q H J = m*norm M := by
  rw [f.out,f.inn]
  exact signed_products f.na f.nb f.lin

/-- The two units act independently and preserve the signed lift. -/
theorem Lift.act (f : Lift p q H J m a b L M) (hu : norm u = 1) (hv : norm v = 1) :
    Lift p q H J m (mul (mul u v) a) (mul (mul (bar u) v) b) (mul u L) (mul v M) := by
  refine ⟨by rw [norm_mul,norm_mul,hu,hv,f.na]; simp,
    by rw [norm_mul,norm_mul,norm_bar,hu,hv,f.nb]; simp,?_,?_,f.pos,?_⟩
  · have e : outer (mul (mul u v) a) (mul u L) (mul v M) =
        smul (norm u * norm v) (outer a L M) := by
      simp only [outer,bar,mul,smul,norm,Prod.mk.injEq]; constructor <;> grind
    rw [e,hu,hv,f.out]; simp [smul]
  · have e : inner (mul (mul (bar u) v) b) (mul u L) (mul v M) =
        smul (norm u * norm v) (inner b L M) := by
      simp only [inner,bar,mul,smul,norm,Prod.mk.injEq]; constructor <;> grind
    rw [e,hu,hv,f.inn]; simp [smul]
  · have e : T p q (mul (mul u v) a) (mul (mul (bar u) v) b) (mul u L) =
        smul (norm u) (mul v (T p q a b L)) := by
      simp only [formula,add,mul,smul,norm,bar,Prod.mk.injEq]; constructor <;> grind
    rw [e,hu,f.lin,sc_mul]; simp [smul]

theorem Lift.free (f : Lift p q H J m a b L M) (hj : Joint H J)
    (hl : mul u L = L) (hm : mul v M = M) : u = (1,0) ∧ v = (1,0) := by
  have fix {x w : E} (h : content x = 1) (e : mul w x = x) : w = (1,0) := by
    have ne : x ≠ (0,0) := by intro z; rw [z] at h; contradiction
    apply emul_cancel ne
    rw [emul_comm x w,e]
    simp [mul]
  exact ⟨fix (f.contents hj).1 hl,fix (f.contents hj).2 hm⟩

private theorem orient (hu : norm u = 1) (hv : norm v = 1)
    (hl : L' = mul u L) (hm : M' = mul v M)
    (nl : L ≠ (0,0)) (nm : M ≠ (0,0))
    (h : outer a L M = outer a' L' M') (j : inner b L M = inner b' L' M') :
    a' = mul (mul u v) a ∧ b' = mul (mul (bar u) v) b := by
  subst L' M'
  have k (x y : E) (e : mul (mul x L) M = mul (mul y L) M) : x = y := by
    rw [emul_comm _ M,emul_comm (mul y L) M] at e
    have w := emul_cancel nm e
    rw [emul_comm x,emul_comm y] at w
    exact emul_cancel nl w
  have r : bar a = mul (mul u v) (bar a') := by
    apply k
    simp only [outer,mul,Prod.mk.injEq] at h ⊢
    constructor <;> grind
  have s : bar b = mul (mul (bar u) v) (bar b') := by
    have t := congrArg bar j
    have d : mul (mul (bar b) (bar L)) M =
        mul (mul (mul (mul (bar u) v) (bar b')) (bar L)) M := by
      simp only [inner,bar,mul,Prod.mk.injEq] at t ⊢
      constructor <;> grind
    rw [emul_comm _ M,emul_comm (mul _ (bar L)) M] at d
    have w := emul_cancel nm d
    rw [emul_comm (bar b),emul_comm _ (bar L)] at w
    exact emul_cancel (by intro e; apply nl; rw [← bar_bar L,e]; decide) w
  have aux {z x y : E} (hn : norm z = 1) (e : bar x = mul z (bar y)) :
      y = mul z x := by
    have w := congrArg bar e
    rw [bar_bar,bar_mul,bar_bar] at w
    rw [w,show mul z (mul (bar z) y) = smul (norm z) y by
      simpa only [bar_bar,norm_bar] using emul_bar (bar z) y,hn]
    simp [smul]
  exact ⟨aux (by rw [norm_mul,hu,hv]; decide) r,aux (by rw [norm_mul,norm_bar,hu,hv]; decide) s⟩

private theorem cpos (lt : q < p) : 0 < (p:Int)^3-(q:Int)^3 := by
  apply Int.sub_pos_of_lt
  exact_mod_cast Nat.pow_lt_pow_left (n := 3) lt (by decide)

theorem Lift.units (f : Lift p q H J m a b L M) (f' : Lift p q H J m a' b' L' M')
    (hj : Joint H J) (lt : q < p) :
    ∃ u v, norm u = 1 ∧ norm v = 1 ∧ L' = mul u L ∧ M' = mul v M ∧
      a' = mul (mul u v) a ∧ b' = mul (mul (bar u) v) b := by
  obtain ⟨cl,cm⟩ := f.contents hj
  have nl : L ≠ (0,0) := by intro e; rw [e] at cl; contradiction
  have nm : M ≠ (0,0) := by intro e; rw [e] at cm; contradiction
  have ml := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (cpos lt))
    (f.products.1.symm.trans f'.products.1)
  have mm := Int.eq_of_mul_eq_mul_left (by have := f.pos; omega : (m:Int) ≠ 0)
    (f.products.2.symm.trans f'.products.2)
  obtain ⟨u,nu,eu⟩ := common_associate hj nl ml
    ⟨_,by rw [f.out,outer,emul_comm _ L,emul_assoc]⟩
    ⟨_,by rw [f.inn,inner,emul_comm _ L,emul_assoc]⟩
    ⟨_,by rw [f'.out,outer,emul_comm _ L',emul_assoc]⟩
    ⟨_,by rw [f'.inn,inner,emul_comm _ L',emul_assoc]⟩
  have j : Joint H (bar J) := by
    intro d dh dj
    apply hj d dh
    obtain ⟨h1,h2⟩ := dj
    simp only [bar] at h1 h2
    exact ⟨by simpa using Int.dvd_sub h1 h2,Int.dvd_neg.mp h2⟩
  obtain ⟨v,nv,ev⟩ := common_associate j nm mm
    ⟨_,by rw [f.out,outer,emul_comm _ M]⟩
    ⟨_,by rw [f.inn,inner,bar_mul,bar_bar,emul_comm _ M]⟩
    ⟨_,by rw [f'.out,outer,emul_comm _ M']⟩
    ⟨_,by rw [f'.inn,inner,bar_mul,bar_bar,emul_comm _ M']⟩
  exact ⟨u,v,nu,nv,eu,ev,orient nu nv eu ev nl nm (f.out.symm.trans f'.out)
    (f.inn.symm.trans f'.inn)⟩

theorem ramified_trace (z : E) : (3:Int) ∣ real2 z ↔ ∃ w, z = mul tau w := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨(z.1-2*k,-k),?_⟩
    simp only [real2,mul,tau] at h ⊢
    apply Prod.ext <;> dsimp <;> omega
  · rintro ⟨w,rfl⟩
    exact ⟨-w.2,by simp only [real2,mul,tau]; omega⟩

private theorem three_prod {x y : Int} (h : 3 ∣ x*y) : 3 ∣ x ∨ 3 ∣ y := by
  have he := Int.mul_emod x y 3
  have hx : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  have hy : y%3 = 0 ∨ y%3 = 1 ∨ y%3 = 2 := by omega
  rcases hx with h1|h1|h1 <;> rcases hy with h2|h2|h2 <;> rw [h1,h2] at he <;> omega

theorem ramified_norm (z : E) : (3:Int) ∣ norm z ↔ 3 ∣ real2 z := by
  constructor
  · intro h
    have e : real2 z * real2 z = 4*norm z-3*z.2^2 := by
      simp only [real2,norm]; grind
    exact (three_prod (x := real2 z) (y := real2 z) (by rw [e]; omega)).elim id id
  · intro h
    obtain ⟨w,rfl⟩ := (ramified_trace z).mp h
    rw [norm_mul]
    exact ⟨_,rfl⟩

def Double (H J : E) : Prop := 3 ∣ real2 H ∧ 3 ∣ real2 J

theorem Lift.ramified (f : Lift p q H J m a b L M) (cop : p.Coprime q) :
    Double H J ↔ (3:Int) ∣ norm L ∨ (3:Int) ∣ norm M := by
  unfold Double
  rw [← ramified_norm,← ramified_norm,f.out,f.inn,outer,inner,
    norm_mul,norm_mul,norm_mul,norm_mul,norm_bar,norm_bar,f.na,f.nb]
  constructor
  · rintro ⟨h,k⟩
    by_cases dl : (3:Int) ∣ norm L
    · exact Or.inl dl
    by_cases dm : (3:Int) ∣ norm M
    · exact Or.inr dm
    have dp := (three_prod ((three_prod h).resolve_right dm)).resolve_right dl
    have dq := (three_prod ((three_prod k).resolve_right dm)).resolve_right dl
    have d := Nat.dvd_gcd (show 3 ∣ p from Int.natCast_dvd_natCast.mp dp)
      (show 3 ∣ q from Int.natCast_dvd_natCast.mp dq)
    rw [cop.gcd_eq_one] at d
    contradiction
  · rintro (d|d)
    · exact ⟨Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right d),
             Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right d)⟩
    · exact ⟨Int.dvd_mul_of_dvd_right d,Int.dvd_mul_of_dvd_right d⟩

private theorem move_tau (a b L M : E) :
    outer a (mul tau L) M = outer a L (mul tau M) ∧
    inner b (mul tau L) M = inner (smul (-1) b) L (mul tau M) := by
  simp only [outer,inner,mul,bar,smul,tau,Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> grind

private theorem neg_norm (b : E) : norm (smul (-1) b) = norm b := by
  rw [norm_scale]; grind

private theorem neg_neg (b : E) : smul (-1) (smul (-1) b) = b := by simp [smul]

private theorem ratio_three (f : Lift p q H J m a b (mul tau L) M)
    (k : Lift p q H J n a' b' L M') (lt : q < p) (hx : 0 < real2 H) :
    m = 3*n := by
  have h := f.products.1
  rw [norm_mul,show norm tau = 3 from rfl,Int.mul_left_comm,← k.products.1] at h
  have l : L ≠ (0,0) := by
    intro e; rw [k.out,e] at hx; simp [outer,mul,real2] at hx
  have np := Int.mul_pos (cpos lt) (norm_pos l)
  rw [← k.products.1] at np
  have pp := Int.pos_of_mul_pos_right np (by have := k.pos; omega)
  rw [← Int.mul_assoc] at h
  have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pp) h
  omega

theorem Lift.descend (f : Lift p q H J m a b (mul tau L) M)
    (lt : q < p) (hx : 0 < real2 H) (h : Balanced p q H J) (hj : Joint H J) :
    ∃ n, Lift p q H J n a (smul (-1) b) L (mul tau M) ∧ m = 3*n := by
  have hb := (neg_norm b).trans f.nb
  have x := f.out.trans (move_tau a b L M).1
  have y := f.inn.trans (move_tau a b L M).2
  obtain ⟨n,_,_,_,pn,_,e,_⟩ := factor_modulus lt hx h hj f.na hb x y
  have k : Lift p q H J n a (smul (-1) b) L (mul tau M) := ⟨f.na,hb,x,y,pn,e⟩
  exact ⟨n,k,ratio_three f k lt hx⟩

theorem Lift.ascend (f : Lift p q H J m a b L (mul tau M))
    (lt : q < p) (hx : 0 < real2 H) (h : Balanced p q H J) (hj : Joint H J) :
    Lift p q H J (3*m) a (smul (-1) b) (mul tau L) M := by
  have hb := (neg_norm b).trans f.nb
  have x := f.out.trans (move_tau a b L M).1.symm
  have w := (move_tau a (smul (-1) b) L M).2
  rw [neg_neg] at w
  have y := f.inn.trans w.symm
  obtain ⟨n,_,_,_,pn,_,e,_⟩ := factor_modulus lt hx h hj f.na hb x y
  have k : Lift p q H J n a (smul (-1) b) (mul tau L) M := ⟨f.na,hb,x,y,pn,e⟩
  rwa [← ratio_three k f lt hx]

private theorem tau_once (cl : content (mul tau L) = 1) : ¬ (3:Int) ∣ norm L := by
  intro d
  obtain ⟨w,rfl⟩ := (ramified_trace L).mp ((ramified_norm L).mp d)
  have e : mul tau (mul tau w) = smul 3 (smul (-1) w) := by
    simp only [mul,tau,smul,Prod.mk.injEq]; constructor <;> omega
  have hd : 3 ∣ content (mul tau (mul tau w)) := dvd_content (by rw [e]; exact scale_dvd 3 _)
  rw [cl] at hd
  contradiction

def baseMod (p q : Nat) (H J : E) : Nat :=
  let C := ((p:Int)^3-(q:Int)^3).natAbs
  C / Nat.gcd C (plus p q H J).natAbs

theorem Lift.base (f : Lift p q H J m a b L M) (cop : p.Coprime q)
    (lt : q < p) (hj : Joint H J) (d : ¬ (3:Int) ∣ norm L) :
    m = baseMod p q H J := by
  let C := ((p:Int)^3-(q:Int)^3).natAbs
  let D := (plus p q H J).natAbs
  have eq : m*D = C*(norm L).natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs f.products.1
  have g : Nat.gcd m (norm L).natAbs = 1 := by
    have w := norm_modulus f.na f.nb cop (f.contents hj).1 f.lin
      (Nat.gcd_dvd_left m (norm L).natAbs) (Nat.gcd_dvd_right _ _)
    have h := Nat.le_of_dvd (by decide : 0 < 3) w
    have i := Nat.pos_of_dvd_of_pos w (by decide)
    have k : Nat.gcd m (norm L).natAbs ≠ 2 := by intro e; rw [e] at w; contradiction
    have j : Nat.gcd m (norm L).natAbs ≠ 3 := by
      intro e
      have hh := Nat.gcd_dvd_right m (norm L).natAbs
      rw [e] at hh
      exact d (Int.ofNat_dvd_left.mpr hh)
    omega
  have e : m*Nat.gcd C D = C := by
    rw [← Nat.gcd_mul_left,eq,Nat.mul_comm m,Nat.gcd_mul_left,g,Nat.mul_one]
  have pc : 0 < C := by unfold C; have := cpos lt; omega
  unfold baseMod
  exact (Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_left D pc) e.symm).symm

theorem canonical_lift (cop : p.Coprime q) (lt : q < p) (hx : 0 < real2 H)
    (h : Balanced p q H J) (hj : Joint H J) :
    ∃ a b L M, Lift p q H J (baseMod p q H J) a b L M ∧ ¬ (3:Int) ∣ norm L := by
  obtain ⟨a,b,L,M,m,na,nb,_,cl,_,ho,hi,pm,_,e,_⟩ := primitive_lift cop lt hx h hj
  have f : Lift p q H J m a b L M := ⟨na,nb,ho,hi,pm,e⟩
  by_cases d : (3:Int) ∣ norm L
  · obtain ⟨w,rfl⟩ := (ramified_trace L).mp ((ramified_norm L).mp d)
    obtain ⟨n,k,_⟩ := f.descend lt hx h hj
    rw [k.base cop lt hj (tau_once cl)] at k
    exact ⟨_,_,_,_,k,tau_once cl⟩
  rw [f.base cop lt hj d] at f
  exact ⟨_,_,_,_,f,d⟩

/-- Together with Lift.units this counts exactly one or two orbits
under multiplication by units. The modulus of the first orbit is positive. -/
theorem lift_classes (cop : p.Coprime q) (lt : q < p) (hx : 0 < real2 H)
    (h : Balanced p q H J) (hj : Joint H J) :
    0 < baseMod p q H J ∧ ∀ m, Represents p q H J m ↔
      m = baseMod p q H J ∨ (Double H J ∧ m = 3 * baseMod p q H J) := by
  obtain ⟨a,b,L,M,f,d⟩ := canonical_lift cop lt hx h hj
  refine ⟨f.pos,fun m => ⟨?_,?_⟩⟩
  · rintro ⟨x,y,U,V,k⟩
    by_cases du : (3:Int) ∣ norm U
    · have dd := (k.ramified cop).mpr (Or.inl du)
      obtain ⟨w,rfl⟩ := (ramified_trace U).mp ((ramified_norm U).mp du)
      obtain ⟨n,r,e⟩ := k.descend lt hx h hj
      exact Or.inr ⟨dd,by rw [e,r.base cop lt hj (tau_once (k.contents hj).1)]⟩
    exact Or.inl (k.base cop lt hj du)
  · rintro (rfl|⟨dd,rfl⟩)
    · exact ⟨_,_,_,_,f⟩
    have dm := ((f.ramified cop).mp dd).resolve_left d
    obtain ⟨w,rfl⟩ := (ramified_trace M).mp ((ramified_norm M).mp dm)
    exact ⟨_,_,_,_,f.ascend lt hx h hj⟩

end Erdos1206.Eisenstein
