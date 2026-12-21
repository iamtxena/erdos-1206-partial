import Erdos1206.Gauss

/-!
For coprime p > q > 0, the minimum of the integral lattice heights
is exactly the least positive x on q x² = p y² + 3 (p³-q³) t²
with x ≡ q t and y ≡ p t modulo 2. The proof uses an auxiliary pair
H = (x - τ q t)/2, J = (-y - τ p t)/2 and two Eisenstein gcds.
All statements about minima use existence below an arbitrary bound.
-/
namespace Erdos1206.Eisenstein

variable {p q m : Nat} {a b L M H J : E} {X x y t : Int}

def Balanced (p q : Nat) (H J : E) : Prop :=
  (q:Int)*norm H = p*norm J ∧ (p:Int)*H.2 = q*J.2

def Joint (H J : E) : Prop := ∀ d, Div d H → Div d J → d = 1

def Below (p q : Nat) (X : Int) : Prop :=
  ∃ (a b L : E) (m : Nat), norm a = p ∧ norm b = q ∧ L ≠ (0,0) ∧
    0 < m ∧ (m:Int) ∣ (p:Int)^3-(q:Int)^3 ∧ Div m (T p q a b L) ∧
    height p q a b L ≤ m*X

def Admissible (p q : Nat) (x y t : Int) : Prop :=
  (q:Int)*x^2 = p*y^2+3*((p:Int)^3-(q:Int)^3)*t^2 ∧
  2 ∣ x-q*t ∧ 2 ∣ y-p*t

private theorem scale_mul (k : Int) (a b : E) : mul a (smul k b) = smul k (mul a b) := by
  simp only [mul,smul,Prod.mk.injEq]; constructor <;> grind

private theorem scale_bar (k : Int) (a : E) : bar (smul k a) = smul k (bar a) := by
  simp only [smul,bar,Prod.mk.injEq]; constructor <;> grind

private theorem Div.scale (h : Div m a) : ∃ w, a = smul m w := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  exact ⟨(i,j),Prod.ext hi hj⟩

private theorem scale_dvd (k : Nat) (a : E) : Div k (smul k a) :=
  ⟨⟨a.1,rfl⟩,⟨a.2,rfl⟩⟩

private theorem scale_content (k : Nat) (a : E) :
    content (smul k a) = k*content a := by
  simp only [content,smul,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]

theorem reduce_pair (hx : 0 < real2 H) (h : Balanced p q H J) :
    ∃ (U V : E) (k : Nat), 0 < k ∧ H = smul k U ∧ J = smul k V ∧
      Joint U V ∧ Balanced p q U V := by
  let k := Nat.gcd (content H) (content J)
  have reduce (u : E) (d : k ∣ content u) : ∃ w, u = smul k w := by
    apply Div.scale
    exact ⟨Int.ofNat_dvd_left.mpr (Nat.dvd_trans d (Nat.gcd_dvd_left _ _)),
           Int.ofNat_dvd_left.mpr (Nat.dvd_trans d (Nat.gcd_dvd_right _ _))⟩
  obtain ⟨U,hu⟩ := reduce H (Nat.gcd_dvd_left _ _)
  obtain ⟨V,hv⟩ := reduce J (Nat.gcd_dvd_right _ _)
  have pos : 0 < k := by
    by_cases hz : k = 0
    · rw [hu,hz] at hx
      simp [real2,smul] at hx
    · omega
  have he : Nat.gcd (content H) (content J) = k := rfl
  rw [hu,hv,scale_content,scale_content,Nat.gcd_mul_left] at he
  have co : Nat.gcd (content U) (content V) = 1 :=
    Nat.eq_of_mul_eq_mul_left pos (by omega)
  refine ⟨U,V,k,pos,hu,hv,fun d hd he =>
    Nat.eq_one_of_dvd_one (co ▸ Nat.dvd_gcd (dvd_content hd) (dvd_content he)),?_⟩
  rw [hu,hv] at h
  obtain ⟨hn,hs⟩ := h
  rw [norm_scale,norm_scale] at hn
  simp only [smul] at hs
  have k0 : (k:Int) ≠ 0 := by omega
  constructor
  · apply Int.eq_of_mul_eq_mul_left (show (k:Int)^2 ≠ 0 by
      rw [show (k:Int)^2 = k*k by grind, Ne, Int.mul_eq_zero]; omega)
    grind
  · apply Int.eq_of_mul_eq_mul_left k0
    grind

theorem height_positive (ha : norm a = p) (hb : norm b = q) (lt : q < p)
    (hl : L ≠ (0,0)) : 0 < height p q a b L := by
  have hc : (q:Int)^3 < (p:Int)^3 := by
    exact_mod_cast Nat.pow_lt_pow_left (n := 3) lt (by decide)
  have h := Int.add_pos_of_pos_of_nonneg
    (Int.mul_pos (Int.sub_pos_of_lt hc) (norm_pos hl)) (norm_nn (T p q a b L))
  rw [← height_norm ha hb] at h
  exact Int.pos_of_mul_pos_right h (by omega)

/-- On a primitive input the entire matrix content of the image divides C. -/
theorem modulus_of_primitive (ha : norm a = p) (hb : norm b = q)
    (hl : content L = 1) (h : Div m (T p q a b L)) :
    (m:Int) ∣ (p:Int)^3-(q:Int)^3 := by
  obtain ⟨w,hw⟩ := h.scale
  have e := compose ha hb L
  rw [hw] at e
  have hs (c : E) : T p q a c (smul m w) = smul m (T p q a c w) := by
    simp only [T,lin,smul,add,Prod.mk.injEq]; constructor <;> grind
  rw [hs] at e
  obtain ⟨i,j,hij⟩ := content_bez L
  rw [hl] at hij
  generalize T p q a (smul (-1) (bar b)) w = z at e
  simp only [smul,Prod.mk.injEq] at e
  refine ⟨z.1*i+z.2*j,?_⟩
  have := congrArg (((p:Int)^3-(q:Int)^3) * ·) hij
  grind

/-- The two columns of the pair used for the inverse map. -/
def outer (a L M : E) := mul (mul (bar a) L) M
def inner (b L M : E) := mul (mul b L) (bar M)

theorem direction_id (p q : Nat) (a b L M : E) :
    det M (T p q a b L) = q*(inner b L M).2-p*(outer a L M).2 := by
  simp only [formula,outer,inner,det,mul,bar,add,smul]
  grind

theorem height_id (ha : norm a = p) (hb : norm b = q) {k : Int}
    (e : T p q a b L = smul k M) :
    height p q a b L = k * real2 (outer a L M) := by
  have h := congrArg real2 (raw_id ha hb L).1
  rw [e,scale_mul] at h
  simp only [real2,smul,add] at h
  simp only [height,outer,real2]
  grind

theorem factors_primitive (hj : Joint (outer a L M) (inner b L M)) :
    content L = 1 ∧ content M = 1 := by
  constructor
  · apply content_one
    intro d hd
    obtain ⟨u,eu⟩ := hd.scale
    rw [eu] at hj
    unfold outer inner at hj
    rw [scale_mul,scale_mul,emul_comm (smul _ _),scale_mul,
      emul_comm (smul _ _),scale_mul] at hj
    exact hj d (scale_dvd _ _) (scale_dvd _ _)
  · apply content_one
    intro d hd
    obtain ⟨u,eu⟩ := hd.scale
    rw [eu] at hj
    unfold outer inner at hj
    rw [scale_mul,scale_bar,scale_mul] at hj
    exact hj d (scale_dvd _ _) (scale_dvd _ _)

/-- A fixed integral factorization of a joint primitive balanced pair
already determines a positive modulus. This also applies after moving τ. -/
theorem factor_modulus (lt : q < p)
    (hx : 0 < real2 H) (h : Balanced p q H J) (hj : Joint H J)
    (ha : norm a = p) (hb : norm b = q) (h1 : H = outer a L M) (h2 : J = inner b L M) :
    ∃ m : Nat, L ≠ (0,0) ∧ content L = 1 ∧ content M = 1 ∧
      0 < m ∧ (m:Int) ∣ (p:Int)^3-(q:Int)^3 ∧ T p q a b L = smul m M ∧
      height p q a b L = m * real2 H := by
  rw [h1,h2] at hj
  obtain ⟨hl,hm⟩ := factors_primitive hj
  have nl : L ≠ (0,0) := by intro e; rw [e] at hl; contradiction
  have dir : det M (T p q a b L) = 0 := by
    rw [direction_id,← h1,← h2,h.2,Int.sub_self]
  obtain ⟨k,hk⟩ := parallel hm dir
  have e := height_id ha hb hk
  rw [← h1] at e
  have pos := height_positive ha hb lt nl
  rw [e] at pos
  have kp := Int.pos_of_mul_pos_left pos (by omega)
  generalize em : k.natAbs = m
  have ek : (m:Int) = k := by omega
  rw [← ek] at hk e
  refine ⟨m,nl,hl,hm,by omega,?_,hk,e⟩
  apply modulus_of_primitive ha hb hl
  rw [hk]
  exact scale_dvd _ _

/-- Reverse rotation on a pair with no common integer content. The
congruence, its exact modulus and the height all follow from the pair. -/
theorem primitive_lift (cop : p.Coprime q) (lt : q < p)
    (hx : 0 < real2 H) (h : Balanced p q H J) (hj : Joint H J) :
    ∃ (a b L M : E) (m : Nat), norm a = p ∧ norm b = q ∧ L ≠ (0,0) ∧
      content L = 1 ∧ content M = 1 ∧ H = outer a L M ∧ J = inner b L M ∧
      0 < m ∧ (m:Int) ∣ (p:Int)^3-(q:Int)^3 ∧ T p q a b L = smul m M ∧
      height p q a b L = m * real2 H := by
  have hn : H ≠ (0,0) := by intro e; rw [e] at hx; contradiction
  obtain ⟨a,b,L,M,ha,hb,h1,h2⟩ := split_pair cop (by omega) hn h.1
  change H = outer a L M at h1
  change J = inner b L M at h2
  obtain ⟨m,nl,hl,hm,pm,dm,e,r⟩ := factor_modulus lt hx h hj ha hb h1 h2
  exact ⟨a,b,L,M,m,ha,hb,nl,hl,hm,h1,h2,pm,dm,e,r⟩

theorem balanced_below (cop : p.Coprime q) (lt : q < p)
    (hx : 0 < real2 H) (h : Balanced p q H J) : Below p q (real2 H) := by
  obtain ⟨U,V,k,hk,hu,_,hj,hb⟩ := reduce_pair hx h
  have he : real2 H = k*real2 U := by simp only [hu,real2,smul]; grind
  rw [he] at hx
  have hp := Int.pos_of_mul_pos_right hx (by omega)
  obtain ⟨a,b,L,M,m,na,nb,nl,_,_,_,_,pm,d,e,r⟩ := primitive_lift cop lt hp hb hj
  refine ⟨a,b,L,m,na,nb,nl,pm,d,by rw [e]; exact scale_dvd _ _,?_⟩
  rw [r,he]
  apply Int.mul_le_mul_of_nonneg_left _ (by omega)
  have := Int.mul_nonneg (by omega : 0 ≤ (k:Int)-1) (Int.le_of_lt hp)
  grind

/-- An admissible conic point has a pair of integral halves. -/
theorem admissible_pair (h : Admissible p q x y t) :
    ∃ H J : E, real2 H = x ∧ real2 J = -y ∧ H.2 = -((q:Int)*t) ∧
      J.2 = -((p:Int)*t) ∧ Balanced p q H J := by
  obtain ⟨e,⟨a,ha⟩,⟨b,hb⟩⟩ := h
  have ex : x = 2*a+q*t := by omega
  have ey : y = 2*b+p*t := by omega
  rw [ex,ey] at e
  refine ⟨(a,-((q:Int)*t)),(-b-p*t,-((p:Int)*t)),?_,?_,rfl,rfl,?_,?_⟩ <;>
    simp only [norm,real2] <;> grind

/-- The factor 3 and both parity restrictions are forced. -/
theorem pair_admissible (cop : p.Coprime q) (lt : q < p) (h : Balanced p q H J) :
    ∃ t, Admissible p q (real2 H) (-real2 J) t := by
  obtain ⟨hn,e⟩ := h
  have d : (p:Int) ∣ J.2 := by
    have d : (p:Int) ∣ q*J.2 := ⟨_,e.symm⟩
    rw [Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_natCast] at d
    exact Int.ofNat_dvd_left.mpr (cop.dvd_of_dvd_mul_left d)
  obtain ⟨k,hk⟩ := d
  have hh : H.2 = q*k := by
    apply Int.eq_of_mul_eq_mul_left (by omega : (p:Int) ≠ 0)
    rw [e,hk]; grind
  unfold norm at hn
  rw [hh,hk] at hn
  refine ⟨-k,?_,⟨H.1,?_⟩,⟨-J.1+p*k,?_⟩⟩ <;>
    simp only [real2,hh,hk] <;> grind

theorem admissible_below (cop : p.Coprime q) (lt : q < p)
    (hx : 0 < x) (h : Admissible p q x y t) : Below p q x := by
  obtain ⟨H,J,rfl,_,_,_,e⟩ := admissible_pair h
  exact balanced_below cop lt hx e

/-- Exact cutoff criterion for the first coefficient across all lifts. -/
theorem below_iff (cop : p.Coprime q) (lt : q < p) :
    Below p q X ↔ ∃ x y t, 0 < x ∧ x ≤ X ∧ Admissible p q x y t := by
  constructor
  · rintro ⟨a,b,L,m,ha,hb,nl,pm,_,hd,le⟩
    obtain ⟨M,e⟩ := hd.scale
    have hb' : Balanced p q (outer a L M) (inner b L M) := by
      constructor
      · simp only [inner,outer,norm_mul,norm_bar,ha,hb]; grind
      · have d := direction_id p q a b L M
        rw [e,show det M (smul m M) = 0 by simp only [det,smul]; grind] at d
        omega
    obtain ⟨t,ht⟩ := pair_admissible cop lt hb'
    have hpos := height_positive ha hb lt nl
    rw [height_id ha hb e] at hpos le
    exact ⟨_,_,t,Int.pos_of_mul_pos_right hpos (by omega),
      Int.le_of_mul_le_mul_left le (by omega),ht⟩
  · rintro ⟨x,y,t,hx,he,h⟩
    obtain ⟨a,b,L,m,ha,hb,nl,pm,d,hd,le⟩ := admissible_below cop lt hx h
    exact ⟨a,b,L,m,ha,hb,nl,pm,d,hd,
      Int.le_trans le (Int.mul_le_mul_of_nonneg_left he (by omega))⟩

/-- Converse to conic_point with factor six, allowing all signs and zeros
of the other two coordinates. No prior assumption that p,q are norms. -/
theorem conic_lift (cop : p.Coprime q) (lt : q < p) (hx : 0 < x)
    (h : 3*q*x^2 = 3*p*y^2+((p:Int)^3-(q:Int)^3)*t^2) : Below p q (6*x) := by
  apply admissible_below (y := 6*y) (t := 2*t) cop lt (by omega)
  exact ⟨by grind,⟨3*x-q*t,by grind⟩,⟨3*y-p*t,by grind⟩⟩

theorem chart_lift (cop : p.Coprime q) (lt : q < p) (hx : 0 < x)
    (h : 3*q*x^2 = 3*p*y^2+((p:Int)^3-(q:Int)^3)*t^2)
    (h1 : 2 ∣ x-q*t) (h2 : 2 ∣ y-p*t) : Below p q (3*x) := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  apply admissible_below (y := 3*y) (t := t) cop lt (by omega)
  exact ⟨by grind,⟨x+a,by omega⟩,⟨y+b,by omega⟩⟩

open SlopeProduct Collisions

theorem Below.mono (h : Below p q x) (le : x ≤ y) : Below p q y := by
  obtain ⟨a,b,L,m,ha,hb,nl,pm,d,hd,le'⟩ := h
  exact ⟨a,b,L,m,ha,hb,nl,pm,d,hd,
    Int.le_trans le' (Int.mul_le_mul_of_nonneg_left le (by omega))⟩

private theorem from_chart {s t x y : Nat} (hs : t < s) (hx : 0 < x)
    (h1 : x%2 = t%2) (h2 : y%2 = s%2)
    (he : t*(3*x^2+t^2) = s*(3*y^2+s^2)) :
    Below (num s t) (num t s) (3*x) := by
  let p := num s t
  let q := num t s
  let z := Nat.gcd s t
  have hz : 0 < z := Nat.gcd_pos_of_pos_left _ (by omega)
  have ep : p*z = s := by unfold p z; rw [Nat.mul_comm,restore_num]
  have eq : q*z = t := by unfold q z; rw [Nat.mul_comm,Nat.gcd_comm,restore_num]
  have cop : p.Coprime q := by
    unfold p q num
    rw [Nat.gcd_comm t]
    exact Nat.coprime_div_gcd_div_gcd hz
  have lt := Nat.lt_of_mul_lt_mul_right (show q*z < p*z by omega)
  have h : q*(3*x^2+(q*z)^2) = p*(3*y^2+(p*z)^2) := by
    rw [← eq,← ep,Nat.mul_right_comm q,Nat.mul_right_comm p] at he
    exact Nat.eq_of_mul_eq_mul_right hz he
  apply chart_lift (t := z) (y := y) cop lt (by omega)
  · have u := congrArg (fun n : Nat => (n:Int)) h
    push_cast at u
    grind
  · rw [← Int.natCast_mul,eq]; omega
  · rw [← Int.natCast_mul,ep]; omega

/-- All three slopes pass the lattice cutoff, with no primitivity
assumption on the collision. The first chart even passes at 3N. -/
theorem collision_cutoffs {w : Quad} {N : Nat} (hw : Good N w) :
    Below (num (w.c+w.d) (w.a+w.b)) (num (w.a+w.b) (w.c+w.d)) (3*N) ∧
    Below (num (w.c-w.a) (w.b-w.d)) (num (w.b-w.d) (w.c-w.a)) (6*N) ∧
    Below (num (w.d-w.a) (w.b-w.c)) (num (w.b-w.c) (w.d-w.a)) (6*N) := by
  obtain ⟨_,ac,cd,db,_,he⟩ := hw
  have hs := gap ac cd db he
  have ab : w.b-w.a+w.a = w.b := by omega
  have dc : w.d-w.c+w.c = w.d := by omega
  have ca : w.c-w.a+w.a = w.c := by omega
  have bd : w.b-w.d+w.d = w.b := by omega
  have da : w.d-w.a+w.a = w.d := by omega
  have bc : w.b-w.c+w.c = w.b := by omega
  refine ⟨Below.mono (from_chart (x := w.b-w.a) (y := w.d-w.c)
    hs (by omega) (by omega) (by omega) ?_) (by omega),
    Below.mono (from_chart (x := w.b+w.d) (y := w.c+w.a)
      (by omega) (by omega) (by omega) (by omega) ?_) (by omega),
    Below.mono (from_chart (x := w.b+w.c) (y := w.d+w.a)
      (by omega) (by omega) (by omega) (by omega) ?_) (by omega)⟩ <;> grind

private theorem square_cast (x : Int) : (↑(x.natAbs^2) : Int) = x^2 := by
  rw [Nat.pow_two,Int.natAbs_mul_self]; grind

private theorem small_table : (List.range 15).all (fun n =>
    (List.range 22).all (fun y =>
      decide (n = 0 ∨ (16*n^2 ≠ 7*y^2 ∧ 16*n^2 ≠ 7*y^2+837)))) = true := by
  decide

/-- Sharpness of the factor six, now including the lower bound on
the lattice minimum without enumerating any Eisenstein lifts. -/
theorem minimum_seven_four : Below 7 4 X ↔ 30 ≤ X := by
  rw [below_iff (by decide : Nat.Coprime 7 4) (by decide)]
  constructor
  · rintro ⟨x,y,t,hx,hX,e,h1,_⟩
    change 4*x^2 = 7*y^2+837*t^2 at e
    change 2 ∣ x-4*t at h1
    by_cases h : 30 ≤ X
    · exact h
    obtain ⟨n,hn⟩ : ∃ n : Nat, x = 2*(n:Int) := ⟨x.natAbs/2,by omega⟩
    rw [hn,show (2*(n:Int))^2 = 4*↑(n^2) by push_cast; grind,
      ← square_cast y,← square_cast t] at e
    have ns := Nat.pow_le_pow_left (by omega : n ≤ 14) 2
    have ys : y.natAbs < 22 := by
      by_cases hl : 22 ≤ y.natAbs
      · have := Nat.pow_le_pow_left hl 2; omega
      · omega
    have ts : t.natAbs ≤ 1 := by
      by_cases hl : 2 ≤ t.natAbs
      · have := Nat.pow_le_pow_left hl 2; omega
      · omega
    have f := List.all_eq_true.mp (List.all_eq_true.mp small_table n
      (List.mem_range.mpr (by omega))) y.natAbs (List.mem_range.mpr ys)
    have := of_decide_eq_true f
    rcases (show t.natAbs = 0 ∨ t.natAbs = 1 by omega) with ht|ht <;> rw [ht] at e <;> omega
  · exact fun h => ⟨30,6,2,by decide,h,by unfold Admissible; decide⟩

end Erdos1206.Eisenstein
