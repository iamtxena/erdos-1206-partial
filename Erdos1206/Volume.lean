import Erdos1206.Review14
import Erdos1206.Finite

/-!
Integer minors of rational isometries of binary forms. Use the first
column as coordinates on the plane of a fixed sign, with the denominator
as third coordinate. The second column enforces a large divisor of the
three-row determinant. A Gram identity controls it on short arcs.
-/
namespace Erdos1206.Volume
open Rotation Rulings

structure Lift where
  d : Int
  u : Z
  v : Z

def cross (x y : Z) := x.1*y.2 - x.2*y.1
def dot (G : Bin) (x y : Z) :=
  (G.a*x.1 + G.b*x.2)*y.1 + (G.b*x.1 + G.c*x.2)*y.2

/-- For C with columns u,v, the two columns of s C J_F = t J_G C.
The multipliers allow a change of scale of either form. -/
structure Plane (F G : Bin) (s t : Int) (X : Lift) : Prop where
  col₁ : s*(F.a*X.v.1 - F.b*X.u.1) = t*(J G X.u).1
  col₂ : s*(F.a*X.v.2 - F.b*X.u.2) = t*(J G X.u).2
  end₁ : s*(F.b*X.v.1 - F.c*X.u.1) = t*(J G X.v).1
  end₂ : s*(F.b*X.v.2 - F.c*X.u.2) = t*(J G X.v).2

def vol (X Y W : Lift) :=
  X.d * cross Y.u W.u + Y.d * cross W.u X.u + W.d * cross X.u Y.u

def content (F : Bin) :=
  Nat.gcd F.a.natAbs (Nat.gcd (2*F.b).natAbs F.c.natAbs)

variable {F G : Bin} {s t r : Int} {X Y W : Lift}

/-- Each projected area is a coefficient of a quadratic proportional to F.
No assumption on the square class or on invertibility of X,Y is needed. -/
theorem minors (hs : s ≠ 0) (hx : Plane F G s t X) (hy : Plane F G s t Y) :
    F.a * (cross X.v Y.u + cross X.u Y.v) = 2*F.b * cross X.u Y.u ∧
    F.a * cross X.v Y.v = F.c * cross X.u Y.u := by
  obtain ⟨x₁,x₂,_,_⟩ := hx
  obtain ⟨y₁,y₂,y₃,y₄⟩ := hy
  simp only [cross,J] at *
  constructor <;> apply Int.eq_of_mul_eq_mul_left hs <;> grind

private theorem area (hs : s ≠ 0) (hx : Plane F G s t X) (hy : Plane F G s t Y) :
    F.a ∣ 2*F.b * cross X.u Y.u ∧ F.a ∣ F.c * cross X.u Y.u := by
  obtain ⟨e,f⟩ := minors hs hx hy
  exact ⟨⟨_,e.symm⟩,⟨_,f.symm⟩⟩

/-- A direct lower bound for the projected covolume, including
the possible factor of two in the quadratic content. -/
theorem volume_dvd (hs : s ≠ 0) (hx : Plane F G s t X) (hy : Plane F G s t Y)
    (hw : Plane F G s t W) :
    F.a.natAbs ∣ (vol X Y W).natAbs * content F := by
  have linear (k : Int) (h : F.a ∣ k * cross Y.u W.u)
      (j : F.a ∣ k * cross W.u X.u) (i : F.a ∣ k * cross X.u Y.u) :
      F.a.natAbs ∣ (vol X Y W).natAbs * k.natAbs := by
    rw [← Int.natAbs_mul, Int.natAbs_dvd_natAbs]
    have eq : vol X Y W * k = X.d*(k*cross Y.u W.u) +
        Y.d*(k*cross W.u X.u) + W.d*(k*cross X.u Y.u) := by unfold vol; grind
    rw [eq]
    exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_right h)
      (Int.dvd_mul_of_dvd_right j)) (Int.dvd_mul_of_dvd_right i)
  have e := area hs hy hw
  have f := area hs hw hx
  have g := area hs hx hy
  simp only [content, ← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_mul_left _ _)
    (Nat.dvd_gcd (linear _ e.1 f.1 g.1) (linear _ e.2 f.2 g.2))

def defect (G : Bin) (r : Int) (X Y : Lift) := r * X.d * Y.d - dot G X.u Y.u

/-- Determinant of the Gram matrix for diag(r,-G). -/
private theorem gram (G : Bin) (r : Int) (X Y W : Lift) :
    r * det G * (vol X Y W)^2 =
      defect G r X X * defect G r Y Y * defect G r W W
      + 2 * defect G r X Y * defect G r Y W * defect G r W X
      - defect G r X X * (defect G r Y W)^2
      - defect G r Y Y * (defect G r W X)^2
      - defect G r W W * (defect G r X Y)^2 := by
  simp only [vol,cross,det,defect,dot]
  grind

/-- The area squared for three points on one conic is a product
of three chord factors. This gives cubic decay in the arc length. -/
theorem volume_identity (hx : val G X.u = r*X.d^2) (hy : val G Y.u = r*Y.d^2)
    (hw : val G W.u = r*W.d^2) :
    r * det G * (vol X Y W)^2 =
      2 * defect G r X Y * defect G r Y W * defect G r W X := by
  have self (A : Lift) (h : val G A.u = r*A.d^2) : defect G r A A = 0 := by
    simp only [defect, dot, val] at *
    grind
  simpa only [self X hx,self Y hy,self W hw,Int.zero_mul,Int.zero_add,Int.sub_zero]
    using gram G r X Y W


/-- The first column lies on a fixed nonzero level of G. -/
structure Point (F G : Bin) (s t r : Int) (X : Lift) : Prop
    extends Plane F G s t X where
  pos : 0 < X.d
  level : val G X.u = r*X.d^2

/-- Equality as rational matrices, without reducing fractions. -/
def Same (X Y : Lift) : Prop :=
  Y.d*X.u.1 = X.d*Y.u.1 ∧ Y.d*X.u.2 = X.d*Y.u.2 ∧
  Y.d*X.v.1 = X.d*Y.v.1 ∧ Y.d*X.v.2 = X.d*Y.v.2

private theorem same (hs : s ≠ 0) (ha : F.a ≠ 0)
    (hx : Plane F G s t X) (hy : Plane F G s t Y)
    (h₁ : Y.d*X.u.1 = X.d*Y.u.1) (h₂ : Y.d*X.u.2 = X.d*Y.u.2) : Same X Y := by
  have scaled (A : Lift) (h : Plane F G s t A) (d : Int) :
      s*F.a*(d*A.v.1) = s*F.b*(d*A.u.1) - t*(G.b*(d*A.u.1)+G.c*(d*A.u.2)) ∧
      s*F.a*(d*A.v.2) = s*F.b*(d*A.u.2) + t*(G.a*(d*A.u.1)+G.b*(d*A.u.2)) := by
    obtain ⟨e,f,_,_⟩ := h
    simp only [J] at e f
    clear h₁ h₂ hx hy
    constructor <;> grind
  have x := scaled X hx Y.d
  have y := scaled Y hy X.d
  rw [h₁,h₂] at x
  exact ⟨h₁,h₂,Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hs ha) (x.1.trans y.1.symm),
    Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hs ha) (x.2.trans y.2.symm)⟩

private theorem defect_ne (hs : s ≠ 0) (ha : F.a ≠ 0) (hr : r ≠ 0) (hg : det G ≠ 0)
    (hx : Point F G s t r X) (hy : Point F G s t r Y) (ne : ¬ Same X Y) :
    defect G r X Y ≠ 0 := by
  intro h
  have he : val G X.u * val G Y.u = (dot G X.u Y.u)^2 + det G * (cross X.u Y.u)^2 := by
    simp only [val,dot,det,cross]
    grind
  have hd : dot G X.u Y.u = r*X.d*Y.d := by unfold defect at h; omega
  rw [hx.level,hy.level,hd] at he
  have hc : cross X.u Y.u = 0 := by
    apply Classical.byContradiction
    intro hn
    apply Int.mul_ne_zero hg (Int.pow_ne_zero (m := 2) hn)
    grind
  have e : val G X.u * Y.u.1 = dot G X.u Y.u * X.u.1 + cross X.u Y.u * (J G X.u).1 ∧
           val G X.u * Y.u.2 = dot G X.u Y.u * X.u.2 + cross X.u Y.u * (J G X.u).2 := by
    simp only [val,dot,cross,J]
    constructor <;> grind
  rw [hc,hd,hx.level] at e
  have hpos := hx.pos
  apply ne
  apply same hs ha hx.toPlane hy.toPlane <;>
    apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hr (show X.d ≠ 0 by omega)) <;> grind

theorem independent (hs : s ≠ 0) (ha : F.a ≠ 0) (hr : r ≠ 0) (hg : det G ≠ 0)
    (hx : Point F G s t r X) (hy : Point F G s t r Y) (hw : Point F G s t r W)
    (hxy : ¬ Same X Y) (hyw : ¬ Same Y W) (hwx : ¬ Same W X) :
    vol X Y W ≠ 0 := by
  have ne := Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (by decide : (2:Int) ≠ 0)
    (defect_ne hs ha hr hg hx hy hxy)) (defect_ne hs ha hr hg hy hw hyw))
    (defect_ne hs ha hr hg hw hx hwx)
  rw [← volume_identity hx.level hy.level hw.level] at ne
  intro h
  rw [h] at ne
  simp at ne

theorem lower (hs : s ≠ 0) (ha : F.a ≠ 0) (hr : r ≠ 0) (hg : det G ≠ 0)
    (hx : Point F G s t r X) (hy : Point F G s t r Y) (hw : Point F G s t r W)
    (hxy : ¬ Same X Y) (hyw : ¬ Same Y W) (hwx : ¬ Same W X) :
    F.a.natAbs ≤ (vol X Y W).natAbs * content F := by
  have hpos := Int.natAbs_pos.mpr (independent hs ha hr hg hx hy hw hxy hyw hwx)
  have hc : 0 < content F := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
  exact Nat.le_of_dvd (Nat.mul_pos hpos hc) (volume_dvd hs hx.toPlane hy.toPlane hw.toPlane)

variable {K B : Nat}

/-- Any collection with sufficiently small pairwise defects has size ≤ 2. -/
theorem two {α : Type} {P : α → Prop} (f : α → Lift)
    (hs : s ≠ 0) (ha : F.a ≠ 0) (hr : r ≠ 0) (hg : det G ≠ 0)
    (point : ∀ i, P i → Point F G s t r (f i))
    (inj : ∀ i, P i → ∀ j, P j → Same (f i) (f j) → i = j)
    (small : ∀ i, P i → ∀ j, P j → K^2*(defect G r (f i) (f j)).natAbs ≤ B)
    (gap : 2*B^3*(content F)^2 < K^6 * (r.natAbs*(det G).natAbs) * F.a.natAbs^2) :
    Count P 2 := by
  by_cases hex : ∃ i, P i
  · obtain ⟨i,hi⟩ := hex
    by_cases h : ∃ j, P j ∧ i ≠ j
    · obtain ⟨j,hj,hij⟩ := h
      refine ⟨[i,j],by simp,?_⟩
      intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      by_cases hki : k = i
      · exact Or.inl hki
      by_cases hkj : k = j
      · exact Or.inr hkj
      have l := lower hs ha hr hg (point i hi) (point j hj) (point k hk)
        (fun e => hij (inj i hi j hj e)) (fun e => hkj (inj j hj k hk e).symm)
        (fun e => hki (inj k hk i hi e))
      have e := congrArg Int.natAbs (volume_identity (point i hi).level
        (point j hj).level (point k hk).level)
      simp only [Int.natAbs_mul,Int.natAbs_pow,show (2:Int).natAbs = 2 from rfl] at e
      have u := Nat.mul_le_mul (Nat.mul_le_mul (small i hi j hj) (small j hj k hk))
        (small k hk i hi)
      have lo := Nat.mul_le_mul_left (K^6*(r.natAbs*(det G).natAbs)) (Nat.pow_le_pow_left l 2)
      have up := Nat.mul_le_mul_right ((content F)^2) (Nat.mul_le_mul_left 2 u)
      rw [Nat.mul_pow, ← Nat.mul_assoc _ _ (content F ^ 2), Nat.mul_assoc (K^6) _ ((vol _ _ _).natAbs ^ 2),e] at lo
      exfalso
      exact Nat.not_lt_of_ge (Nat.le_trans lo (by grind)) gap
    · exact ⟨[i],by simp, fun j hj => by
        have : i = j := Classical.byContradiction fun he => h ⟨j,hj,he⟩
        simp [this]⟩
  · exact Count.empty fun i hi => hex ⟨i,hi⟩


/-! Cover the conic by the four quadrants of its normal. Within
one quadrant a signed difference of the two coordinates controls
both coordinate differences. -/

def nx (G : Bin) (X : Lift) := G.a*X.u.1 + G.b*X.u.2
def ny (G : Bin) (X : Lift) := G.b*X.u.1 + G.c*X.u.2
def sg (i : Bool) : Int := if i then -1 else 1
def chart (G : Bin) (i j : Bool) (X : Lift) :=
  0 ≤ sg i * nx G X ∧ 0 ≤ sg j * ny G X
def proj (i j : Bool) (X : Lift) := sg i * X.u.1 - sg j * X.u.2

private theorem signs {a b u v : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b)
    (e : a*u+b*v = 0) : u.natAbs ≤ (u-v).natAbs ∧ v.natAbs ≤ (u-v).natAbs := by
  have pos (x y : Int) (hx : 0 < x) (hy : 0 < y) : 0 < a*x+b*y := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) ha
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) hb
    omega
  have h₁ : ¬ (0 < u ∧ 0 < v) := fun h => (by have := pos u v h.1 h.2; omega)
  have h₂ : ¬ (u < 0 ∧ v < 0) := by
    intro w
    have := pos (-u) (-v) (by omega) (by omega)
    rw [Int.mul_neg,Int.mul_neg] at this
    omega
  omega

private theorem sg_sq (i : Bool) : sg i * sg i = 1 := by cases i <;> decide
private theorem sg_abs (i : Bool) (x : Int) : (sg i * x).natAbs = x.natAbs := by
  cases i <;> simp [sg]

def dx (X Y : Lift) := Y.d*X.u.1-X.d*Y.u.1
def dy (X Y : Lift) := Y.d*X.u.2-X.d*Y.u.2

private theorem project {i j : Bool} (hr : r ≠ 0)
    (hx : Point F G s t r X) (hy : Point F G s t r Y)
    (cx : chart G i j X) (cy : chart G i j Y) :
    (dx X Y).natAbs ≤ (Y.d*proj i j X - X.d*proj i j Y).natAbs ∧
    (dy X Y).natAbs ≤ (Y.d*proj i j X - X.d*proj i j Y).natAbs := by
  let a := Y.d*(sg i*nx G X) + X.d*(sg i*nx G Y)
  let b := Y.d*(sg j*ny G X) + X.d*(sg j*ny G Y)
  have dxp := hx.pos
  have dyp := hy.pos
  have e₁ := Int.mul_nonneg (Int.le_of_lt dyp) cx.1
  have e₂ := Int.mul_nonneg (Int.le_of_lt dxp) cy.1
  have e₃ := Int.mul_nonneg (Int.le_of_lt dyp) cx.2
  have e₄ := Int.mul_nonneg (Int.le_of_lt dxp) cy.2
  have pos : 0 < a+b := by
    apply Int.lt_of_not_ge
    intro h
    unfold a b at h
    have h₁ : Y.d*(sg i*nx G X) = 0 := by omega
    have h₂ : Y.d*(sg j*ny G X) = 0 := by omega
    have aux (k : Bool) (z : Int) (e : Y.d*(sg k*z) = 0) : z = 0 := by
      have n : sg k ≠ 0 := by cases k <;> decide
      exact (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp e).resolve_left (by omega))).resolve_left n
    have f := aux _ _ h₁
    have g := aux _ _ h₂
    have eq : val G X.u = nx G X * X.u.1 + ny G X * X.u.2 := by
      simp only [nx,ny,val]; grind
    rw [hx.level,f,g,Int.zero_mul,Int.zero_mul,Int.add_zero] at eq
    exact Int.mul_ne_zero hr (Int.pow_ne_zero (show X.d ≠ 0 by omega)) eq
  have eq : a*(sg i*dx X Y) + b*(sg j*dy X Y) = 0 := by
    have e : (Y.d*nx G X + X.d*nx G Y)*dx X Y +
        (Y.d*ny G X + X.d*ny G Y)*dy X Y =
        Y.d^2*val G X.u-X.d^2*val G Y.u := by
      simp only [nx,ny,dx,dy,val]; grind
    rw [hx.level,hy.level] at e
    unfold a b
    have := sg_sq i
    have := sg_sq j
    grind
  have z := signs (by unfold a; omega : 0 ≤ a) (by unfold b; omega : 0 ≤ b) pos eq
  have ident : sg i*dx X Y - sg j*dy X Y = Y.d*proj i j X - X.d*proj i j Y := by
    simp only [proj,dx,dy]; grind
  rw [sg_abs,sg_abs,ident] at z
  exact z

def weight (G : Bin) := G.a.natAbs + (2*G.b).natAbs + G.c.natAbs

private theorem small_defect {R D : Nat} (hx : Point F G s t r X) (hy : Point F G s t r Y)
    (hX : X.d.natAbs ≤ D) (hY : Y.d.natAbs ≤ D)
    (h₁ : K*(dx X Y).natAbs ≤ R*X.d.natAbs*Y.d.natAbs)
    (h₂ : K*(dy X Y).natAbs ≤ R*X.d.natAbs*Y.d.natAbs) :
    K^2*(defect G r X Y).natAbs ≤ weight G * (R*D)^2 := by
  have chord : val G (dx X Y,dy X Y) = 2*X.d*Y.d*defect G r X Y := by
    have e : val G (dx X Y,dy X Y) =
        Y.d^2*val G X.u+X.d^2*val G Y.u-2*X.d*Y.d*dot G X.u Y.u := by
      simp only [dx,dy,val,dot]; grind
    rw [e,hx.level,hy.level]
    unfold defect
    grind
  let x := dx X Y
  let y := dy X Y
  have ub : (val G (x,y)).natAbs ≤
      G.a.natAbs*x.natAbs^2 + (2*G.b).natAbs*x.natAbs*y.natAbs + G.c.natAbs*y.natAbs^2 := by
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.le_trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
    simp only [Int.natAbs_mul,Int.natAbs_pow,Nat.le_refl]
  have hw := Nat.mul_le_mul_left (K^2) ub
  have key := Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left G.a.natAbs (Nat.pow_le_pow_left h₁ 2))
    (Nat.mul_le_mul_left (2*G.b).natAbs (Nat.mul_le_mul h₁ h₂)))
    (Nat.mul_le_mul_left G.c.natAbs (Nat.pow_le_pow_left h₂ 2))
  unfold x y at hw
  rw [chord] at hw
  simp only [Int.natAbs_mul,show (2:Int).natAbs = 2 from rfl] at hw
  have hp := hx.pos
  have hq := hy.pos
  have hd := Nat.mul_le_mul hX hY
  have w := Nat.mul_le_mul_left (weight G*R^2*(X.d.natAbs*Y.d.natAbs)) hd
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X.d.natAbs*Y.d.natAbs from
    Nat.mul_pos (by omega) (by omega))
  clear h₁ h₂ hX hY hd ub
  have hh : K^2*(2*X.d.natAbs*Y.d.natAbs*(defect G r X Y).natAbs)
      ≤ weight G * (R*X.d.natAbs*Y.d.natAbs)^2 := by
    refine Nat.le_trans hw ?_
    unfold weight
    clear hw w
    calc
      _ = G.a.natAbs*(K*(dx X Y).natAbs)^2 +
          (2*G.b).natAbs*((K*(dx X Y).natAbs)*(K*(dy X Y).natAbs)) +
          G.c.natAbs*(K*(dy X Y).natAbs)^2 := by clear key; rw [Int.natAbs_mul (2:Int) G.b, show (2:Int).natAbs = 2 from rfl]; grind
      _ ≤ _ := key
      _ = _ := by clear key; grind
  have ww : weight G * (R*X.d.natAbs*Y.d.natAbs)^2 ≤
      X.d.natAbs*Y.d.natAbs*(weight G*(R*D)^2) := by
    clear hw key hh
    grind
  refine Nat.le_trans ?_ (Nat.le_trans hh ww)
  clear hw key hh ww w
  rw [show K^2*(2*X.d.natAbs*Y.d.natAbs*(defect G r X Y).natAbs) =
    2*(X.d.natAbs*Y.d.natAbs*(K^2*(defect G r X Y).natAbs)) by grind]
  omega


/-- Bin the signed projection divided by d, between -R and R. -/
private theorem bin {R : Nat} {d z : Int} (hd : 0 < d) (hR : 0 < R)
    (hz : z.natAbs ≤ R*d.natAbs) (K : Nat) :
    ∃ n : Nat, (0 < n ∧ n ≤ 2*K+1) ∧
      (n-1 : Nat)*(R:Int)*d ≤ (K:Int)*(z+R*d) ∧
      (K:Int)*(z+R*d) < (n:Int)*R*d := by
  let a := (K:Int)*(z+R*d)
  let b := (R:Int)*d
  have hp : 0 < b := Int.mul_pos (by omega) hd
  have hh : -(R*d) ≤ z ∧ z ≤ R*d := by
    have := Int.ofNat_le.mpr hz
    rw [Int.natCast_mul,Int.natAbs_of_nonneg (Int.le_of_lt hd)] at this
    omega
  have ha : 0 ≤ a := Int.mul_nonneg (by omega) (by omega)
  have hc : a ≤ (2*K:Int)*b := by
    have he := Int.mul_le_mul_of_nonneg_left (show z+R*d ≤ 2*((R:Int)*d) by omega)
      (show 0 ≤ (K:Int) by omega)
    unfold a b
    grind
  have h₀ := Int.ediv_nonneg ha (Int.le_of_lt hp)
  have h₁ := Int.ediv_le_of_le_mul hp hc
  refine ⟨(a/b).toNat+1,⟨by omega,by omega⟩,?_,?_⟩
  · rw [Nat.add_sub_cancel,Int.toNat_of_nonneg h₀,Int.mul_assoc]
    exact Int.ediv_mul_le a (by omega : b ≠ 0)
  · rw [Int.natCast_add,Int.toNat_of_nonneg h₀,Int.mul_assoc]
    exact Int.lt_ediv_add_one_mul_self a hp

private theorem close {n R : Nat} {x y d e : Int} (hd : 0 < d) (he : 0 < e)
    (hn : 0 < n) (hx : (n-1 : Nat)*(R:Int)*d ≤ (K:Int)*(x+R*d))
    (hy : (K:Int)*(y+R*e) < (n:Int)*R*e) :
    (K:Int)*(d*y-e*x) ≤ (R:Int)*d*e := by
  have hl := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt he)
  have hu := Int.mul_lt_mul_of_pos_left hy hd
  rw [Int.natCast_sub hn,Int.natCast_one] at hl
  have h := Int.sub_lt_sub_of_lt_of_le hu hl
  calc
    _ = d*((K:Int)*(y+R*e)) - e*((K:Int)*(x+R*d)) := by grind
    _ ≤ _ := Int.le_of_lt h
    _ = _ := by grind

private theorem bin_diff {n R : Nat} {x y d e : Int} (hd : 0 < d) (he : 0 < e)
    (hn : 0 < n)
    (hx : (n-1 : Nat)*(R:Int)*d ≤ (K:Int)*(x+R*d) ∧ (K:Int)*(x+R*d) < (n:Int)*R*d)
    (hy : (n-1 : Nat)*(R:Int)*e ≤ (K:Int)*(y+R*e) ∧ (K:Int)*(y+R*e) < (n:Int)*R*e) :
    K*(e*x-d*y).natAbs ≤ R*d.natAbs*e.natAbs := by
  have h := close hd he hn hx.1 hy.2
  have l := close he hd hn hy.1 hx.2
  rw [Int.mul_right_comm (R:Int)] at l
  have v : ((K:Int)*(e*x-d*y)).natAbs ≤ R*d.natAbs*e.natAbs := by
    rw [show (K:Int)*(d*y-e*x) = -((K:Int)*(e*x-d*y)) by grind] at h
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_mul,Int.natAbs_of_nonneg (Int.le_of_lt hd),
      Int.natAbs_of_nonneg (Int.le_of_lt he)]
    omega
  rw [Int.natAbs_mul] at v
  exact v

/-- Count distinct rational maps up to height D whose first columns
have l¹ norm at most R. The inequality is the only scale condition. -/
theorem count {α : Type} {P : α → Prop} {R D : Nat} (f : α → Lift)
    (hs : s ≠ 0) (ha : F.a ≠ 0) (hr : r ≠ 0) (hg : det G ≠ 0)
    (hR : 0 < R) (point : ∀ i, P i → Point F G s t r (f i))
    (inj : ∀ i, P i → ∀ j, P j → Same (f i) (f j) → i = j)
    (bound : ∀ i, P i → (f i).d.natAbs ≤ D ∧
        (f i).u.1.natAbs+(f i).u.2.natAbs ≤ R*(f i).d.natAbs)
    (gap : 2*(weight G*(R*D)^2)^3*(content F)^2 <
        K^6 * (r.natAbs*(det G).natAbs) * F.a.natAbs^2) :
    Count P (4*((2*K+1)*2)) := by
  have charts : Count (fun _ : Bool × Bool => True) 4 := by
    refine ⟨[(false,false),(false,true),(true,false),(true,true)],by decide,?_⟩
    rintro ⟨i,j⟩ _
    cases i <;> cases j <;> decide
  apply charts.index (fun ij x => chart G ij.1 ij.2 (f x))
  · intro x _
    have exists_sign (z : Int) : ∃ i, 0 ≤ sg i*z := by
      by_cases h : 0 ≤ z
      · exact ⟨false,by simpa [sg]⟩
      · exact ⟨true,by simp [sg]; omega⟩
    obtain ⟨i,h⟩ := exists_sign (nx G (f x))
    obtain ⟨j,l⟩ := exists_sign (ny G (f x))
    exact ⟨(i,j),trivial,h,l⟩
  rintro ⟨i,j⟩ _
  apply (Count.interval (2*K+1)).index (fun n x =>
    (n-1 : Nat)*(R:Int)*(f x).d ≤ (K:Int)*(proj i j (f x)+R*(f x).d) ∧
    (K:Int)*(proj i j (f x)+R*(f x).d) < (n:Int)*R*(f x).d)
  · rintro x ⟨h,_⟩
    apply bin (point x h).pos hR
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    rw [sg_abs,sg_abs]
    exact (bound x h).2
  intro n hn
  apply two f hs ha hr hg (fun x h => point x h.1.1)
    (fun x h y k => inj x h.1.1 y k.1.1) _ gap
  rintro x ⟨⟨px,cx⟩,bx⟩ y ⟨⟨py,cy⟩,by'⟩
  have h := bin_diff (point x px).pos (point y py).pos hn.1 bx by'
  have l := project hr (point x px) (point y py) cx cy
  exact small_defect (point x px) (point y py) (bound x px).1 (bound y py).1
    (Nat.le_trans (Nat.mul_le_mul_left K l.1) h)
    (Nat.le_trans (Nat.mul_le_mul_left K l.2) h)


/-! Bridge to the actual maps in Rulings. The columns of the
matrix acting on x are (M₀₁,M₁₁) and (-M₀₀,-M₁₀). -/

def raw (m : Nat) (M : Matrix) : Lift :=
  ⟨m, (M false true,M true true), (-M false false,-M true false)⟩

def scale (g : Int) (X : Lift) : Lift :=
  ⟨g*X.d, (g*X.u.1,g*X.u.2), (g*X.v.1,g*X.v.2)⟩

private theorem reduce {m : Nat} (hm : 0 < m) (M : Matrix) :
    ∃ X : Lift, X.d = denom m M ∧ 0 < X.d ∧
        scale (Rulings.content m M) X = raw m M := by
  let g := Rulings.content m M
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hd : g ∣ m := Nat.gcd_dvd_left _ _
  have hx : 0 < denom m M := Nat.div_pos (Nat.le_of_dvd hm hd) hp
  have h : g ∣ Nat.gcd (Nat.gcd (M false false).natAbs (M false true).natAbs)
      (Nat.gcd (M true false).natAbs (M true true).natAbs) := Nat.gcd_dvd_right _ _
  have u := Nat.dvd_trans h (Nat.gcd_dvd_left _ _)
  have v := Nat.dvd_trans h (Nat.gcd_dvd_right _ _)
  obtain ⟨a,ha⟩ := Int.ofNat_dvd_left.mpr (Nat.dvd_trans u (Nat.gcd_dvd_left _ _))
  obtain ⟨b,hb⟩ := Int.ofNat_dvd_left.mpr (Nat.dvd_trans u (Nat.gcd_dvd_right _ _))
  obtain ⟨c,hc⟩ := Int.ofNat_dvd_left.mpr (Nat.dvd_trans v (Nat.gcd_dvd_left _ _))
  obtain ⟨d,hd'⟩ := Int.ofNat_dvd_left.mpr (Nat.dvd_trans v (Nat.gcd_dvd_right _ _))
  have eg : g * denom m M = m := Nat.mul_div_cancel' hd
  refine ⟨⟨denom m M,(b,d),(-a,-c)⟩,rfl,Int.natCast_pos.mpr hx,?_⟩
  change scale (g:Int) _ = _
  simp only [scale,raw,ha,hb,hc,hd',Int.mul_neg,← Int.natCast_mul,eg]

private theorem raw_point {x y : Z} {n b : Nat} {a : Int}
    (hn : 0 < n) (hb : 0 < b) (hx : val F x = n) (hy : val G y = n)
    (hd : (b:Int)^2*det F = a^2*det G) :
    Point F G b a F.a (raw (b*n) (num F G x y a b)) := by
  constructor
  · constructor <;> simp only [raw,num,coord,J,ite_true,ite_false,Bool.false_eq_true] <;>
      unfold det at hd <;> grind
  · exact Int.natCast_pos.mpr (Nat.mul_pos hb hn)
  · have h := (isometry hx hy hd (1,0)).2
    simpa [val,act,raw,Int.mul_comm] using h

/-- Both signs of the equal-value maps give points in the counting
theorem at exactly the denominators bounded by Rulings.denominators. -/
theorem reduced_point {x y : Z} {n b : Nat} {a : Int}
    (hn : 0 < n) (hb : 0 < b) (hx : val F x = n) (hy : val G y = n)
    (hd : (b:Int)^2*det F = a^2*det G) :
    ∃ X : Lift, X.d = denom (b*n) (num F G x y a b) ∧ Point F G b a F.a X ∧
      X.u.1*x.1 + X.v.1*x.2 = X.d*y.1 ∧ X.u.2*x.1 + X.v.2*x.2 = X.d*y.2 := by
  let m := b*n
  let M := num F G x y a b
  let g := Rulings.content m M
  have hm := Nat.mul_pos hb hn
  have hg : (g:Int) ≠ 0 := Int.ofNat_ne_zero.mpr
    (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hm))
  obtain ⟨X,hX,hp,he⟩ := reduce hm M
  have point : Point F G b a F.a (scale (g:Int) X) := by
    rw [show scale (g:Int) X = _ from he]
    exact raw_point hn hb hx hy hd
  have action (Y : Lift) : Y = raw m M →
      Y.u.1*x.1 + Y.v.1*x.2 = Y.d*y.1 ∧ Y.u.2*x.1 + Y.v.2*x.2 = Y.d*y.2 := by
    rintro rfl
    have e : act M x = ((b:Int)*n*y.1,(b:Int)*n*y.2) := (isometry hx hy hd x).1
    simp only [act,raw,m,Int.natCast_mul,Prod.mk.injEq] at e ⊢
    constructor <;> grind
  refine ⟨X,hX,⟨?_,hp,?_⟩,?_⟩
  · obtain ⟨e,f,h,i⟩ := point.toPlane
    change Plane F G b a X
    simp only [scale,J] at e f h i
    constructor <;> apply Int.eq_of_mul_eq_mul_left hg <;> simp only [J] <;> grind
  · have e := point.level
    apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m := 2) hg)
    simp only [scale,val] at e ⊢
    grind
  · have e := action (scale (g:Int) X) he
    simp only [scale] at e
    constructor <;> apply Int.eq_of_mul_eq_mul_left hg <;> grind

end Erdos1206.Volume
