import Erdos1206.InverseRotation

/-!
Pack points (X,Y)/(pR) simultaneously over many different conic slopes.
When (K,R,r,s) are fixed, the squared distance for the norm x²+3y²
is at least K²/(pp'). The signed version allows both inverse rotations.
-/
namespace Erdos1206.RotationSpacing
open Rotation Collisions

variable {K R p q m n : Nat} {X Y U V r s : Int}

structure Located (K R : Nat) (r s : Int) (p q : Nat) (X Y : Int) : Prop where
  pos : 0 < p
  cp : K.Coprime p
  cr : K.Coprime R
  norm : X^2+3*Y^2 = (p : Int)*q*(R : Int)^2
  first : (K : Int) ∣ X-r*p*R
  second : (K : Int) ∣ Y
  root : (R : Int)^2 ∣ s^2+3
  line : (R : Int)^2 ∣ X-s*Y

theorem labels {f : Data} {k : Nat} {w : Quad} (form : Form f k w)
    (hf : Reduced f) (hn : NormEq f) :
    ∃ r s : Int, (modulus k : Int) ∣ r^3-1 ∧
      Located (modulus k) f.r r s f.p f.q f.x f.y := by
  obtain ⟨cp,cr,hy,r,s,d,e,u,v⟩ := form.roots hf hn
  exact ⟨r,s,d,Nat.lt_trans hf.qpos hf.lt,cp,cr,by exact_mod_cast (show _ = _ from hn),
    u,Int.natCast_dvd_natCast.mpr hy,e,v⟩

def dist (p m : Nat) (X Y U V : Int) :=
  (m*X-p*U)^2+3*(m*Y-p*V)^2

private theorem multiple (a : Located K R r s p q X Y) (b : Located K R r s m n U V) :
    (↑(p*m*K^2*R^2) : Int) ∣ dist p m X Y U V := by
  have mixed : (R : Int)^2 ∣ X*U+3*Y*V := by
    obtain ⟨i,hi⟩ := a.line
    obtain ⟨j,hj⟩ := b.line
    obtain ⟨u,hu⟩ := a.root
    exact ⟨i*U+j*s*Y+u*Y*V,by grind⟩
  have dv : (↑(p*m*R^2) : Int) ∣ dist p m X Y U V := by
    obtain ⟨l,hl⟩ := mixed
    have := a.norm
    have := b.norm
    refine ⟨(m : Int)*q+p*n-2*l,?_⟩
    unfold dist
    push_cast
    grind
  have dk : (↑(K^2) : Int) ∣ dist p m X Y U V := by
    obtain ⟨i,hi⟩ := a.first
    obtain ⟨j,hj⟩ := b.first
    obtain ⟨u,hu⟩ := a.second
    obtain ⟨v,hv⟩ := b.second
    refine ⟨(m*i-p*j)^2+3*(m*u-p*v)^2,?_⟩
    unfold dist
    push_cast
    grind
  rw [Int.ofNat_dvd_left] at dk dv ⊢
  rw [show p*m*K^2*R^2 = p*m*R^2*K^2 by grind]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ dv dk
  exact (((a.cp.mul_right b.cp).mul_right (a.cr.pow_right 2)).pow_left 2).symm

/-- Homogeneous form of the separation inequality. -/
theorem apart (a : Located K R r s p q X Y) (b : Located K R r s m n U V)
    (h : m*X ≠ p*U ∨ m*Y ≠ p*V) :
    (↑(p*m*K^2*R^2) : Int) ≤ dist p m X Y U V := by
  apply Int.le_of_dvd _ (multiple a b)
  have := Int.sq_nonneg (m*X-p*U)
  have := Int.sq_nonneg (m*Y-p*V)
  unfold dist
  have sq {a b : Int} (hne : a ≠ b) : 0 < (a-b)^2 := by
    rw [Int.pow_succ,Int.pow_one]
    rcases Int.lt_trichotomy (a-b) 0 with l|l|l
    · exact Int.mul_pos_of_neg_of_neg l l
    · omega
    · exact Int.mul_pos l l
  rcases h with h | h <;> have := sq h <;> omega

/-- The two numerators measuring displacement from (1,0) in the unit
disk are at most pR and, after multiplication by p, at most kb. -/
theorem box {w : Quad} {k : Nat} {f : Data}
    (hw : Good w.b w) (form : Form f k w) (hf : Reduced f) (hn : NormEq f) :
    f.x ≤ f.p*f.r ∧ f.y ≤ f.p*f.r ∧
    f.p*(f.p*f.r-f.x) ≤ k*w.b ∧ f.p*f.y ≤ k*w.b := by
  have lo : f.q ≤ f.p := Nat.le_of_lt hf.lt
  have bound : f.x^2+3*f.y^2 ≤ (f.p*f.r)^2 := by
    rw [show _ = _ from hn,Nat.mul_pow,Nat.pow_two f.p]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
  have hx : f.x ≤ f.p*f.r := Nat.le_of_not_gt fun h =>
    Nat.not_lt_of_ge (by omega) (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
  have hy : f.y ≤ f.p*f.r := Nat.le_of_not_gt fun h =>
    Nat.not_lt_of_ge (by omega) (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
  have hd := form.d
  have hb := form.b
  have hc := form.c
  rw [Nat.mul_assoc 3] at hd
  rw [Nat.mul_assoc 6] at hb hc
  obtain ⟨_,_,cd,db,_⟩ := hw
  have := Nat.mul_le_mul_right f.x lo
  have := Nat.mul_le_mul_left k (Nat.le_trans cd (Nat.le_of_lt db))
  refine ⟨hx,hy,?_,by omega⟩
  rw [Nat.mul_sub,← Nat.mul_assoc,← Nat.pow_two]
  omega

private def bin (a l p x : Int) := (a*x/(l*p)).toNat

private theorem floor_bounds {a l p x : Int} (ha : 0 < a) (hl : 0 < l)
    (hp : 0 < p) (hx : 0 ≤ x) :
    (bin a l p x : Int)*(l*p) ≤ a*x ∧ a*x < ((bin a l p x : Int)+1)*(l*p) := by
  have pos := Int.mul_pos hl hp
  have h := Int.ediv_nonneg (Int.mul_nonneg (Int.le_of_lt ha) hx) (Int.le_of_lt pos)
  unfold bin
  rw [Int.toNat_of_nonneg h]
  exact ⟨Int.ediv_mul_le _ (by omega),Int.lt_ediv_add_one_mul_self _ pos⟩

private theorem small {a l p m x u : Int} (ha : 0 < a) (hl : 0 < l)
    (hp : 0 < p) (hm : 0 < m) (hp' : 2*p ≤ a) (hm' : 2*m ≤ a)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (e : bin a l p x = bin a l m u) :
    2*(m*x-p*u) < p*l ∧ 2*(m*x-p*u) < m*l := by
  have b := (floor_bounds ha hl hp hx).2
  rw [e] at b
  have i := Int.mul_lt_mul_of_pos_left b hm
  have j := Int.mul_le_mul_of_nonneg_left (floor_bounds ha hl hm hu).1 (Int.le_of_lt hp)
  have f := Int.mul_le_mul_of_nonneg_right hm' (Int.le_of_lt (Int.mul_pos hp hl))
  have g := Int.mul_le_mul_of_nonneg_right hp' (Int.le_of_lt (Int.mul_pos hm hl))
  constructor <;> apply Int.lt_of_mul_lt_mul_left (a := a) _ (Int.le_of_lt ha) <;> grind

private theorem close {a l p m x u : Int} (ha : 0 < a) (hl : 0 < l)
    (hp : 0 < p) (hm : 0 < m) (hp' : 2*p ≤ a) (hm' : 2*m ≤ a)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (e : bin a l p x = bin a l m u) :
    4*(m*x-p*u)^2 < p*m*l^2 := by
  obtain ⟨hi,hi'⟩ := small ha hl hp hm hp' hm' hx hu e
  obtain ⟨hj,hj'⟩ := small ha hl hm hp hm' hp' hu hx e.symm
  have aux {a b d : Int} (h1 : d < a) (h2 : d < b) (hd : 0 ≤ d) :
      d^2 < a*b := by
    have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h2) hd
    have := Int.mul_lt_mul_of_pos_right h1 (show 0 < b by omega)
    rw [Int.pow_succ,Int.pow_one]; omega
  rcases Int.le_total 0 (m*x-p*u) with h | h
  · have := aux hi hi' (by omega)
    grind
  · have := aux hj hj' (by omega)
    grind

variable {A B : Nat}

def cell (K R A p : Nat) (X Y : Int) : Nat × Nat :=
  (bin A (↑(K*R)) p (↑(p*R)-X), bin A (↑(K*R)) p Y)

/-- A is twice an upper bound for both numerators. -/
theorem same_cell (a : Located K R r s p q X Y) (b : Located K R r s m n U V)
    (hl : 0 < K*R) (hp : 2*p ≤ A) (hm : 2*m ≤ A)
    (hx : X ≤ ↑(p*R)) (hu : U ≤ ↑(m*R)) (hy : 0 ≤ Y) (hv : 0 ≤ V)
    (e : cell K R A p X Y = cell K R A m U V) : m*X = p*U ∧ m*Y = p*V := by
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  have pp := a.pos
  have mp := b.pos
  have f (x u : Int) := close (x := x) (u := u) (a := (A : Int)) (l := (↑(K*R) : Int)) (p := (p : Int)) (m := (m : Int))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have x := f _ _ (by omega) (by omega) e1
  have y := f _ _ hy hv e2
  apply Classical.byContradiction
  intro h
  have d := apart a b (by omega)
  unfold dist at d
  push_cast at d x y
  grind

/-- Count a labelled family, assuming uniqueness on a ray.
B bounds the cell indices by bounding both displacements. -/
theorem count {α : Type} {P : α → Prop} (p q : α → Nat) (X Y : α → Int)
    (hl : 0 < K*R)
    (loc : ∀ i, P i → Located K R r s (p i) (q i) (X i) (Y i))
    (bounds : ∀ i, P i → 2*p i ≤ A ∧ X i ≤ ↑(p i*R) ∧ 0 ≤ Y i ∧
      (A : Int)*(↑(p i*R)-X i) ≤ B*(↑(K*R) : Int)*p i ∧
      (A : Int)*Y i ≤ B*(↑(K*R) : Int)*p i)
    (inj : ∀ i, P i → ∀ j, P j →
      p j*X i = p i*X j → p j*Y i = p i*Y j → i = j) :
    Count P ((B+1)*(B+1)) := by
  let c (i : α) := cell K R A (p i) (X i) (Y i)
  have size (i : α) (hi : P i) : (c i).1 ≤ B ∧ (c i).2 ≤ B := by
    obtain ⟨_,_,_,x,y⟩ := bounds i hi
    have pos := Nat.mul_pos hl (loc i hi).pos
    have aux (v : Int) (h : (A : Int)*v ≤ B*(↑(K*R) : Int)*p i) :
        bin A (↑(K*R)) (p i) v ≤ B := by
      rw [bin,Int.toNat_le]
      apply Int.ediv_le_of_le_mul (by exact_mod_cast pos)
      rwa [← Int.mul_assoc]
    exact ⟨aux _ x,aux _ y⟩
  apply (Count.interval (B+1)).index (fun j i => (c i).1+1 = j)
  · exact fun i hi => ⟨_,⟨Nat.succ_pos _,Nat.succ_le_succ (size i hi).1⟩,rfl⟩
  intro j _
  apply (Count.interval (B+1)).pull (fun i => (c i).2+1)
  · exact fun i hi => ⟨Nat.succ_pos _,Nat.succ_le_succ (size i hi.1).2⟩
  rintro i ⟨hi,ei⟩ t ⟨ht,et⟩ e
  obtain ⟨pi,xi,yi,_⟩ := bounds i hi
  obtain ⟨pt,xt,yt,_⟩ := bounds t ht
  have ce : c i = c t := Prod.ext (Nat.succ.inj (ei.trans et.symm)) (Nat.succ.inj e)
  exact (same_cell (loc i hi) (loc t ht) hl pi pt xi xt yi yt ce).elim (inj i hi t ht)

theorem recover {w : Quad} {f : Data} {k : Nat}
    (h : Form f k w) (hw : gcd w = 1) : output f = w := by
  have ha := h.a
  have hb := h.b
  have hc := h.c
  have hd := h.d
  have hr : raw f = Narrow.dil k w := by
    simp only [raw,Narrow.dil,Quad.mk.injEq]
    omega
  have he : gcd (raw f) = k := by
    rw [hr]
    unfold gcd at *
    simp only [Narrow.dil,Nat.gcd_mul_left,hw,Nat.mul_one]
  unfold output
  dsimp only
  rw [he,hr]
  simp only [Narrow.dil,Nat.mul_div_cancel_left _ h.pos]

/-- At fixed R, the normalized point determines the reduced rotation. -/
theorem ray {f g : Data} (hf : Reduced f) (hg : Reduced g)
    (nf : NormEq f) (ng : NormEq g) (rp : 0 < f.r) (er : f.r = g.r)
    (hx : g.p*f.x = f.p*g.x) (hy : g.p*f.y = f.p*g.y) : f = g := by
  have pf := Nat.lt_trans hf.qpos hf.lt
  have pg := Nat.lt_trans hg.qpos hg.lt
  have e : g.p*f.q = f.p*g.q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos pf pg) (Nat.pow_pos (n := 2) rp))
    have hu := congrArg (· ^ 2) hx
    have hv := congrArg (· ^ 2) hy
    unfold NormEq at nf ng
    rw [← er] at ng
    grind
  have d1 : f.p ∣ g.p := (show f.p.Coprime f.q from hf.slope).dvd_of_dvd_mul_right
    (by rw [e]; exact Nat.dvd_mul_right _ _)
  have d2 : g.p ∣ f.p := (show g.p.Coprime g.q from hg.slope).dvd_of_dvd_mul_right
    (by rw [← e]; exact Nat.dvd_mul_right _ _)
  have ep := Nat.dvd_antisymm d1 d2
  rw [← ep] at hx hy e
  have eq := Nat.eq_of_mul_eq_mul_left pf e
  have ex := Nat.eq_of_mul_eq_mul_left pf hx
  have ey := Nat.eq_of_mul_eq_mul_left pf hy
  cases f; cases g
  simp_all

/-- Apply the bin count to primitive collisions with a fixed label,
P ≤ p ≤ 2P. The bin bound B can use either size estimate. -/
theorem collision_count {N P : Nat} {S : Quad → Prop}
    (_hP : 0 < P) (hl : 0 < K*R)
    (width : 8*P ≤ B*K ∨ 24*N ≤ B*R*P)
    (f : Quad → Data) (k : Quad → Nat)
    (good : ∀ w, S w → Good w.b w ∧ w.b ≤ N ∧ gcd w = 1 ∧ Form (f w) (k w) w ∧
      Reduced (f w) ∧ NormEq (f w) ∧ (f w).r = R ∧ modulus (k w) = K ∧
      P ≤ (f w).p ∧ (f w).p ≤ 2*P ∧ Located K R r s (f w).p (f w).q (f w).x (f w).y) :
    Count S ((B+1)*(B+1)) := by
  apply count (A := 4*P) (r := r) (s := s) (fun w => (f w).p) (fun w => (f w).q)
    (fun w => ((f w).x : Int)) (fun w => ((f w).y : Int)) hl
  · intro w hw
    obtain ⟨_,_,_,_,_,_,_,_,_,_,l⟩ := good w hw
    exact l
  · intro w hw
    obtain ⟨h,n,_,form,red,norm,er,ek,lo,hi,_⟩ := good w hw
    obtain ⟨hx,hy,h1,h2⟩ := box h form red norm
    rw [er] at hx hy h1
    have hk := (modulus_bounds form.pos).2.2
    rw [ek] at hk
    have bound (z : Nat) (hz : z ≤ (f w).p*R) (hz' : (f w).p*z ≤ k w*w.b) :
        4*P*z ≤ B*(K*R)*(f w).p := by
      rcases width with a|a
      · have := Nat.mul_le_mul (show 4*P ≤ B*K by omega) hz
        grind
      · have m := Nat.mul_le_mul hk n
        have j := Nat.mul_le_mul_left K a
        have i := Nat.mul_le_mul_left B (Nat.mul_le_mul_left R lo)
        have u := Nat.mul_le_mul_right z lo
        have := Nat.mul_le_mul_left K i
        grind
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · rw [← Int.natCast_sub hx]
      exact_mod_cast bound _ (Nat.sub_le _ _) h1
    · exact_mod_cast bound _ hy h2
  · intro w hw v hv x y
    obtain ⟨_,_,pw,fw,rw',nw,ew,_⟩ := good w hw
    obtain ⟨_,_,pv,fv,rv,nv,ev,_⟩ := good v hv
    have pos := Nat.pos_of_mul_pos_left hl
    have e := ray rw' rv nw nv (ew ▸ pos) (ew.trans ev.symm) (by exact_mod_cast x) (by exact_mod_cast y)
    exact (recover fw pw).symm.trans ((congrArg output e).trans (recover fv pv))

end Erdos1206.RotationSpacing
