/-!
Integer positive semidefinite kernels for products of local collision laws.

Write D for diagonal marginal mass and P for joint mass. A uniform
lower spectral bound -r/s on different alphabets can be combined with
no loss, even though the joint laws need not be positive semidefinite.
All test vectors have finite support, without any condition on the
size of the alphabets. Repetitions in a list add their coefficients.
-/
namespace Erdos1206.Tensor

variable {α β : Type}

abbrev Kernel (α : Type) := α → α → Int
abbrev Vec (α : Type) := List (α × Int)

def ev (l : Vec α) (f : α → Int) : Int :=
  (l.map fun z => z.2 * f z.1).sum

def quad (l : Vec α) (P : Kernel α) := ev l fun x => ev l (P x)

structure PSD (P : Kernel α) : Prop where
  sym : ∀ x y, P x y = P y x
  pos : ∀ l, 0 ≤ quad l P

theorem linear (l : Vec α) (u v : Int) (f g : α → Int) :
    ev l (fun x => u*f x + v*g x) = u*ev l f + v*ev l g := by
  induction l with
  | nil => simp [ev]
  | cons z l ih =>
    simp only [ev,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem smul (l : Vec α) (u : Int) (f : α → Int) :
    ev l (fun x => u*f x) = u*ev l f := by
  simpa using linear l u 0 f f

theorem combine (l : Vec α) (u v : Int) (P Q : Kernel α) :
    quad l (fun x y => u*P x y + v*Q x y) = u*quad l P + v*quad l Q := by
  unfold quad
  simp only [linear]

theorem scale (l : Vec α) (u : Int) (P : Kernel α) :
    quad l (fun x y => u*P x y) = u*quad l P := by
  unfold quad
  simp only [smul]

def shift (l : Vec α) (f : α → Int) : Vec α := l.map fun z => (z.1,z.2*f z.1)

theorem shift_ev (l : Vec α) (f g : α → Int) :
    ev (shift l f) g = ev l (fun x => f x * g x) := by
  simp [ev,shift,List.map_map,Function.comp_def,Int.mul_assoc]

theorem shift_quad (l : Vec α) (P : Kernel α) (f : α → Int) :
    quad (shift l f) P = quad l (fun x y => f x * f y * P x y) := by
  unfold quad
  simp only [shift_ev,Int.mul_assoc,smul]

variable {P Q : Kernel α}

theorem PSD.shifted (h : PSD P) (f : α → Int) :
    PSD (fun x y => f x * f y * P x y) := by
  refine ⟨fun x y => ?_,fun l => by rw [← shift_quad]; exact h.pos _⟩
  rw [h.sym x y,Int.mul_comm (f x)]

theorem PSD.reindex (h : PSD P) (f : β → α) :
    PSD (fun x y => P (f x) (f y)) := by
  refine ⟨fun x y => h.sym _ _,fun l => ?_⟩
  simpa [quad,ev,List.map_map,Function.comp_def] using
    h.pos (l.map fun z => (f z.1,z.2))

theorem PSD.mix (hp : PSD P) (hq : PSD Q) {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PSD (fun x y => u*P x y + v*Q x y) := by
  refine ⟨fun x y => by rw [hp.sym x y,hq.sym x y],fun l => ?_⟩
  rw [combine]
  exact Int.add_nonneg (Int.mul_nonneg hu (hp.pos l)) (Int.mul_nonneg hv (hq.pos l))

theorem PSD.congr (hp : PSD P) (h : ∀ x y, P x y = Q x y) : PSD Q := by
  rwa [← show P = Q from funext (fun x => funext (h x))]

theorem PSD.cancel {u : Int} (h : PSD (fun x y => u*P x y)) (hu : 0 < u) : PSD P := by
  refine ⟨fun x y => Int.eq_of_mul_eq_mul_left (by omega : u ≠ 0) (h.sym x y),fun l => ?_⟩
  have := h.pos l
  rw [scale] at this
  exact Int.nonneg_of_mul_nonneg_right this hu

theorem cons (l : Vec α) (a : α) (t : Int) (h : ∀ x y, P x y = P y x) :
    quad ((a,t)::l) P = t^2 * P a a + 2*t*ev l (P a) + quad l P := by
  have e (x : α) : ev ((a,t)::l) (P x) = t*P a x + ev l (P x) := by
    simp [ev,h x a]
  have e' (f : α → Int) : ev ((a,t)::l) f = t*f a + ev l f := by simp [ev]
  rw [quad,e']
  simp only [e]
  have H := linear l t 1 (P a) (fun x => ev l (P x))
  simp only [Int.one_mul] at H
  rw [H,quad]
  grind

/-- Zero diagonal entries cannot have a nonzero row. -/
theorem PSD.zero_row (hp : PSD P) {a : α} (ha : P a a = 0) (b : α) : P a b = 0 := by
  have hb := hp.pos [(b,1)]
  simp [quad,ev] at hb
  have h' := hp.pos [(a,-((P b b + 1)*P a b)), (b,1)]
  rw [cons _ _ _ hp.sym] at h'
  simp [quad,ev,ha] at h'
  by_cases hn : P a b = 0
  · exact hn
  have hs : 1 ≤ P a b ^ 2 := by
    have := Int.sq_nonneg (P a b)
    have := Int.pow_ne_zero (m := 2) hn
    omega
  have hm := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ P b b + 1 by omega)
  grind

/-- Eliminate a positive pivot, keeping the entries integral. -/
theorem PSD.pivot (hp : PSD P) (a : α) (ha : 0 < P a a) :
    PSD (fun x y => P a a * P x y + (-1) * (P a x * P a y)) := by
  refine ⟨fun x y => by rw [hp.sym x y,Int.mul_comm (P a x)],fun l => ?_⟩
  have h := hp.pos ((a,-ev l (P a)) :: shift l (fun _ => P a a))
  rw [cons _ _ _ hp.sym,shift_ev,smul,shift_quad,scale] at h
  have e : quad l (fun x y => P a x * P a y) = (ev l (P a))^2 := by
    unfold quad
    simp only [smul]
    rw [show (fun x => P a x * ev l (P a)) = (fun x => ev l (P a) * P a x) by
      funext x; rw [Int.mul_comm],smul]
    grind
  rw [combine,e]
  apply Int.nonneg_of_mul_nonneg_right _ ha
  grind

private theorem ev_zero (l : Vec α) : ev l (fun _ => 0) = 0 := by
  simpa using smul l 0 (fun _ => 1)

/-- Schur product theorem by elimination on the support of a vector. -/
theorem PSD.schur (hp : PSD P) (hq : PSD Q) :
    PSD (fun x y => P x y * Q x y) := by
  have sym (R : Kernel α) (hr : PSD R) (x y : α) :
      R x y * Q x y = R y x * Q y x := by rw [hr.sym x y,hq.sym x y]
  refine ⟨sym P hp,fun l => ?_⟩
  induction l generalizing P with
  | nil => simp [quad,ev]
  | cons z l ih =>
    obtain ⟨a,t⟩ := z
    have ha := hp.pos [(a,1)]
    simp [quad,ev] at ha
    by_cases hz : P a a = 0
    · rw [cons _ _ _ (sym P hp)]
      have e : ev l (fun y => P a y * Q a y) = 0 := by
        simp [hp.zero_row hz,ev_zero]
      simpa only [e,hz,Int.zero_mul,Int.mul_zero,Int.zero_add] using ih hp
    have hpos : 0 < P a a := by omega
    let R : Kernel α := fun x y => P a a * P x y + (-1) * (P a x * P a y)
    have hr : PSD R := hp.pivot a hpos
    have he : quad ((a,t)::l) (fun x y => R x y * Q x y) =
        quad l (fun x y => R x y * Q x y) := by
      rw [cons _ _ _ (sym R hr)]
      have er (y : α) : R a y = 0 := by unfold R; grind
      simp [er,ev_zero]
    have h := ih hr
    rw [← he] at h
    have hsum := Int.add_nonneg h ((hq.shifted (P a)).pos ((a,t)::l))
    apply Int.nonneg_of_mul_nonneg_right _ hpos
    rw [← scale]
    have eq : (fun x y => P a a * (P x y * Q x y)) =
        (fun x y => 1 * (R x y * Q x y) + 1 * (P a x * P a y * Q x y)) := by
      funext x y; unfold R; grind
    rw [eq,combine]
    simpa using hsum

def tensor (P : Kernel α) (Q : Kernel β) : Kernel (α × β) :=
  fun x y => P x.1 y.1 * Q x.2 y.2

theorem PSD.tensor_pos {R : Kernel β} (hp : PSD P) (hr : PSD R) : PSD (tensor P R) :=
  (hp.reindex Prod.fst).schur (hr.reindex Prod.snd)


/-- For a pair law P with diagonal D these are the two quadratic form
bounds -r/s ≤ eigenvalue ≤ 1 after normalization by the marginal. -/
structure Bounds (r s : Int) (D P : Kernel α) : Prop where
  lower : PSD (fun x y => s*P x y + r*D x y)
  upper : PSD (fun x y => D x y - P x y)

variable {D : Kernel α} {E R : Kernel β} {r s : Int}

/-- No accumulation of the lower spectral error across coordinates. -/
theorem Bounds.product (a : Bounds r s D P) (b : Bounds r s E R)
    (hr : 0 ≤ r) (hs : 0 < s) (hrs : r ≤ s) :
    Bounds r s (tensor D E) (tensor P R) := by
  have t := a.upper.tensor_pos b.upper
  constructor
  · have h := (a.lower.tensor_pos b.lower).mix t (show 0 ≤ (1 : Int) by decide)
      (Int.mul_nonneg hr (Int.le_of_lt hs))
    apply PSD.cancel (u := s+r) _ (by omega)
    apply h.congr
    intro x y
    unfold tensor
    grind
  · have h := ((a.lower.tensor_pos b.upper).mix (a.upper.tensor_pos b.lower)
      (show 0 ≤ (1 : Int) by decide) (show 0 ≤ (1 : Int) by decide)).mix t
      (show 0 ≤ (1 : Int) by decide) (show 0 ≤ s-r by omega)
    apply PSD.cancel (u := s+r) _ (by omega)
    apply h.congr
    intro x y
    unfold tensor
    grind

theorem Bounds.mixture (a : Bounds r s D P) {F : Kernel α} (b : Bounds r s F Q)
    {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Bounds r s (fun x y => u*D x y + v*F x y) (fun x y => u*P x y + v*Q x y) := by
  constructor
  · have h := a.lower.mix b.lower hu hv
    apply h.congr
    intro x y
    grind
  · have h := a.upper.mix b.upper hu hv
    apply h.congr
    intro x y
    grind


/-- If a pair test is multiplied on each side by a factor f, its new
diagonal H need only dominate the old f²-weighted diagonal up to a
factor c. The lower spectral error then increases by at most c. -/
theorem Bounds.tilt (a : Bounds r s D P) (f : α → Int) (H : Kernel α) {c : Int}
    (hr : 0 ≤ r) (dom : PSD (fun x y => c*H x y - f x*f y*D x y))
    (upper : PSD (fun x y => H x y - f x*f y*P x y)) :
    Bounds (c*r) s H (fun x y => f x*f y*P x y) := by
  refine ⟨?_,upper⟩
  apply ((a.lower.shifted f).mix dom (show 0 ≤ (1 : Int) by decide) hr).congr
  intro x y
  grind

def bil (l m : Vec α) (P : Kernel α) := ev l fun x => ev m (P x)

theorem bil_swap (l m : Vec α) (h : ∀ x y, P x y = P y x) : bil l m P = bil m l P := by
  induction l with
  | nil => simp [bil,ev]
           simpa [ev] using (ev_zero m).symm
  | cons z l ih =>
    have step (x : α) : ev (z::l) (P x) = z.2*P z.1 x + ev l (P x) := by
      simp [ev,h x z.1]
    have he (f : α → Int) : ev (z::l) f = z.2*f z.1 + ev l f := by simp [ev]
    unfold bil at ih ⊢
    rw [he,ih]
    simp only [step]
    simpa using (linear m z.2 1 (P z.1) (fun x => ev l (P x))).symm

theorem quad_append (l m : Vec α) (h : ∀ x y, P x y = P y x) :
    quad (l++m) P = quad l P + 2*bil l m P + quad m P := by
  have he (f : α → Int) : ev (l++m) f = ev l f + ev m f := by simp [ev]
  have add (l : Vec α) (f g : α → Int) : ev l (fun x => f x + g x) = ev l f + ev l g := by
    simpa using linear l 1 1 f g
  have hh := bil_swap l m h
  unfold bil at hh ⊢
  simp only [quad,he,add]
  omega

theorem PSD.cauchy (hp : PSD P) (l m : Vec α) (hl : 0 < quad l P) :
    bil l m P ^ 2 ≤ quad l P * quad m P := by
  have h := hp.pos (shift l (fun _ => -bil l m P) ++ shift m (fun _ => quad l P))
  rw [quad_append _ _ hp.sym,shift_quad,shift_quad,scale,scale] at h
  have he (u v : Int) : bil (shift l (fun _ => u)) (shift m (fun _ => v)) P = u*v*bil l m P := by
    simp only [bil,shift_ev,smul,Int.mul_assoc]
    rw [Int.mul_left_comm]
  rw [he] at h
  apply Int.le_of_mul_le_mul_left _ hl
  grind

/-- Centered second moment bound. The vectors m and f represent
the constant test and a test function, with a common reference measure.
Only their total and first marginal identities are needed. -/
theorem Bounds.mean (a : Bounds r s D P) (m f : Vec α) (hr : 0 ≤ r) (hs : 0 < s)
    (hm : 0 < quad m P) (mass : quad m D = quad m P)
    (marg : bil m f D = bil m f P) :
    (s+r)*bil m f P ^ 2 ≤ quad m P * (s*quad f P + r*quad f D) := by
  have h := a.lower.cauchy m f (by
    rw [combine,mass,← Int.add_mul]
    exact Int.mul_pos (by omega) hm)
  rw [combine,combine,mass] at h
  have he : bil m f (fun x y => s*P x y + r*D x y) = (s+r)*bil m f P := by
    unfold bil at marg ⊢
    simp only [linear,marg,Int.add_mul]
  rw [he] at h
  apply Int.le_of_mul_le_mul_left _ (show 0 < s+r by omega)
  grind

private theorem fourth_aux (M A B C U V K : Int) (hr : 0 ≤ r) (hs : 0 < s)
    (hm : 0 < M) (hu : U ≤ M*K^2) (hv : V ≤ M*K^4) (ha : A^2 ≤ M^2*K^2)
    (h1 : (s+r)*A^2 ≤ M*(s*B+r*U)) (h2 : (s+r)*B^2 ≤ M*(s*C+r*V)) :
    s*A^4 ≤ s*M^3*C + 3*r*M^4*K^4 := by
  have hmr := Int.mul_nonneg (Int.le_of_lt hm) hr
  have he (x : Int) := Int.mul_nonneg hr (Int.sq_nonneg x)
  have h1' : s*A^2 ≤ M*s*B+r*M^2*K^2 := by
    have := Int.mul_le_mul_of_nonneg_left hu hmr
    have := he A
    grind
  have h2' : s*B^2 ≤ M*s*C+r*M^2*K^4 := by
    have := Int.mul_le_mul_of_nonneg_left hv hmr
    have := he B
    grind
  have ht := Int.mul_le_mul_of_nonneg_left h1' (Int.sq_nonneg A)
  have hu' := Int.mul_le_mul_of_nonneg_left h2' (Int.sq_nonneg M)
  have hv' := Int.mul_le_mul_of_nonneg_left ha (Int.mul_nonneg hr
    (Int.mul_nonneg (Int.sq_nonneg M) (Int.sq_nonneg K)))
  have hw := Int.mul_nonneg (Int.le_of_lt hs) (Int.sq_nonneg (A^2-M*B))
  grind

/-- Apply the pair estimate twice. With common total M, test f bounded
by K and pair test g=f⊗f, this gives E[abcd] ≥ E[a]⁴ - 3(r/s)K⁴.
The two applications may use different alphabets and index orders. -/
theorem Bounds.fourth (a : Bounds r s D P) (b : Bounds r s E R)
    (m f : Vec α) (n g : Vec β) (K : Int) (hr : 0 ≤ r) (hs : 0 < s)
    (hm : 0 < quad m P) (md : quad m D = quad m P) (me : quad n E = quad n R)
    (mm : quad n R = quad m P)
    (p : bil m f D = bil m f P) (q : bil n g E = bil n g R)
    (pq : bil n g R = quad f P)
    (hu : quad f D ≤ quad m P*K^2) (hv : quad g E ≤ quad m P*K^4)
    (ha : bil m f P ^ 2 ≤ quad m P ^ 2*K^2) :
    s*bil m f P ^ 4 ≤ s*quad m P ^ 3*quad g R + 3*r*quad m P ^ 4*K^4 := by
  have h := b.mean n g hr hs (mm ▸ hm) me q
  rw [pq,mm] at h
  exact fourth_aux _ _ _ _ _ _ _ hr hs hm hu hv ha (a.mean m f hr hs hm md p) h

end Erdos1206.Tensor
