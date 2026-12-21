/-!
Elementary polynomial calculus on the integers, without external libraries.
Degree bounds use expansion around an arbitrary integer centre. We only
need one derivative, its product rule, and a count of zeros with orders.
-/
namespace Erdos1206.Polynomial

abbrev Fn := Int → Int

/-- Polynomials of degree at most n (including zero). -/
def Deg : Nat → Fn → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ p, ∃ g, Deg n g ∧ ∀ x, f x = f p + (x-p)*g x

def Poly (f : Fn) := ∃ n, Deg n f
def Nonzero (f : Fn) := ∃ x, f x ≠ 0

variable {f g : Fn} {m n r s : Nat} {p a b : Int}

theorem Deg.poly (h : Deg n f) : Poly f := ⟨_,h⟩

theorem const (a : Int) (n : Nat) : Deg n (fun _ => a) := by
  induction n generalizing a with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun _ => ⟨_,ih 0,by simp⟩

theorem linear (p : Int) : Deg 1 (fun x => x-p) :=
  fun _ => ⟨_,const 1 0,by intro; grind⟩

theorem Deg.up (h : Deg n f) : Deg (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro p
    refine ⟨_,const 0 0,fun x => ?_⟩
    simpa using (show f x = f p from h x p)
  | succ n ih =>
    intro p
    obtain ⟨g,hg,e⟩ := h p
    exact ⟨g,ih hg,e⟩

theorem Deg.add (h : Deg n f) (k : Deg n g) : Deg n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x y => by have := h x y; have := k x y; grind
  | succ n ih =>
    intro p
    obtain ⟨u,hu,eu⟩ := h p
    obtain ⟨v,hv,ev⟩ := k p
    refine ⟨_,ih hu hv,fun x => ?_⟩
    dsimp only
    rw [eu x,ev x]
    grind

theorem Deg.mul (h : Deg n f) (k : Deg m g) : Deg (n+m) (fun x => f x * g x) := by
  induction n generalizing f m g with
  | zero =>
    rw [Nat.zero_add]
    induction m generalizing g with
    | zero => exact fun x y => by have := h x y; have := k x y; grind
    | succ m ih =>
      intro p
      obtain ⟨v,hv,ev⟩ := k p
      refine ⟨_,ih hv,fun x => ?_⟩
      dsimp only
      rw [ev x,show f x = f p from h x p]
      grind
  | succ n ih =>
    rw [Nat.succ_add]
    intro p
    obtain ⟨u,hu,eu⟩ := h p
    have hc : Deg n (fun x => f p) := const _ _
    cases m with
    | zero =>
      refine ⟨_,ih hu k, fun x => ?_⟩
      dsimp only
      rw [eu x,show g x = g p from k x p]
      grind
    | succ m =>
      obtain ⟨v,hv,ev⟩ := k p
      refine ⟨_,(ih hu k).add (ih hc hv).up, fun x => ?_⟩
      have := eu x
      have := ev x
      grind

theorem Deg.neg (h : Deg n f) : Deg n (fun x => -f x) := by
  simpa using h.mul (const (-1) 0)

theorem Deg.sub (h : Deg n f) (k : Deg n g) : Deg n (fun x => f x - g x) := by
  simpa only [Int.sub_eq_add_neg] using h.add k.neg

theorem Poly.mul (h : Poly f) (k : Poly g) : Poly (fun x => f x*g x) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.mul k).poly

theorem Poly.add (h : Poly f) (k : Poly g) : Poly (fun x => f x+g x) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,k⟩ := k
  have lift {f : Fn} {i j : Nat} (h : Deg i f) (hle : i ≤ j) : Deg j f := by
    induction j with
    | zero => rwa [show i = 0 by omega] at h
    | succ j ih =>
      by_cases he : i = j+1
      · rwa [he] at h
      exact (ih (by omega)).up
  exact ((lift h (Nat.le_max_left n m)).add (lift k (Nat.le_max_right n m))).poly

theorem Poly.neg (h : Poly f) : Poly (fun x => -f x) := by
  obtain ⟨_,h⟩ := h
  exact h.neg.poly

theorem Poly.sub (h : Poly f) (k : Poly g) : Poly (fun x => f x-g x) := by
  simpa only [Int.sub_eq_add_neg] using h.add k.neg

theorem Poly.pow (h : Poly f) (n : Nat) : Poly (fun x => (f x)^n) := by
  induction n with
  | zero => simpa using (const 1 0).poly
  | succ n ih => simpa only [Int.pow_succ] using ih.mul h

theorem Poly.expand (h : Poly f) (p : Int) :
    ∃ g, Poly g ∧ ∀ x, f x = f p + (x-p)*g x := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨g,hg,e⟩ := hf.up p
  exact ⟨g,hg.poly,e⟩

-- A polynomial that vanishes away from p also vanishes at p.
private theorem puncture (h : Poly f) (hz : ∀ x, x ≠ p → f x = 0) : f p = 0 := by
  obtain ⟨g,_,e⟩ := h.expand p
  let d : Int := (f p).natAbs + 1
  have h1 := e (p+d)
  rw [hz (p+d) (by unfold d; omega)] at h1
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := d)
  · exact ⟨-g (p+d),by grind⟩
  · unfold d
    omega

theorem agree (h : Poly f) (k : Poly g) (e : ∀ x, x ≠ p → f x = g x) : f = g := by
  funext x
  by_cases hx : x = p
  · subst x
    exact Int.sub_eq_zero.mp (puncture (p := p) (f := fun x => f x-g x) (h.sub k) fun t ht => Int.sub_eq_zero.mpr (e t ht))
  exact e x hx

/-- The coefficient of the linear term in the expansion about p. -/
noncomputable def D (f : Fn) (p : Int) : Int :=
  open Classical in
  if h : Poly f then (Classical.choose (h.expand p)) p else 0

theorem derivative (h : Poly f) (k : Poly g)
    (e : ∀ x, f x = f p + (x-p)*g x) : D f p = g p := by
  rw [D,dite_eq_left h]
  obtain ⟨hu,eu⟩ := Classical.choose_spec (h.expand p)
  have he := agree (p := p) hu k (fun x hx =>
    Int.eq_of_mul_eq_mul_left (show x-p ≠ 0 by omega) (by
      have := eu x
      have := e x
      omega))
  rw [he]

theorem Poly.rule (h : Poly f) (p : Int) :
    ∃ u, Poly u ∧ (∀ x, f x = f p + (x-p)*u x) ∧ D f p = u p := by
  obtain ⟨u,hu,e⟩ := h.expand p
  exact ⟨u,hu,e,derivative h hu e⟩

theorem D_add (h : Poly f) (k : Poly g) (p : Int) :
    D (fun x => f x+g x) p = D f p+D g p := by
  obtain ⟨u,hu,eu,du⟩ := h.rule p
  obtain ⟨v,hv,ev,dv⟩ := k.rule p
  rw [derivative (h.add k) (hu.add hv),du,dv]
  intro x
  rw [eu x,ev x]
  grind

theorem D_mul (h : Poly f) (k : Poly g) (p : Int) :
    D (fun x => f x*g x) p = D f p*g p+f p*D g p := by
  obtain ⟨u,hu,eu,du⟩ := h.rule p
  obtain ⟨v,hv,ev,dv⟩ := k.rule p
  rw [derivative (h.mul k) ((hu.mul k).add ((const (f p) 0).poly.mul hv)),du,dv]
  intro x
  have := eu x
  have := ev x
  grind

theorem D_const (a p : Int) : D (fun _ => a) p = 0 :=
  derivative (const a 0).poly (const 0 0).poly (by simp)

theorem D_linear (a p : Int) : D (fun x => x-a) p = 1 :=
  derivative (linear a).poly (const 1 0).poly (by intro; omega)

theorem Deg.diff (h : Deg n f) : Deg (n-1) (D f) := by
  induction n generalizing f with
  | zero =>
    have he : f = (fun _ => f 0) := funext fun x => h x 0
    rw [he,show D (fun _ => f 0) = (fun _ => 0) from funext (D_const _)]
    exact const 0 _
  | succ n ih =>
    obtain ⟨g,hg,e⟩ := h 0
    have he : D f = fun x => g x+(x-0)*D g x := by
      conv => lhs; rw [show f = _ from funext e]
      funext x
      rw [D_add (const _ 0).poly ((linear 0).poly.mul hg.poly),D_const,
        D_mul (linear 0).poly hg.poly,D_linear]
      simp
    rw [he,Nat.succ_sub_one]
    cases n with
    | zero =>
      have : D g = fun _ => 0 := by
        rw [show g = (fun _ => g 0) from funext fun x => hg x 0]
        exact funext (D_const _)
      simpa only [this,Int.mul_zero,Int.add_zero] using hg
    | succ n =>
      have hd := (linear 0).mul (ih hg)
      rw [Nat.succ_sub_one,Nat.one_add] at hd
      exact hg.add hd

theorem Poly.diff (h : Poly f) : Poly (D f) := by
  obtain ⟨_,h⟩ := h
  exact h.diff.poly

/-- After taking out (x-p)^r the quotient is polynomial with value a at p.
The case a = 0 is useful for lower bounds on the order. -/
def Lead (p : Int) (r : Nat) (a : Int) (f : Fn) :=
  ∃ g, Poly g ∧ g p = a ∧ ∀ x, f x = (x-p)^r*g x

theorem Poly.base (h : Poly f) (p : Int) : Lead p 0 (f p) f :=
  ⟨f,h,rfl,by simp⟩

theorem Lead.poly (h : Lead p r a f) : Poly f := by
  obtain ⟨u,hu,_,e⟩ := h
  rw [funext e]
  exact ((linear p).poly.pow r).mul hu

theorem Lead.zero (h : Lead p r a f) (hr : 0 < r) : f p = 0 := by
  obtain ⟨u,_,_,e⟩ := h
  rw [e p,Int.sub_self,Int.zero_pow (by omega),Int.zero_mul]

theorem Lead.add (h : Lead p r a f) (k : Lead p r b g) :
    Lead p r (a+b) (fun x => f x + g x) := by
  obtain ⟨u,hu,rfl,e⟩ := h
  obtain ⟨v,hv,rfl,t⟩ := k
  exact ⟨_,hu.add hv,rfl,fun x => by dsimp only; rw [e x,t x,Int.mul_add]⟩

theorem Lead.neg (h : Lead p r a f) : Lead p r (-a) (fun x => -f x) := by
  obtain ⟨u,hu,rfl,e⟩ := h
  exact ⟨_,hu.neg,rfl,fun x => by dsimp only; rw [e x,Int.mul_neg]⟩

theorem Lead.sub (h : Lead p r a f) (k : Lead p r b g) :
    Lead p r (a-b) (fun x => f x - g x) := by
  simpa only [Int.sub_eq_add_neg] using h.add k.neg

theorem Lead.mul (h : Lead p r a f) (k : Lead p s b g) :
    Lead p (r+s) (a*b) (fun x => f x*g x) := by
  obtain ⟨u,hu,rfl,e⟩ := h
  obtain ⟨v,hv,rfl,t⟩ := k
  refine ⟨_,hu.mul hv,rfl,fun x => ?_⟩
  dsimp only
  rw [e x,t x,Int.pow_add]
  grind

theorem Lead.cube (h : Lead p r a f) : Lead p (3*r) (a^3) (fun x => (f x)^3) := by
  have he (z : Int) : z^3 = z*z*z := by grind
  simpa only [he,show r+r+r = 3*r by omega] using (h.mul h).mul h

theorem Lead.lower (h : Lead p r a f) (hs : s ≤ r) : ∃ c, Lead p s c f := by
  obtain ⟨g,hg,rfl,e⟩ := h
  refine ⟨_,_,((linear p).poly.pow (r-s)).mul hg,rfl,fun x => ?_⟩
  rw [e x,← Int.mul_assoc,← Int.pow_add,Nat.add_sub_cancel' hs]

theorem Lead.bound (h : Lead p r a f) (ha : a ≠ 0) (k : Lead p s b f) : s ≤ r := by
  apply Nat.le_of_not_gt
  intro hl
  obtain ⟨g,hg,rfl,e⟩ := h
  obtain ⟨u,hu,_,t⟩ := k
  have he := agree (p := p) hg (((linear p).poly.pow (s-r)).mul hu) (by
    intro x hx
    apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (show x-p ≠ 0 by omega) (m := r))
    rw [← e,t x,← Int.mul_assoc,← Int.pow_add,Nat.add_sub_cancel' (by omega)])
  apply ha
  rw [he]
  simp [Int.zero_pow (show s-r ≠ 0 by omega)]

theorem Lead.nonzero (h : Lead p r a f) (ha : a ≠ 0) : Nonzero f := by
  apply Classical.byContradiction
  intro he
  have hz : Lead p (r+1) 0 f := by
    refine ⟨_,(const 0 0).poly,rfl,fun x => ?_⟩
    rw [Int.mul_zero]
    exact Classical.byContradiction fun hn => he ⟨x,hn⟩
  exact Nat.not_succ_le_self _ (h.bound ha hz)

/-- Euler differentiation keeps the power at a root and multiplies its
leading coefficient by that power. -/
theorem Lead.euler (h : Lead p r a f) :
    Lead p r (r*a) (fun x => (x-p)*D f x) := by
  obtain ⟨g,hg,rfl,e⟩ := h
  rw [funext e]
  clear e
  induction r with
  | zero =>
    simp only [Int.pow_zero,Int.one_mul,Int.natCast_zero,Int.zero_mul]
    simpa using (((linear p).poly.mul hg.diff).base p)
  | succ r ih =>
    let F (x : Int) := (x-p)^r*g x
    have hF : Poly F := ((linear p).poly.pow r).mul hg
    have h2 : Lead p r (g p) F := ⟨g,hg,rfl,fun _ => rfl⟩
    have h3 : Lead p 1 1 (fun x => x-p) := ⟨_,(const 1 0).poly,rfl,by intro; grind⟩
    have hu := (ih.add h2).mul h3
    have he : (fun x => (x-p)^(r+1)*g x) = fun x => F x*(x-p) := by
      funext x
      rw [Int.pow_succ]
      unfold F
      grind
    rw [he,Int.natCast_succ]
    have eq : (fun x => (x-p)*D (fun z => F z*(z-p)) x) =
        fun x => ((x-p)*D F x + F x)*(x-p) := by
      funext x
      rw [D_mul hF (linear p).poly,D_linear]
      grind
    rw [eq,Int.add_mul,Int.one_mul]
    simpa only [Int.mul_one] using hu

/-- Factor the largest power at one integer root. -/
theorem Deg.factor (h : Deg n f) (hn : Nonzero f) (p : Int) :
    ∃ r g, r ≤ n ∧ Deg (n-r) g ∧ g p ≠ 0 ∧ ∀ x, f x = (x-p)^r*g x := by
  induction n generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨0,f,by omega,h,fun he => hx ((h x p).trans he),by simp⟩
  | succ n ih =>
    by_cases he : f p = 0
    · obtain ⟨g,hg,e⟩ := h p
      have hn' : Nonzero g := by
        obtain ⟨x,hx⟩ := hn
        exact ⟨x,fun hz => hx (by rw [e x,he,hz]; simp)⟩
      obtain ⟨r,u,hr,hu,hp,t⟩ := ih hg hn'
      refine ⟨r+1,u,by omega,by simpa using hu,hp,fun x => ?_⟩
      rw [e x,t x,he,Int.pow_succ]
      grind
    · exact ⟨0,f,by omega,h,he,by simp⟩

theorem Deg.order (h : Deg n f) (hn : Nonzero f) (p : Int) :
    ∃ r a, a ≠ 0 ∧ Lead p r a f := by
  obtain ⟨r,g,_,hg,hp,e⟩ := h.factor hn p
  exact ⟨r,g p,hp,g,hg.poly,rfl,e⟩

/-- The sum of orders on any list of distinct centres is at most the degree. -/
theorem Deg.roots (h : Deg n f) (hn : Nonzero f) (l : List Int) (hd : l.Nodup)
    (w : Int → Nat) (hw : ∀ p ∈ l, ∃ a, Lead p (w p) a f) :
    (l.map w).sum ≤ n := by
  induction l generalizing f n with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨r,g,hr,hg,hp',e⟩ := h.factor hn p
    have h0 : Lead p r (g p) f := ⟨g,hg.poly,rfl,e⟩
    obtain ⟨a,ha⟩ := hw p (.head _)
    have hle := h0.bound hp' ha
    have h1 : (l.map w).sum ≤ n-r := by
      apply ih hg ⟨p,hp'⟩ hd
      intro q hq
      have hne : q-p ≠ 0 := by
        have : q ≠ p := fun he => hp (he ▸ hq)
        omega
      obtain ⟨s,b,hb,hs⟩ := hg.order ⟨p,hp'⟩ q
      have ht : Lead q s ((q-p)^r*b) f := by
        rw [funext e]
        simpa only [Nat.zero_add] using ((((linear p).poly.pow r).base q).mul hs)
      obtain ⟨_,hql⟩ := hw q (List.mem_cons_of_mem _ hq)
      exact hs.lower (ht.bound (Int.mul_ne_zero (Int.pow_ne_zero hne) hb) hql)
    rw [List.map_cons,List.sum_cons]
    omega

end Erdos1206.Polynomial
