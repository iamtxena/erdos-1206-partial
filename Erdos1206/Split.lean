import Erdos1206.Wronskian

/-!
A restriction on parametrising the Fermat cubic by products of linear forms.
Use signed coordinates f,g,h,k so the equation has four plus signs.
Count roots where exactly two coordinates vanish. The multiplicities of
the two zeros can be different, and the pair can change from root to root.
-/
namespace Erdos1206.Split
open Polynomial

variable {f g h k : Fn} {p a b : Int} {r s n : Nat}

private theorem opposite (x y : Int) (h : x^3+y^3 = 0) : x+y = 0 := by
  have ht : (x+y)*(x^2-x*y+y^2) = 0 := by grind
  have nn (t : Int) : 0 ≤ t^2 := by
    rw [Int.pow_succ,Int.pow_one]
    rcases Int.le_total 0 t with hh|hh
    · exact Int.mul_nonneg hh hh
    · exact Int.mul_nonneg_of_nonpos_of_nonpos hh hh
  rcases Int.mul_eq_zero.mp ht with h|h
  · exact h
  have h1 := nn (x+y)
  have h2 := nn (x-y)
  have h3 : (x+y)^2+3*(x-y)^2 = 0 := by grind
  have : (x+y)^2 = 0 := by omega
  rw [Int.pow_succ,Int.pow_one] at this
  exact (Int.mul_eq_zero.mp this).elim id id

def Cubic (f g h k : Fn) := ∀ x, (f x)^3+(g x)^3+(h x)^3+(k x)^3 = 0

def Plane (f g h k : Fn) : Fn := fun x => f x+g x+h x+k x

private def cube (f : Fn) : Fn := fun x => (f x)^3
private noncomputable def wr (f g h : Fn) := W (cube f) (cube g) (cube h)

/-- Orders r and s of the first two coordinates. -/
def PairAt (p : Int) (r s : Nat) (f g h k : Fn) :=
  0 < r ∧ 0 < s ∧ (∃ a, a ≠ 0 ∧ Lead p r a f) ∧ (∃ b, b ≠ 0 ∧ Lead p s b g) ∧
  h p ≠ 0 ∧ k p ≠ 0

/-- All six choices of the two vanishing coordinates. The order within
each pair is cyclic, with r and s corresponding to the first two arguments. -/
def Paired (p : Int) (r s : Nat) (f g h k : Fn) :=
  PairAt p r s f g h k ∨ PairAt p r s g h f k ∨ PairAt p r s h f g k ∨
  PairAt p r s f k g h ∨ PairAt p r s g k h f ∨ PairAt p r s h k f g

-- If f and g vanish, then (h+k)(h²-hk+k²) vanishes to high order.
-- Its second factor is nonzero at p.
private theorem plane_lead (hp : PairAt p r s f g h k) (hh : Poly h) (hk : Poly k)
    (e : Cubic f g h k) : ∃ c, Lead p (min r s) c (Plane f g h k) := by
  obtain ⟨hr,hs,⟨a,_,ha⟩,⟨b,_,hb⟩,hc,_⟩ := hp
  let Q : Fn := fun x => (h x)^2 - h x*k x + (k x)^2
  have hq : Poly Q := ((hh.pow 2).sub (hh.mul hk)).add (hk.pow 2)
  have h0 := e p
  rw [ha.zero hr,hb.zero hs] at h0
  have he := opposite (h p) (k p) (by grind)
  have hqp : Q p ≠ 0 := by
    rw [show Q p = 3*(h p*h p) by unfold Q; grind]
    exact Int.mul_ne_zero (by decide) (Int.mul_ne_zero hc hc)
  let H := Plane f g h k
  have hH : Poly H := ((ha.poly.add hb.poly).add hh).add hk
  obtain ⟨u,hu⟩ := ha.lower (Nat.min_le_left r s)
  obtain ⟨v,hv⟩ := hb.lower (Nat.min_le_right r s)
  have low : ∃ c, Lead p (min r s) c (fun x => H x*Q x) := by
    have eq : (fun x => H x*Q x) = fun x =>
        (f x+g x)*Q x - ((f x)^3+(g x)^3) := by
      funext x
      have := e x
      unfold H Q Plane
      grind
    rw [eq]
    obtain ⟨_,hu'⟩ := hu.cube.lower (show min r s ≤ 3*min r s by omega)
    obtain ⟨_,hv'⟩ := hv.cube.lower (show min r s ≤ 3*min r s by omega)
    exact ⟨_,((hu.add hv).mul (hq.base p)).sub (hu'.add hv')⟩
  by_cases hn : Nonzero H
  · obtain ⟨d,hd⟩ := hH
    obtain ⟨t,c,hc',ht⟩ := hd.order hn p
    obtain ⟨_,hl⟩ := low
    exact ht.lower ((ht.mul (hq.base p)).bound (Int.mul_ne_zero hc' hqp) hl)
  · refine ⟨0,_,(const 0 0).poly,rfl,fun x => ?_⟩
    rw [Int.mul_zero]
    exact Classical.byContradiction fun hz => hn ⟨x,hz⟩

private def Estimate (p : Int) (r s : Nat) (H V : Fn) :=
  0 < r ∧ 0 < s ∧ (∃ c, Lead p (min r s) c H) ∧
    ∃ c, Lead p (3*(r+s)) c (fun x => (x-p)^3 * V x) ∧ (r ≠ s → c ≠ 0)

private theorem local_bound (hp : PairAt p r s f g h k) (hh : Poly h) (hk : Poly k)
    (e : Cubic f g h k) : Estimate p r s (Plane f g h k) (wr f g h) := by
  have hl := plane_lead hp hh hk e
  obtain ⟨hr,hs,⟨a,ha,fa⟩,⟨b,hb,gb⟩,hc,_⟩ := hp
  have ht := wr_lead fa.cube gb.cube (hh.pow 3)
  rw [← Nat.mul_add] at ht
  refine ⟨hr,hs,hl,_,ht,fun hne => ?_⟩
  exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
    (Int.mul_ne_zero (Int.mul_ne_zero (by omega) (by omega)) (by omega))
    (Int.pow_ne_zero ha)) (Int.pow_ne_zero hb)) (Int.pow_ne_zero hc)


private theorem Cubic.rotate (e : Cubic f g h k) : Cubic g h f k := by
  intro x
  have := e x
  omega

private theorem wr_rot (f g h : Fn) : wr g h f = wr f g h := wr_rotate _ _ _

private theorem plane_rot (f g h k : Fn) : Plane g h f k = Plane f g h k := by
  funext x
  unfold Plane
  omega

private theorem fourth (hf : Poly f) (hg : Poly g) (hh : Poly h) (hk : Poly k)
    (hp : PairAt p r s f k g h) (e : Cubic f g h k) :
    Estimate p r s (Plane f g h k) (wr f g h) := by
  have hu : Cubic f k g h := by intro x; have := e x; omega
  have ht := local_bound hp hg hh hu
  have he : wr f k g = wr f g h := by
    have hw : wr f g k = fun x => -wr f g h x :=
      wr_replace (hf.pow 3) (hg.pow 3) (hh.pow 3) (hk.pow 3) e
    rw [wr_rot g f k]
    have hs : wr g f k = fun x => -wr f g k x := wr_swap _ _ _
    rw [hs,hw]
    simp
  rw [he,show Plane f k g h = Plane f g h k by funext x; unfold Plane; omega] at ht
  exact ht

private theorem all_pairs (hf : Poly f) (hg : Poly g) (hh : Poly h) (hk : Poly k)
    (hp : Paired p r s f g h k) (e : Cubic f g h k) :
    Estimate p r s (Plane f g h k) (wr f g h) := by
  rcases hp with hp|hp|hp|hp|hp|hp
  · exact local_bound hp hh hk e
  · rw [← plane_rot f g h,← wr_rot f g h]
    exact local_bound hp hf hk e.rotate
  · rw [← plane_rot f g h,← wr_rot f g h,← plane_rot g h f,← wr_rot g h f]
    exact local_bound hp hg hk e.rotate.rotate
  · exact fourth hf hg hh hk hp e
  · rw [← plane_rot f g h,← wr_rot f g h]
    exact fourth hg hh hf hk hp e.rotate
  · rw [← plane_rot f g h,← wr_rot f g h,← plane_rot g h f,← wr_rot g h f]
    exact fourth hh hf hg hk hp e.rotate.rotate

private theorem degree_cube (hf : Deg n f) : Deg (3*n) (cube f) := by
  have he (z : Int) : z^3 = z*z*z := by grind
  unfold cube
  simpa only [he,show n+n+n = 3*n by omega] using (hf.mul hf).mul hf

private theorem estimates {H V : Fn} (hH : Deg n H) (hV : Deg (9*n-3) V)
    (hn : 0 < n) (hne : Nonzero H) (l : List Int) (hd : l.Nodup)
    (r s : Int → Nat) (he : ∀ p ∈ l, Estimate p (r p) (s p) H V) :
    (l.map fun p => r p+s p).sum < 4*n := by
  have hm := hH.roots hne l hd (fun p => min (r p) (s p)) (fun p hp => (he p hp).2.2.1)
  by_cases hv : Nonzero V
  · have hlow (p : Int) (hp : p ∈ l) : ∃ c, Lead p (3*(r p+s p)-3) c V := by
      obtain ⟨_,hl,_⟩ := (he p hp).2.2.2
      obtain ⟨t,a,ha,ht⟩ := hV.order hv p
      have hlin : Lead p 1 1 (fun x => x-p) :=
        ⟨_,(const 1 0).poly,rfl,by intro; grind⟩
      have hle := (hlin.cube.mul ht).bound (Int.mul_ne_zero (by decide) ha) hl
      exact ht.lower (by omega)
    have hw := hV.roots hv l hd _ hlow
    have hu : 3*(l.map fun p => r p+s p).sum ≤
        (l.map fun p => 3*(r p+s p)-3).sum + 3*(l.map fun p => min (r p) (s p)).sum := by
      clear hm hw hlow hd
      induction l with
      | nil => simp
      | cons p l ih =>
        obtain ⟨hr,hs,_⟩ := he p (.head _)
        have := ih (fun q hq => he q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons,List.sum_cons]
        omega
    omega
  · have hu : (l.map fun p => r p+s p).sum = 2*(l.map fun p => min (r p) (s p)).sum := by
      clear hm hd
      induction l with
      | nil => simp
      | cons p l ih =>
        obtain ⟨c,hl,hc⟩ := (he p (.head _)).2.2.2
        have hsame : r p = s p := by
          apply Classical.byContradiction
          intro hne'
          obtain ⟨x,hx⟩ := hl.nonzero (hc hne')
          exact hv ⟨x,fun hz => hx (by dsimp only; rw [hz,Int.mul_zero])⟩
        have := ih (fun q hq => he q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons,List.sum_cons]
        omega
    omega

/-- On a nontrivial cubic identity of degree at most n, the combined
multiplicity of any list of distinct paired roots is strictly less than 4n.
In particular, four degree-n coordinates cannot split entirely into such
roots. This does not require the assumption that all roots are simple. -/
theorem paired_root_bound (hn : 0 < n) (hf : Deg n f) (hg : Deg n g)
    (hh : Deg n h) (hk : Deg n k) (e : Cubic f g h k) (hne : Nonzero (Plane f g h k))
    (l : List Int) (hd : l.Nodup) (r s : Int → Nat)
    (hp : ∀ p ∈ l, Paired p (r p) (s p) f g h k) :
    (l.map fun p => r p+s p).sum < 4*n := by
  have hV : Deg (9*n-3) (wr f g h) := by
    have ht := wr_degree (degree_cube hf) (degree_cube hg) (degree_cube hh) (by omega)
    rw [show 3*(3*n)-3 = 9*n-3 by omega] at ht
    exact ht
  exact estimates (((hf.add hg).add hh).add hk) hV hn hne l hd r s
    (fun p h => all_pairs hf.poly hg.poly hh.poly hk.poly (hp p h) e)

end Erdos1206.Split
