import Erdos1206.Polynomial

/-!
The Wronskian of three polynomials. Multiplying it by (x-p)^3 changes
ordinary derivatives to Euler derivatives. The determinant on leading
coefficients is then a Vandermonde determinant.
-/

namespace Erdos1206.Polynomial

variable {f g h k : Fn} {n r s : Nat} {p a b : Int}

noncomputable def W (f g h : Fn) : Fn := fun x =>
  f x*D g x*D (D h) x + D f x*D (D g) x*h x + D (D f) x*g x*D h x -
  f x*D (D g) x*D h x - D f x*g x*D (D h) x - D (D f) x*D g x*h x

theorem wr_degree (hf : Deg n f) (hg : Deg n g) (hh : Deg n h) (hn : 2 ≤ n) :
    Deg (3*n-3) (W f g h) := by
  have t1 := (hf.mul hg.diff).mul hh.diff.diff
  have t2 := (hf.diff.mul hg.diff.diff).mul hh
  have t3 := (hf.diff.diff.mul hg).mul hh.diff
  have t4 := (hf.mul hg.diff.diff).mul hh.diff
  have t5 := (hf.diff.mul hg).mul hh.diff.diff
  have t6 := (hf.diff.diff.mul hg.diff).mul hh
  rw [show n+(n-1)+(n-1-1) = 3*n-3 by omega] at t1
  rw [show n-1+(n-1-1)+n = 3*n-3 by omega] at t2
  rw [show n-1-1+n+(n-1) = 3*n-3 by omega] at t3
  rw [show n+(n-1-1)+(n-1) = 3*n-3 by omega] at t4
  rw [show n-1+n+(n-1-1) = 3*n-3 by omega] at t5
  rw [show n-1-1+(n-1)+n = 3*n-3 by omega] at t6
  exact (((((t1.add t2).add t3).sub t4).sub t5).sub t6)

private noncomputable def E (p : Int) (f : Fn) : Fn := fun x => (x-p)*D f x

private theorem E2 (hf : Poly f) (x p : Int) :
    E p (E p f) x = (x-p)*(D f x + (x-p)*D (D f) x) := by
  unfold E
  rw [D_mul (linear p).poly hf.diff,D_linear,Int.one_mul]

theorem wr_lead (hf : Lead p r a f) (hg : Lead p s b g) (hh : Poly h) :
    Lead p (r+s) ((r:Int)*s*((s:Int)-r)*a*b*h p) (fun x => (x-p)^3*W f g h x) := by
  have hu := hh.base p
  have t1 := (hf.mul hg.euler).mul hu.euler.euler
  have t2 := (hf.euler.mul hg.euler.euler).mul hu
  have t3 := (hf.euler.euler.mul hg).mul hu.euler
  have t4 := (hf.mul hg.euler.euler).mul hu.euler
  have t5 := (hf.euler.mul hg).mul hu.euler.euler
  have t6 := (hf.euler.euler.mul hg.euler).mul hu
  have ht := ((((t1.add t2).add t3).sub t4).sub t5).sub t6
  have he : (fun x => (x-p)^3*W f g h x) =
      fun x => f x*E p g x*E p (E p h) x + E p f x*E p (E p g) x*h x +
        E p (E p f) x*g x*E p h x - f x*E p (E p g) x*E p h x -
        E p f x*g x*E p (E p h) x - E p (E p f) x*E p g x*h x := by
    funext x
    rw [E2 hf.poly,E2 hg.poly,E2 hh]
    unfold W E
    grind
  rw [he]
  simp only [Int.natCast_zero,Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero,
    Int.sub_zero,Nat.add_zero] at ht
  rw [show (r:Int)*s*((s:Int)-r)*a*b*h p =
      (r*a)*(s*(s*b))*h p - (r*(r*a))*(s*b)*h p by grind]
  exact ht

theorem wr_swap (f g h : Fn) : W g f h = fun x => -W f g h x := by
  funext x
  unfold W
  grind

theorem wr_rotate (f g h : Fn) : W g h f = W f g h := by
  funext x
  unfold W
  grind

private theorem D_relation (hf : Poly f) (hg : Poly g) (hh : Poly h) (hk : Poly k)
    (e : ∀ x, f x + g x + h x + k x = 0) :
    ∀ x, D f x + D g x + D h x + D k x = 0 := by
  intro x
  have ht := congrArg (fun u => D u x) (show (fun y => f y+g y+h y+k y) = (fun _ => 0)
    from funext e)
  rwa [D_add ((hf.add hg).add hh) hk,D_add (hf.add hg) hh,D_add hf hg,D_const] at ht

theorem wr_replace (hf : Poly f) (hg : Poly g) (hh : Poly h) (hk : Poly k)
    (e : ∀ x, f x+g x+h x+k x = 0) :
    W f g k = fun x => -W f g h x := by
  have ed := D_relation hf hg hh hk e
  have edd := D_relation hf.diff hg.diff hh.diff hk.diff ed
  funext x
  have := e x
  have := ed x
  have := edd x
  unfold W
  grind

end Erdos1206.Polynomial
