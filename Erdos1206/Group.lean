import Erdos1206.Representative

/-!
Structure of the colourings in the divisor-closed framework.

If equality of colours is preserved and reflected by dilation
(`Representative.Cancels`) and only `m` colours occur, then the colour
classes form a finite group under multiplication:

* `congr` : the colour of a product depends only on the colours of the factors;
* `period` : every `x > 0` has a power `x^e`, with `1 ≤ e ≤ m`, in the class of `1`;
* `inverse` : every class has an inverse class;
* `exponent` : `x^(m!)` is in the class of `1` for every `x > 0`.

On positive inputs, the quotient is therefore a finite abelian group of
order at most `m`. By the classification of finite abelian groups (a paper
step), the SAT encodings for `Z/4`, `(Z/2)^2` and `Z/5` cover the cases of
exactly four or exactly five attained colours. This argument uses global
cancellation. A colouring defined only on a prefix may fail to extend.
-/
namespace Erdos1206.Group
open Representative

variable {g : Nat → Nat} {m : Nat}

/-- Pigeonhole: among `f 0, …, f m` taking values `< m`, two coincide. -/
theorem pigeon (f : Nat → Nat) (m : Nat) (hf : ∀ i ≤ m, f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero => exact absurd (hf 0 (Nat.le_refl _)) (Nat.not_lt_zero _)
  | succ m ih =>
    by_cases hc : ∃ i, i ≤ m ∧ f i = f (m+1)
    · obtain ⟨i,hi,he⟩ := hc
      exact ⟨i,m+1,by omega,Nat.le_refl _,he⟩
    · have hc' : ∀ i, i ≤ m → f i ≠ f (m+1) := fun i hi he => hc ⟨i,hi,he⟩
      let f' (i : Nat) := if f i = m then f (m+1) else f i
      have hf' : ∀ i ≤ m, f' i < m := by
        intro i hi
        have h1 := hf i (by omega)
        have h2 := hf (m+1) (Nat.le_refl _)
        have h3 := hc' i hi
        unfold f'
        split <;> omega
      obtain ⟨i,j,hij,hj,he⟩ := ih f' hf'
      have h3 := hc' i (by omega)
      have h4 := hc' j hj
      refine ⟨i,j,hij,by omega,?_⟩
      unfold f' at he
      split at he <;> split at he <;> omega

theorem congr (hc : Cancels g) {x x' y y' : Nat} (hx : 0 < x) (hx' : 0 < x')
    (hy : 0 < y) (hy' : 0 < y') (h1 : g x = g x') (h2 : g y = g y') :
    g (x*y) = g (x'*y') := by
  have a : g (x*y) = g (x*y') := (hc x y y' hx hy hy').mpr h2
  have b : g (y'*x) = g (y'*x') := (hc y' x x' hy' hx hx').mpr h1
  rw [a,Nat.mul_comm x,b,Nat.mul_comm]

theorem period (hg : ∀ x, g x < m) (hc : Cancels g) {x : Nat} (hx : 0 < x) :
    ∃ e, 1 ≤ e ∧ e ≤ m ∧ g (x^e) = g 1 := by
  obtain ⟨i,j,hij,hj,he⟩ := pigeon (fun i => g (x^i)) m (fun i _ => hg _)
  refine ⟨j-i,by omega,by omega,?_⟩
  have hp : 0 < x^i := Nat.pow_pos hx
  have hq : 0 < x^(j-i) := Nat.pow_pos hx
  have := (hc (x^i) (x^(j-i)) 1 hp hq (by decide)).mp
  apply this
  rw [← Nat.pow_add,Nat.mul_one,show i + (j-i) = j by omega]
  exact he.symm

theorem inverse (hg : ∀ x, g x < m) (hc : Cancels g) {x : Nat} (hx : 0 < x) :
    ∃ y, 0 < y ∧ g (x*y) = g 1 := by
  obtain ⟨e,he,_,hp⟩ := period hg hc hx
  refine ⟨x^(e-1),Nat.pow_pos hx,?_⟩
  rw [← Nat.pow_succ',show (e-1).succ = e by omega]
  exact hp

/-- Powers of an element in the class of `1` stay in it. -/
theorem pow_one_class (hc : Cancels g) {y : Nat} (hy : 0 < y) (h : g y = g 1) :
    ∀ n, g (y^n) = g 1
  | 0 => by simp
  | n+1 => by
    rw [Nat.pow_succ]
    have := congr hc (Nat.pow_pos hy) (by decide : 0 < 1) hy (by decide : 0 < 1)
      (pow_one_class hc hy h n) h
    simpa using this

theorem pow_dvd_class (hc : Cancels g) {x e n : Nat} (hx : 0 < x)
    (he : g (x^e) = g 1) (hd : e ∣ n) : g (x^n) = g 1 := by
  obtain ⟨c,rfl⟩ := hd
  rw [Nat.pow_mul]
  exact pow_one_class hc (Nat.pow_pos hx) he c

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_succ (n : Nat) : fact (n+1) = (n+1) * fact n := rfl

theorem dvd_factorial {e : Nat} : ∀ {n}, 1 ≤ e → e ≤ n → e ∣ fact n
  | 0, h1, h2 => absurd h2 (by omega)
  | n+1, h1, h2 => by
    rw [fact_succ]
    by_cases h : e = n+1
    · rw [h]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_factorial h1 (by omega)) (Nat.dvd_mul_left _ _)

/-- Uniform exponent: `x^(m!)` always has the colour of `1`. -/
theorem exponent (hg : ∀ x, g x < m) (hc : Cancels g) {x : Nat} (hx : 0 < x) :
    g (x^(fact m)) = g 1 := by
  obtain ⟨e,h1,h2,hp⟩ := period hg hc hx
  exact pow_dvd_class hc hx hp (dvd_factorial h1 h2)

/-- Consequently any two `m!`-th powers share a colour. -/
theorem powers_monochromatic (hg : ∀ x, g x < m) (hc : Cancels g) {x y : Nat}
    (hx : 0 < x) (hy : 0 < y) :
    g (x^(fact m)) = g (y^(fact m)) :=
  (exponent hg hc hx).trans (exponent hg hc hy).symm

end Erdos1206.Group
