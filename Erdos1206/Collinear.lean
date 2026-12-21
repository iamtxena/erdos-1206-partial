import Erdos1206.Fibre

/-!
Three representations of an integer by two signed cubes. A line through
the three points forces a sharp loss in the ratio of smallest to largest
absolute coordinate. The proof uses the pair-product terms in both Vieta
identities. The explicit quadratic family below approaches the cutoff.
-/
namespace Erdos1206.Collinear

def pairs (a b c : Int) := a*b+a*c+b*c

private theorem vieta {A B C D a b c : Int}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : A*a^3+B*a^2+C*a+D = 0)
    (hb : A*b^3+B*b^2+C*b+D = 0)
    (hc : A*c^3+B*c^2+C*c+D = 0) :
    A * pairs a b c = C := by
  have ab : A*(a^2+a*b+b^2)+B*(a+b)+C = 0 := by
    apply Int.eq_of_mul_eq_mul_left (a := a-b) (by omega)
    grind
  have ac : A*(a^2+a*c+c^2)+B*(a+c)+C = 0 := by
    apply Int.eq_of_mul_eq_mul_left (a := a-c) (by omega)
    grind
  have s : A*(a+b+c)+B = 0 := by
    apply Int.eq_of_mul_eq_mul_left (a := b-c) (by omega)
    grind
  unfold pairs
  have := congrArg (fun z => z*(a+b)) s
  grind

/-- All three signed representations lie on r*x+s*y=w. -/
theorem line_identity {r s w n a b c d e f : Int}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a^3+d^3 = n) (hb : b^3+e^3 = n) (hc : c^3+f^3 = n)
    (la : r*a+s*d = w) (lb : r*b+s*e = w) (lc : r*c+s*f = w) :
    (s^3-r^3)*pairs a b c = -3*r*w^2 := by
  have aux (x y : Int) (h : x^3+y^3 = n) (l : r*x+s*y = w) :
      (s^3-r^3)*x^3+(3*r^2*w)*x^2+(-3*r*w^2)*x+(w^3-s^3*n) = 0 := by
    rw [← h,← l]
    grind
  exact vieta hab hac hbc (aux a d ha la) (aux b e hb lb) (aux c f hc lc)

/-- If two coordinates have the same sign and the third has the opposite
sign, positivity of the pair-product sum forces an outlier. -/
private theorem short {a b c : Int} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < pairs a b c) : a > -2*c ∨ b > -2*c := by
  unfold pairs at h
  apply Classical.byContradiction
  intro hn
  have := Int.mul_le_mul_of_nonneg_left (show b ≤ -2*c by omega) (show 0 ≤ a by omega)
  have := Int.mul_le_mul_of_nonneg_left (show a ≤ -2*c by omega) (show 0 ≤ b by omega)
  grind

private theorem outlier {a b c M : Int}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hc : c.natAbs ≤ M)
    (h : 0 < pairs a b c)
    (hi : a < 0 ∨ b < 0 ∨ c < 0) (lo : 0 < a ∨ 0 < b ∨ 0 < c) :
    2*(a.natAbs : Int) < M ∨ 2*(b.natAbs : Int) < M ∨ 2*(c.natAbs : Int) < M := by
  have aux (x y z : Int) (hx : 0 < x) (hy : 0 < y) (_hz : z < 0)
      (hp : pairs a b c = pairs x y z) : x > -2*z ∨ y > -2*z :=
    short hx hy (hp ▸ h)
  by_cases az : a = 0
  · omega
  by_cases bz : b = 0
  · omega
  by_cases cz : c = 0
  · omega
  rcases Int.lt_or_gt_of_ne az with a'|a' <;>
    rcases Int.lt_or_gt_of_ne bz with b'|b' <;>
    rcases Int.lt_or_gt_of_ne cz with c'|c' <;> try omega
  · have := aux (-a) (-b) (-c) (by omega) (by omega) (by omega) (by unfold pairs; grind)
    omega
  · have := aux (-a) (-c) (-b) (by omega) (by omega) (by omega) (by unfold pairs; grind)
    omega
  · have := aux b c a b' c' a' (by unfold pairs; grind)
    omega
  · have := aux (-b) (-c) (-a) (by omega) (by omega) (by omega) (by unfold pairs; grind)
    omega
  · have := aux a c b a' c' b' (by unfold pairs; grind)
    omega
  · have := aux a b c a' b' c' rfl
    omega

private theorem mixed {a b c : Int} (h : pairs a b c < 0) : a < 0 ∨ b < 0 ∨ c < 0 := by
  apply Classical.byContradiction
  intro hn
  have na : 0 ≤ a := by omega
  have nb : 0 ≤ b := by omega
  have nc : 0 ≤ c := by omega
  unfold pairs at h
  have := Int.mul_nonneg na nb
  have := Int.mul_nonneg na nc
  have := Int.mul_nonneg nb nc
  omega

private theorem square_pos {w : Int} (hw : w ≠ 0) : 0 < w^2 := by
  rw [show w^2 = w*w by grind]
  rcases Int.lt_or_gt_of_ne hw with h|h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

/-- Order the axes so that 0 < r ≤ s. At least one x must have each
sign. In particular three positive sum representations cannot be collinear. -/
theorem signs {r s w n a b c d e f : Int}
    (hr : 0 < r) (hs : r ≤ s) (hw : w ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a^3+d^3 = n) (hb : b^3+e^3 = n) (hc : c^3+f^3 = n)
    (la : r*a+s*d = w) (lb : r*b+s*e = w) (lc : r*c+s*f = w) :
    (a < 0 ∨ b < 0 ∨ c < 0) ∧ (0 < a ∨ 0 < b ∨ 0 < c) ∧ 0 < s^3-r^3 := by
  have eq := line_identity hab hac hbc ha hb hc la lb lc
  have ww := square_pos hw
  have hh := Int.mul_pos (Int.mul_pos (by decide : (0:Int) < 3) hr) ww
  have neg : (s^3-r^3)*pairs a b c < 0 := by grind
  have nn : 0 ≤ s^3-r^3 := by
    have := Int.mul_nonneg (show 0 ≤ s-r by omega)
      (show 0 ≤ s^2+s*r+r^2 from Int.add_nonneg
        (Int.add_nonneg (Int.pow_nonneg (by omega)) (Int.mul_nonneg (by omega) (by omega)))
        (Int.pow_nonneg (by omega)))
    grind
  have nx := Int.lt_of_mul_lt_mul_left
    (show (s^3-r^3)*pairs a b c < (s^3-r^3)*0 by simpa using neg) nn
  have mx := mixed (show pairs (-a) (-b) (-c) < 0 by unfold pairs at *; grind)
  refine ⟨mixed nx,by omega,?_⟩
  have : s^3-r^3 ≠ 0 := fun h => by rw [h,Int.zero_mul] at neg; omega
  omega

/-- For differences, each pair has opposite signs. One absolute value
must be strictly below half the maximum. -/
theorem half_bound {r s w n a b c d e f M : Int}
    (hr : 0 < r) (hs : r ≤ s) (hw : w ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (ha : a^3+d^3 = n) (hb : b^3+e^3 = n) (hc : c^3+f^3 = n)
    (la : r*a+s*d = w) (lb : r*b+s*e = w) (lc : r*c+s*f = w)
    (ad : a < 0 ∧ 0 < d ∨ 0 < a ∧ d < 0)
    (be : b < 0 ∧ 0 < e ∨ 0 < b ∧ e < 0)
    (cf : c < 0 ∧ 0 < f ∨ 0 < c ∧ f < 0)
    (md : d.natAbs ≤ M) (me : e.natAbs ≤ M) (mf : f.natAbs ≤ M) :
    2*(d.natAbs : Int) < M ∨ 2*(e.natAbs : Int) < M ∨ 2*(f.natAbs : Int) < M := by
  obtain ⟨mi,ma,pos⟩ := signs hr hs hw hab hac hbc ha hb hc la lb lc
  have eq := line_identity (r := s) (s := r) (w := w) (n := n) (d := a) (e := b) (f := c)
    hde hdf hef (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ww := square_pos hw
  have hh := Int.mul_pos (Int.mul_pos (by decide : (0:Int) < 3) (show 0 < s by omega)) ww
  apply outlier md me mf _ (by omega) (by omega)
  have h : (s^3-r^3)*0 < (s^3-r^3)*pairs d e f := by grind
  exact Int.lt_of_mul_lt_mul_left h (by omega)

/-- For fixed u,v these are binary quadratics in the parameters used for
R and z below. Their common line has normal (v²,u²). -/
def X (u v R z : Int) := u^3*v*z - v^4*R
def Y (u v R z : Int) := u^4*R - u*v^3*z

theorem on_line (u v R z : Int) :
    v^2*X u v R z + u^2*Y u v R z = (u^6-v^6)*R := by
  unfold X Y
  grind

def value (u v R z : Int) := (X u v R z)^3 + (Y u v R z)^3

private theorem expand (u v R z : Int) :
    value u v R z = (u^12-v^12)*R^3 + (u^9*v^3-u^3*v^9)*(z^3-3*R^2*z) := by
  unfold value X Y
  grind

theorem family (u v m l : Int) :
    let R := m^2+3*l^2
    let t := m^2-3*l^2
    value u v R (2*t) = value u v R (-t+6*m*l) ∧
    value u v R (2*t) = value u v R (-t-6*m*l) := by
  dsimp only
  simp only [expand]
  constructor <;> congr 2 <;> grind

/-! Variable slopes for the count and the two-interval moment problem. -/
def first (p q R z : Int) := p*z-q^2*R
def second (p q R z : Int) := p^2*R-q*z
def cubes (p q R z : Int) := (first p q R z)^3 + (second p q R z)^3

theorem slope (p q R z : Int) :
    q*first p q R z + p*second p q R z = (p^3-q^3)*R := by
  unfold first second
  grind

theorem rotation {p q R x y : Int} (hn : x^2+3*y^2 = p*q*R^2) :
    cubes p q R (2*x) = cubes p q R (-x+3*y) ∧
    cubes p q R (2*x) = cubes p q R (-x-3*y) := by
  have e (z : Int) : cubes p q R z =
      (p^3-q^3)*((p^3+q^3)*R^3+(z^3-3*(x^2+3*y^2)*z)) := by
    rw [hn]
    unfold cubes first second
    grind
  rw [e,e,e]
  constructor <;> grind

open Rulings Rotation

/-- Linear functional aX+bY on z*γ², with a²+b²/3 = 4 for each of
(2,0), (-1,3), (-1,-3). -/
def form (r t a b : Int) (z : Z) : Bin :=
  ⟨r+t*(a*z.1+b*z.2),t*(b*z.1-3*a*z.2),3*r-3*t*(a*z.1+b*z.2)⟩

theorem eval_form (r t a b : Int) (z g : Z) :
    val (form r t a b z) g = r*size g +
      t*(a*(mul z (mul g g)).1 + b*(mul z (mul g g)).2) := by
  simp only [form,val,size,mul]
  grind

theorem determinants {p q a b : Int} {z : Z} (hz : size z = p*q)
    (hab : 3*a^2+b^2 = 12) :
    -det (form (-(q^2)) p a b z) = 3*q*(4*p^3-q^3) ∧
    -det (form (p^2) (-q) a b z) = 3*p*(4*q^3-p^3) := by
  have key (r t : Int) : -det (form r t a b z) = 12*t^2*(p*q)-3*r^2 := by
    rw [← hz,← hab]
    simp only [det,form,size]
    grind
  rw [key,key]
  constructor <;> grind

/-- After removal of the local power common to the coefficients of F,
vary the radial coordinate with the transverse coordinate held fixed.
Use (s,d,e) = (4,8,1) at 2 and (p,p,2) at odd primes. -/
theorem radial_lift {p : Nat} (hp : Sieve.Prime p) (F : Bin)
    {s d e : Int} (hn : d ≠ 0) (hs : 2*s = d*e) (hd : s^2 = d*p)
    (hu : ¬ (p : Int) ∣ e*F.a) (v r : Int) (k : Nat) :
    let test := fun i : Nat =>
      d*(↑(p^k) : Int) ∣ val F (1+s*i,s*v) - (F.a+d*r)
    ∃ i : Nat, i < p^k ∧ test i ∧ ∀ j : Nat, j < p^k → test j → j = i := by
  let G : Bin := ⟨F.c,F.b,F.a⟩
  let f := fun i : Nat => Fibre.poly G p 0 (e*F.b) (e*F.a) v i
  have eq (i : Nat) : val F (1+s*i,s*v) - (F.a+d*r) = d*(f i - r) := by
    simp only [f,Fibre.poly,G,val]
    grind
  have iff (i : Nat) :
      (d*(↑(p^k) : Int) ∣ val F (1+s*i,s*v) - (F.a+d*r)) ↔
      f i % (↑(p^k) : Int) = r % (↑(p^k) : Int) := by
    rw [eq,Int.mul_dvd_mul_iff_left hn,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.dvd_iff_emod_eq_zero
  obtain ⟨i,hi,hr,un⟩ := Fibre.permutation hp hu (Int.dvd_refl _) G 0 (e*F.b) v r k
  exact ⟨i,hi,(iff i).mpr hr,fun j hj h => un j hj ((iff j).mp h)⟩

end Erdos1206.Collinear
