import Erdos1206.SlopeProduct
import Erdos1206.Representative
import Erdos1206.Rotation

/-!
For primitive ordered collisions the three gcds multiply to the gap.
The four products with an even number of denominator factors are norms.
This also singles out the minimum slope numerator in the rotation boxes.
-/
namespace Erdos1206.SlopeProduct
open Sieve Collisions

variable {a b c d k : Nat}

-- Dividing G = k*r by any one gcd leaves a multiple of r.
private theorem pair_div {x y z r : Nat} (hz : 0 < z) (hd : z ∣ k)
    (h : x*y*z = k*r) : r ∣ x*y := by
  obtain ⟨t,ht⟩ := hd
  refine ⟨t, Nat.eq_of_mul_eq_mul_right hz ?_⟩
  rw [h,ht]
  grind

private theorem two_hits {x y z r l : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (dx : x ∣ k) (dy : y ∣ k) (dz : z ∣ k) (eq : x*y*z = k*r)
    (hl : Prime l) (hr : l ∣ r) :
    (l ∣ x ∧ l ∣ y) ∨ (l ∣ x ∧ l ∣ z) ∨ (l ∣ y ∧ l ∣ z) := by
  have h1 := hl.split (Nat.dvd_trans hr (pair_div hz dz eq))
  have h2 := hl.split (Nat.dvd_trans hr (pair_div (x := x) (y := z) hy dy (by grind)))
  have h3 := hl.split (Nat.dvd_trans hr (pair_div (x := y) (y := z) hx dx (by grind)))
  grind

private theorem gap_factor {s t : Nat} (h : t+k = s) : Nat.gcd s t ∣ k :=
  (Nat.dvd_add_right (Nat.gcd_dvd_right s t)).mp (by rw [h]; exact Nat.gcd_dvd_left _ _)

private theorem all_dvd {l : Nat} (hac : a < c) (hcd : c ≤ d)
    (hk : a+b+k = c+d) (hb : l ∣ b) (hd : l ∣ k)
    (ht : (l ∣ c+d ∧ l ∣ c-a) ∨ (l ∣ c+d ∧ l ∣ d-a) ∨ (l ∣ c-a ∧ l ∣ d-a)) :
    l ∣ Nat.gcd (Nat.gcd a b) (Nat.gcd c d) := by
  have e : l ∣ b+k := Nat.dvd_add hb hd
  have ha (h : l ∣ c+d) : l ∣ a :=
    (Nat.dvd_add_left e).mp (by rwa [← Nat.add_assoc,hk])
  have hc (h : l ∣ d-a) : l ∣ c :=
    (Nat.dvd_add_left h).mp (by rw [show c+(d-a) = b+k by omega]; exact e)
  have he (h : l ∣ c-a) : l ∣ d :=
    (Nat.dvd_add_left h).mp (by rw [show d+(c-a) = b+k by omega]; exact e)
  rcases ht with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact Nat.dvd_gcd (Nat.dvd_gcd (ha i) hb)
      (Nat.dvd_gcd ((Nat.dvd_add_left (he j)).mp i) (he j))
  · exact Nat.dvd_gcd (Nat.dvd_gcd (ha i) hb)
      (Nat.dvd_gcd (hc j) ((Nat.dvd_add_right (hc j)).mp i))
  · exact Nat.dvd_gcd (Nat.dvd_gcd (ha (Nat.dvd_add (hc j) (he i))) hb)
      (Nat.dvd_gcd (hc j) (he i))

theorem gcd_product (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) (hp : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1) :
    Nat.gcd (c+d) (a+b) * Nat.gcd (c-a) (b-d) * Nat.gcd (d-a) (b-c) = c+d-(a+b) := by
  have hg := gap hac hcd hdb h
  have hi := identity hac hcd hdb h
  obtain ⟨j,hj⟩ := three_dvd hg h
  obtain ⟨r,hr⟩ := gap_dvd hac hcd hdb h
  generalize he : c+d-(a+b) = k at hj hr hi ⊢
  have hk : 0 < k := by omega
  have n : (c+d)*(c-a)*(d-a) = k*(b^2+k*(b+j)) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [hi,show c+d-a=b+k by omega,hj]
    grind
  have dx := gap_factor (show a+b+k = c+d by omega)
  have dy := gap_factor (show b-d+k = c-a by omega)
  have dz := gap_factor (show b-c+k = d-a by omega)
  have px := Nat.gcd_pos_of_pos_left (a+b) (show 0 < c+d by omega)
  have py := Nat.gcd_pos_of_pos_left (b-d) (show 0 < c-a by omega)
  have pz := Nat.gcd_pos_of_pos_left (b-c) (show 0 < d-a by omega)
  have rp : 0 < r := Nat.pos_of_mul_pos_left (by
    rw [← hr]; exact Nat.mul_pos (Nat.mul_pos px py) pz : 0 < k*r)
  rw [hr]
  suffices r = 1 by rw [this,Nat.mul_one]
  apply Classical.byContradiction
  intro hn
  obtain ⟨l,hl,hlr⟩ := Representative.factor (show 1 < r by omega)
  have ht := two_hits px py pz dx dy dz hr hl hlr
  have dl : l ∣ k := by
    rcases ht with ⟨i,_⟩|⟨i,_⟩|⟨i,_⟩
    · exact Nat.dvd_trans i dx
    · exact Nat.dvd_trans i dx
    · exact Nat.dvd_trans i dy
  have dr : r ∣ b^2+k*(b+j) := by
    apply Nat.dvd_of_mul_dvd_mul_left hk
    rw [← hr,← n]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)
  have db : l ∣ b^2 := (Nat.dvd_add_left (Nat.dvd_trans dl (Nat.dvd_mul_right _ _))).mp
    (Nat.dvd_trans hlr dr)
  rw [Nat.pow_two] at db
  have left {s t : Nat} (e : l ∣ Nat.gcd s t) := Nat.dvd_trans e (Nat.gcd_dvd_left _ _)
  have dg := all_dvd hac hcd (by omega) ((hl.split db).elim id id) dl (by
    rcases ht with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
    · exact Or.inl ⟨left i,left j⟩
    · exact Or.inr (Or.inl ⟨left i,left j⟩)
    · exact Or.inr (Or.inr ⟨left i,left j⟩))
  rw [hp] at dg
  exact Nat.not_le_of_lt hl.1 (Nat.le_of_dvd Nat.zero_lt_one dg)

theorem restore_num (x y : Nat) : Nat.gcd x y * num x y = x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private theorem three_nums {s t u v w z : Nat}
    (h : Nat.gcd s t * Nat.gcd u v * Nat.gcd w z = k) :
    k * (num s t * num u v * num w z) = s*u*w := by
  calc
    _ = (Nat.gcd s t * num s t) * (Nat.gcd u v * num u v) *
       (Nat.gcd w z * num w z) := by rw [← h]; grind
    _ = _ := by rw [restore_num,restore_num,restore_num]

/-- In order the products correspond to b, a, d and c.
The two last norm formulas are written without natural subtraction. -/
theorem four_norms {j : Nat} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) (hp : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (hj : c+d-(a+b) = 3*j) :
    let p := num (c+d) (a+b)
    let q := num (a+b) (c+d)
    let r := num (c-a) (b-d)
    let s := num (b-d) (c-a)
    let u := num (d-a) (b-c)
    let v := num (b-c) (d-a)
    p*r*u = b^2+3*j*(b+j) ∧ p*s*v = a^2+3*j*(a+j) ∧
    q*r*v+3*j*d = d^2+3*j^2 ∧ q*s*u+3*j*c = c^2+3*j^2 := by
  have hg := gap hac hcd hdb h
  have kp : 0 < 3*j := by omega
  have g := (gcd_product hac hcd hdb h hp).trans hj
  have h1 := three_nums g
  rw [Nat.gcd_comm (c-a),Nat.gcd_comm (d-a)] at g
  have h2 := three_nums g
  rw [Nat.gcd_comm (c+d),Nat.gcd_comm (b-d)] at g
  have h3 := three_nums g
  rw [Nat.gcd_comm (c-a),Nat.gcd_comm (b-c)] at g
  have h4 := three_nums g
  dsimp only
  suffices (c+d)*(c-a)*(d-a) = 3*j*(b^2+3*j*(b+j)) ∧
      (c+d)*(b-d)*(b-c) = 3*j*(a^2+3*j*(a+j)) ∧
      (a+b)*(c-a)*(b-c)+3*j*(3*j*d) = 3*j*(d^2+3*j^2) ∧
      (a+b)*(b-d)*(d-a)+3*j*(3*j*c) = 3*j*(c^2+3*j^2) by
    refine ⟨?_,?_,?_,?_⟩ <;> apply Nat.eq_of_mul_eq_mul_left kp
    · rw [h1]; exact this.1
    · rw [h2]; exact this.2.1
    · rw [Nat.mul_add,h3]; exact this.2.2.1
    · rw [Nat.mul_add,h4]; exact this.2.2.2
  clear h1 h2 h3 h4 g hp
  generalize hv : b-d = v
  generalize hw : b-c = w
  rw [show c-a=v+3*j by omega,show d-a=w+3*j by omega]
  rw [show b=a+v+w+3*j by omega,show c=a+v+3*j by omega,show d=a+w+3*j by omega] at h ⊢
  clear hv hw hj hac hcd hdb hg kp
  grind

theorem slope_product_eq (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) (hp : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1) :
    3*(num (c+d) (a+b) * num (c-a) (b-d) * num (d-a) (b-c)) =
      (c+d-a)^2+(c+d-a)*b+b^2 := by
  have hg := gap hac hcd hdb h
  obtain ⟨j,hj⟩ := three_dvd hg h
  rw [(four_norms hac hcd hdb h hp hj).1,show c+d-a=b+3*j by omega]
  grind

/-- 4(c³+d³) ≥ (c+d)³, then strip a from the sum. -/
theorem sum_cube (hac : a < c) (hcd : c ≤ d)
    (h : a^3+b^3 = c^3+d^3) : (c+d-a)^3 ≤ 4*b^3 := by
  have hi : (c+d)^3 ≤ 4*(c^3+d^3) := by
    have e : 4*(c^3+d^3) = (c+d)^3+3*(c+d)*(d-c)^2 := by
      have : c+(d-c) = d := by omega
      grind
    rw [e]; omega
  have hn : (c+d-a)^3+4*a^3 ≤ (c+d)^3 := by
    generalize hm : c+d-a = m
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show a ≤ m by omega)
    rw [show c+d = a+(a+t) by omega,ht]
    clear h hi hm ht hac hcd
    grind
  rw [← h,Nat.mul_add] at hi
  omega

theorem product_upper (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) :
    10000*(num (c+d) (a+b) * num (c-a) (b-d) * num (d-a) (b-c)) < 17025*b^2 := by
  have hs := slope_product hac hcd hdb h
  have he := sum_cube hac hcd h
  generalize hl : c+d-a = e at hs he
  have hb : 0 < b := by omega
  have he' : 100000*e < 158741*b := by
    apply Nat.lt_of_not_ge
    intro ht
    have hi := Nat.pow_le_pow_left ht 3
    rw [Nat.mul_pow,Nat.mul_pow] at hi
    have := Nat.pow_pos (n := 3) hb
    omega
  have i := Nat.pow_lt_pow_left (n := 2) he' (by decide)
  rw [Nat.mul_pow,Nat.mul_pow] at i
  have l := Nat.mul_lt_mul_of_pos_right he' hb
  rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.pow_two] at l
  omega

theorem product_lower (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) (hp : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1) :
    b^2 < num (c+d) (a+b) * num (c-a) (b-d) * num (d-a) (b-c) := by
  have hg := gap hac hcd hdb h
  have he := slope_product_eq hac hcd hdb h hp
  have h1 := Nat.pow_lt_pow_left (n := 2) (show b < c+d-a by omega) (by decide)
  have h2 := Nat.mul_le_mul_right b (show b ≤ c+d-a by omega)
  rw [← Nat.pow_two] at h2
  omega

def least (w : Quad) : Nat :=
  min (num (w.c-w.a) (w.b-w.d)) (min (num (w.c+w.d) (w.a+w.b)) (num (w.d-w.a) (w.b-w.c)))

theorem least_upper {w : Quad} (hw : Good w.b w) : 10000*(least w)^3 < 17025*w.b^2 := by
  obtain ⟨ha,hac,hcd,hdb,_,h⟩ := hw
  apply Nat.lt_of_le_of_lt _ (product_upper hac hcd hdb h)
  apply Nat.mul_le_mul_left
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
    (Nat.min_le_left _ _)) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))

/-- If the second reduced numerator is small then it must be the minimum. -/
theorem least_of_small {w : Quad} (hw : Good w.b w) (hp : Rotation.gcd w = 1)
    (hs : 2*(num (w.c-w.a) (w.b-w.d))^2 ≤ w.b) :
    least w = num (w.c-w.a) (w.b-w.d) := by
  obtain ⟨ha,hac,hcd,hdb,_,h⟩ := hw
  have hi := product_lower hac hcd hdb h hp
  have h1 : num (w.c+w.d) (w.a+w.b) ≤ 2*w.b :=
    Nat.le_trans (Nat.div_le_self _ _) (by omega)
  have h3 : num (w.d-w.a) (w.b-w.c) ≤ 2*w.b :=
    Nat.le_trans (Nat.div_le_self _ _) (by omega)
  unfold least
  generalize num (w.c+w.d) (w.a+w.b) = x at hi h1 ⊢
  generalize num (w.d-w.a) (w.b-w.c) = z at hi h3 ⊢
  generalize num (w.c-w.a) (w.b-w.d) = y at hi hs ⊢
  have bound : y*y*(2*w.b) ≤ w.b^2 := by
    have := Nat.mul_le_mul_right w.b hs
    grind
  have hxy : y ≤ x := by
    apply Nat.le_of_not_gt
    intro hy
    exact Nat.not_lt_of_ge (Nat.le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right y (Nat.le_of_lt hy)) h3) bound) hi
  have hyz : y ≤ z := by
    apply Nat.le_of_not_gt
    intro hy
    have h' := Nat.mul_le_mul (Nat.mul_le_mul_left y (Nat.le_of_lt hy)) h1
    rw [show y*z*x = x*y*z by grind] at h'
    exact Nat.not_lt_of_ge (Nat.le_trans h' bound) hi
  omega

theorem rotation_least {w : Quad} {f : Rotation.Data} (hf : Rotation.Reduced f)
    (form : Rotation.Form f k w) (hw : Good w.b w) (hp : Rotation.gcd w = 1)
    (hs : 2*f.p^2 ≤ w.b) : least w = f.p := by
  have eq : num (w.c-w.a) (w.b-w.d) = f.p := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 6) hf.ypos)
    rw [← form.gap_gcd hf,Nat.mul_assoc,restore_num,form.gap.1]
    rw [form.gap_gcd hf]
  rw [least_of_small hw hp (by rwa [eq]),eq]

/-- Remove primitivity by scaling the four bases together. -/
theorem gcd_product_all (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (h : a^3+b^3 = c^3+d^3) :
    Nat.gcd (c+d) (a+b) * Nat.gcd (c-a) (b-d) * Nat.gcd (d-a) (b-c) =
      (Nat.gcd (Nat.gcd a b) (Nat.gcd c d))^2*(c+d-(a+b)) := by
  generalize he : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = t
  have ht : 0 < t := he ▸ Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ (by omega))
  have g : t ∣ Nat.gcd a b := he ▸ Nat.gcd_dvd_left _ _
  have g' : t ∣ Nat.gcd c d := he ▸ Nat.gcd_dvd_right _ _
  obtain ⟨i,rfl⟩ := Nat.dvd_trans g (Nat.gcd_dvd_left _ _)
  obtain ⟨j,rfl⟩ := Nat.dvd_trans g (Nat.gcd_dvd_right _ _)
  obtain ⟨l,rfl⟩ := Nat.dvd_trans g' (Nat.gcd_dvd_left _ _)
  obtain ⟨r,rfl⟩ := Nat.dvd_trans g' (Nat.gcd_dvd_right _ _)
  simp only [Nat.gcd_mul_left] at he
  have hp := Nat.eq_of_mul_eq_mul_left ht (he.trans (Nat.mul_one t).symm)
  simp only [Nat.mul_pow,← Nat.mul_add] at h
  have hh := gcd_product (Nat.lt_of_mul_lt_mul_left hac) (Nat.le_of_mul_le_mul_left hcd ht)
    (Nat.lt_of_mul_lt_mul_left hdb) (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos ht) h) hp
  simp only [← Nat.mul_add,← Nat.mul_sub,Nat.gcd_mul_left]
  rw [← hh]
  grind

/-- The gap in one reduced fraction equals the product of the other
two cancelled gcds. Here we use the slope built into Rotation.Form. -/
theorem rotation_gap {w : Quad} {f : Rotation.Data} (hf : Rotation.Reduced f)
    (form : Rotation.Form f k w) (hw : Good w.b w) (hp : Rotation.gcd w = 1) :
    Nat.gcd (w.c+w.d) (w.a+w.b) * Nat.gcd (w.d-w.a) (w.b-w.c) = f.p-f.q := by
  obtain ⟨_,hac,hcd,hdb,_,h⟩ := hw
  have hg := gap hac hcd hdb h
  have he := gcd_product hac hcd hdb h hp
  have dg : k*(w.c+w.d-(w.a+w.b)) = 6*f.y*(f.p-f.q) := by
    rw [show w.c+w.d-(w.a+w.b) = (w.c-w.a)-(w.b-w.d) by omega,
      Nat.mul_sub,form.gap.1,form.gap.2,Nat.mul_sub]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 6) hf.ypos)
  rw [← dg,← he,← form.gap_gcd hf]
  grind

def core (f : Rotation.Data) := f.x+(f.p+f.q)*f.r

/-- Exact factorization of the divisor removed from a rotation.
If the inner gcd equals 3 h₂ and k = 3 L h₁ h₂, then g₃ = L h₁. -/
theorem rotation_content {w : Quad} {f : Rotation.Data} (hf : Rotation.Reduced f)
    (form : Rotation.Form f k w) (hw : Good w.b w) (hp : Rotation.gcd w = 1) :
    k = Nat.gcd (w.d-w.a) (w.b-w.c) *
      Nat.gcd (core f+3*f.y) (core f-3*f.y) := by
  have h1 := form.a
  have h2 := form.b
  have h3 := form.c
  have h4 := form.d
  have he : f.q+(f.p-f.q) = f.p := by have := hf.lt; omega
  have hs : k*(w.c+w.d) = (f.p-f.q)*(core f+3*f.y) := by
    unfold core
    generalize f.p-f.q = t at he ⊢
    rw [← he] at h1 h3 h4 ⊢
    clear he hf hw hp form
    simp only [Nat.mul_add] at *
    grind
  have ht : k*(w.a+w.b)+(f.p-f.q)*(3*f.y) = (f.p-f.q)*core f := by
    unfold core
    generalize f.p-f.q = t at he ⊢
    rw [← he] at h1 h3 h4 ⊢
    clear he hf hw hp form
    simp only [Nat.mul_add] at *
    grind
  have hu : k*(w.a+w.b) = (f.p-f.q)*(core f-3*f.y) := by
    rw [Nat.mul_sub,← ht,Nat.add_sub_cancel]
  have hv := rotation_gap hf form hw hp
  have hpos : 0 < w.c+w.d := by have := hw.2.1; omega
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (w.a+w.b) hpos)
  rw [Nat.mul_comm _ k,← Nat.gcd_mul_left,hs,hu,Nat.gcd_mul_left,← Nat.mul_assoc,hv]

end Erdos1206.SlopeProduct
