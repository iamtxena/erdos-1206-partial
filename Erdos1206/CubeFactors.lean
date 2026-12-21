import Erdos1206.Gauss

/-! Extracting cubes from coprime products over the integers and
in the Eisenstein ring. The latter calculation only needs two
Euclidean algorithms and cancellation, without prime factorization. -/

namespace Erdos1206.CubeFactors

def Cop (a b : Int) := a.natAbs.Coprime b.natAbs

variable {a b c d : Int}

theorem Cop.mk (h : ∀ n : Nat, (n:Int) ∣ a → (n:Int) ∣ b → n = 1) : Cop a b :=
  Nat.gcd_eq_one_iff.mpr fun n ha hb => h n (Int.ofNat_dvd_left.mpr ha) (Int.ofNat_dvd_left.mpr hb)

theorem Cop.one (h : Cop a b) {n : Nat} (ha : (n:Int) ∣ a) (hb : (n:Int) ∣ b) : n = 1 :=
  Nat.gcd_eq_one_iff.mp h n (Int.ofNat_dvd_left.mp ha) (Int.ofNat_dvd_left.mp hb)

theorem Cop.symm (h : Cop a b) : Cop b a := Nat.Coprime.symm h

theorem Cop.mul (h : Cop a b) (k : Cop a c) : Cop a (b*c) := by
  unfold Cop; rw [Int.natAbs_mul]; exact Nat.Coprime.mul_right h k

theorem Cop.sq (h : Cop a b) : Cop a (b^2) := by
  rw [show b^2 = b*b by grind]; exact h.mul h

theorem Cop.cancel (h : Cop a b) (hc : a ∣ b*c) : a ∣ c := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul] at hc
  exact Int.natAbs_dvd_natAbs.mp (Nat.Coprime.dvd_of_dvd_mul_left h hc)

theorem Cop.dvd (h : Cop a b) (hd : d ∣ a) : Cop d b :=
  Cop.mk fun _ ha hb => h.one (Int.dvd_trans ha hd) hb

theorem Cop.two (h : ¬ (2:Int) ∣ a) : Cop a 2 := by
  apply Cop.mk
  intro n hn he
  have := Int.le_of_dvd (by decide) he
  have := Int.natAbs_pos.mpr (show (n:Int) ≠ 0 by intro h0; rw [h0] at he; simp at he)
  by_cases k : n = 2
  · subst n; contradiction
  omega

theorem Cop.three (h : ¬ (3:Int) ∣ a) : Cop a 3 := by
  apply Cop.mk
  intro n hn he
  have := Int.le_of_dvd (by decide) he
  have := Int.natAbs_pos.mpr (show (n:Int) ≠ 0 by intro h0; rw [h0] at he; simp at he)
  by_cases k : n = 3
  · subst n; contradiction
  by_cases k : n = 2
  · subst n; exact absurd he (by decide)
  omega

private theorem reduce (m n : Nat) (hm : 0 < m) :
    ∃ g x y, 0 < g ∧ m = g*x ∧ n = g*y ∧ x.Coprime y := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  exact ⟨_,_,_,hg,(Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm,Nat.coprime_div_gcd_div_gcd hg⟩

theorem cube_dvd {m n : Nat} (h : m^3 ∣ n^3) : m ∣ n := by
  by_cases hp : m = 0
  · subst m; simp at h; simp [h]
  obtain ⟨g,x,y,hg,rfl,rfl,cp⟩ := reduce m n (by omega)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_dvd_mul_iff_left (Nat.pow_pos hg)] at h
  have e := Nat.eq_one_of_dvd_one (((cp.pow_left 3).pow_right 3).dvd_of_dvd_mul_left
    (by simpa using h : x^3 ∣ y^3*1))
  have : x = 1 := Nat.eq_one_of_dvd_one (e ▸ (show x ∣ x^3 by
    rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _))
  rw [this,Nat.mul_one]; exact Nat.dvd_mul_right _ _

private theorem factor {m n z : Nat} (h : m*n = z^3) (cp : m.Coprime n) :
    ∃ g, m = g^3 := by
  by_cases hp : m = 0
  · exact ⟨0, by omega⟩
  obtain ⟨g,x,y,hg,rfl,rfl,c⟩ := reduce m z (by omega)
  have he : x*n = g^2*y^3 := Nat.eq_of_mul_eq_mul_left hg (by grind)
  have h1 : x ∣ g^2 := (c.pow_right 3).dvd_of_dvd_mul_right (he ▸ Nat.dvd_mul_right _ _)
  have cop : g.Coprime n := Nat.gcd_eq_one_iff.mpr fun t ht hd =>
    Nat.gcd_eq_one_iff.mp cp t (Nat.dvd_mul_right_of_dvd ht _) hd
  have h2 : g^2 ∣ x := (cop.pow_left 2).dvd_of_dvd_mul_right (by rw [he]; exact Nat.dvd_mul_right _ _)
  rw [Nat.dvd_antisymm h1 h2]
  exact ⟨g,by grind⟩

theorem cube (h : a*b = c^3) (cp : Cop a b) : ∃ t : Int, a = t^3 := by
  have he := congrArg Int.natAbs h
  rw [Int.natAbs_mul,Int.natAbs_pow] at he
  obtain ⟨g,hg⟩ := factor he cp
  rcases Int.natAbs_eq a with e|e
  · exact ⟨g,by rw [e,hg]; push_cast; rfl⟩
  · exact ⟨-g,by rw [e,hg]; push_cast; grind⟩

open Eisenstein
variable {x y z w : E}

private theorem cancel (cp : Bez x y) (h : mul x z = mul y w) : ∃ r, w = mul x r := by
  obtain ⟨i,j,e⟩ := cp
  refine ⟨add (mul i w) (mul j z),?_⟩
  have he : mul (add (mul x i) (mul y j)) w = add (mul x (mul i w)) (mul j (mul y w)) := by
    simp only [mul,add,Prod.mk.injEq]; constructor <;> grind
  rw [e,← h] at he
  rw [show mul (1,0) w = w by simp [mul]] at he
  exact he.trans (show
    add (mul x (mul i w)) (mul j (mul x z)) = mul x (add (mul i w) (mul j z)) by
      simp only [mul,add,Prod.mk.injEq]; constructor <;> grind)

private theorem bez_symm (h : Bez x y) : Bez y x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,by rw [show add (mul y j) (mul x i) = add (mul x i) (mul y j) by
    simp [add,Int.add_comm],e]⟩

/-- A coprime Eisenstein factor of a cube is a cube up to a unit. -/
theorem eisenstein_cube (cp : Bez x y) (nz : x ≠ (0,0))
    (h : mul x y = mul z (mul z z)) :
    ∃ d r, norm r = 1 ∧ x = mul r (mul d (mul d d)) := by
  obtain ⟨d,u,v,hu,hv,co⟩ := split_gcd x z
  have nd : d ≠ (0,0) := by intro e; rw [e] at hu; apply nz; simpa [mul] using hu
  rw [hu] at cp h
  have eq : mul u y = mul (mul d d) (mul v (mul v v)) := by
    apply emul_cancel nd
    rw [← emul_assoc,h,hv]
    simp only [mul,Prod.mk.injEq]; constructor <;> grind
  have cy : Bez d y := by rw [emul_comm] at cp; exact Bez.right cp
  obtain ⟨r,hr⟩ := cancel (bez_symm ((bez_symm cy).prod (bez_symm cy)))
    (eq.symm.trans (emul_comm u y))
  obtain ⟨s,hs⟩ := cancel (co.prod (co.prod co)) (eq.trans (emul_comm _ _))
  have e : norm (mul d d) = norm (mul d d) * (norm r * norm s) := by
    have e := congrArg norm hs
    rw [norm_mul u,hr,norm_mul (mul d d)] at e
    exact e.trans (Int.mul_assoc _ _ _)
  have n := norm_pos nd
  have ne : 0 < norm (mul d d) := by rw [norm_mul]; exact Int.mul_pos n n
  have e1 : 1 = norm r * norm s := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt ne) (by simpa using e)
  have nr : norm r = 1 := Int.dvd_antisymm (norm_nn r) (by decide) ⟨_,e1⟩ (Int.one_dvd _)
  refine ⟨d,r,nr,?_⟩
  rw [hu,hr,emul_comm (mul d d),← emul_assoc,emul_comm d r,emul_assoc]

def elt (a b : Int) : E := (a+b,2*b)

theorem norm_elt (a b : Int) : norm (elt a b) = a^2 + 3*b^2 := by
  simp only [norm,elt]; grind

private theorem norm_dvd (h : x = mul z y) : norm z ∣ norm x := ⟨_,by rw [h,norm_mul]⟩

/-- At odd norm prime to three, primitive coordinates imply the two
conjugates are coprime even in the full ring. -/
theorem conjugates (cp : Cop a b) (odd : ¬ (2:Int) ∣ a+b) (un : ¬ (3:Int) ∣ a) :
    Bez (elt a b) (bar (elt a b)) := by
  obtain ⟨g,u,v,hu,hv,co⟩ := split_gcd (elt a b) (bar (elt a b))
  have hg := norm_dvd hu
  rw [norm_elt] at hg
  have two : Cop (norm g) 2 := by
    apply Cop.two
    intro h
    have := Int.dvd_trans h hg
    apply odd
    have e (x : Int) : x^2%2 = x%2 := by
      rw [show x^2=x*x by grind, Int.mul_emod]
      have := Int.emod_nonneg x (by decide : (2:Int) ≠ 0)
      have := Int.emod_lt x (by decide : (2:Int) ≠ 0)
      rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with hh|hh <;> rw [hh] <;> decide
    have := e a
    have := e b
    omega
  have three : Cop (norm g) 3 := by
    apply Cop.three
    intro h
    have d := Int.dvd_trans h hg
    have e : (3:Int) ∣ a^2 := by omega
    rw [show a^2 = a*a by grind] at e
    exact un ((Cop.three un).symm.cancel e)
  have f : elt (2*a) 0 = mul g (add u v) := by
    rw [show mul g (add u v) = add (mul g u) (mul g v) by
      simp only [mul,add,Prod.mk.injEq]; constructor <;> grind,← hu,← hv]
    simp only [bar,elt,add,Prod.mk.injEq]; constructor <;> grind
  have j : elt 0 (2*b) = mul g (add u (smul (-1) v)) := by
    rw [show mul g (add u (smul (-1) v)) = add (mul g u) (smul (-1) (mul g v)) by
      simp only [mul,add,smul,Prod.mk.injEq]; constructor <;> grind,← hu,← hv]
    simp only [bar,elt,add,smul,Prod.mk.injEq]; constructor <;> grind
  have ha := norm_dvd f
  have hb := norm_dvd j
  rw [norm_elt,show (2*a)^2+3*(0:Int)^2 = 2^2*a^2 by grind] at ha
  rw [norm_elt,show (0:Int)^2+3*(2*b)^2 = (3*2^2)*b^2 by grind] at hb
  have nc := cp.sq.symm.sq.one (n := (norm g).natAbs)
    (Int.natAbs_dvd.mpr ((three.mul two.sq).cancel hb)) (Int.natAbs_dvd.mpr (two.sq.cancel ha))
  have := norm_nn g
  have eg : norm g = 1 := by omega
  obtain ⟨i,j,e⟩ := co
  refine ⟨mul (bar g) i,mul (bar g) j,?_⟩
  have cancel_g (s t : E) : mul (mul g s) (mul (bar g) t) = mul s t := by
    rw [emul_comm g s,emul_assoc,← emul_assoc g,emul_comm g (bar g),emul_assoc (bar g),emul_bar,eg]
    simp [smul]
  rw [hv,hu,cancel_g,cancel_g,e]

def cub (x : E) := mul x (mul x x)

theorem cube_elt (i j : Int) :
    cub (elt i j) = elt (i*(i-3*j)*(i+3*j)) (3*j*(i-j)*(i+j)) := by
  simp only [cub,elt,mul,Prod.mk.injEq]; constructor <;> grind

private theorem rotate (x : E) : ∃ i j, cub x = cub (elt i j) := by
  obtain ⟨s,t⟩ := x
  by_cases ht : (2:Int) ∣ t
  · obtain ⟨j,rfl⟩ := ht
    exact ⟨s-j,j,by simp [elt]⟩
  by_cases hs : (2:Int) ∣ s
  · obtain ⟨j,rfl⟩ := hs
    exact ⟨t-j,-j,by simp only [cub,elt,mul,Prod.mk.injEq]; constructor <;> grind⟩
  obtain ⟨j,hj⟩ : (2:Int) ∣ s-t := by omega
  have e : s = 2*j+t := by omega
  rw [e]
  exact ⟨-t-j,j,by simp only [cub,elt,mul,Prod.mk.injEq]; constructor <;> grind⟩

private theorem remove_unit (odd : ¬ (2:Int) ∣ a+b) (nu : norm x = 1)
    (h : elt a b = mul x (elt c d)) :
    elt a b = elt c d ∨ elt a b = elt (-c) (-d) := by
  have s := Int.sq_nonneg (2*x.1-x.2)
  have u : (2*x.1-x.2)^2 + 3*x.2^2 = 4 := by unfold norm at nu; grind
  have small (z : Int) (hz : z^2 ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by
    have := Int.sq_nonneg (z+1)
    have := Int.sq_nonneg (z-1)
    grind
  have t := small x.2 (by omega)
  simp only [elt,mul,Prod.mk.injEq] at h ⊢
  rcases t with ht|ht|ht
  · rw [ht] at h; grind
  · unfold norm at nu
    rw [ht] at nu h
    have := small x.1 (by grind)
    grind
  · rw [ht] at h; grind

theorem injective (v w : Int) (h : v^3 = w^3) : v = w := by
  have t := congrArg Int.natAbs h
  rw [Int.natAbs_pow,Int.natAbs_pow] at t
  have p := Int.natAbs_eq_natAbs_iff.mp
    (Nat.dvd_antisymm (cube_dvd (show v.natAbs^3 ∣ w.natAbs^3 by rw [t]; exact Nat.dvd_refl _))
      (cube_dvd (show w.natAbs^3 ∣ v.natAbs^3 by rw [t]; exact Nat.dvd_refl _)))
  rcases p with h'|h'
  · exact h'
  · rw [h'] at h
    have h0 : w^3 = 0 := by grind
    have e0 := congrArg Int.natAbs h0
    rw [Int.natAbs_pow] at e0
    simp at e0
    omega

/-- A primitive representation of a cube by a²+3b² at odd norm
with 3 ∤ a is the cube of i + j√(-3) in the same order. -/
theorem representation (cp : Cop a b) (odd : ¬ (2:Int) ∣ a+b)
    (un : ¬ (3:Int) ∣ a) (eq : a^2 + 3*b^2 = c^3) :
    ∃ i j : Int, a = i*(i-3*j)*(i+3*j) ∧ b = 3*j*(i-j)*(i+j) ∧ i^2+3*j^2 = c := by
  have e : mul (elt a b) (bar (elt a b)) = mul (c,0) (mul (c,0) (c,0)) := by
    simp only [elt,bar,mul,Prod.mk.injEq]; constructor <;> grind
  have ne : elt a b ≠ (0,0) := by intro hn; have ez := congrArg Prod.fst hn; change a+b = 0 at ez; omega
  obtain ⟨z,r,hr,he⟩ := eisenstein_cube (conjugates cp odd un) ne e
  obtain ⟨i,j,hz⟩ := rotate z
  change elt a b = mul r (cub z) at he
  rw [hz,cube_elt] at he
  have aux (i j : Int) (hi : a = i*(i-3*j)*(i+3*j)) (hj : b = 3*j*(i-j)*(i+j)) :
      i^2+3*j^2 = c := by
    have hh : (i^2+3*j^2)^3 = c^3 := by rw [← eq,hi,hj]; grind
    exact injective _ _ hh
  rcases remove_unit odd hr he with h|h
  · simp only [elt,Prod.mk.injEq] at h
    exact ⟨i,j,by omega,by omega,aux i j (by omega) (by omega)⟩
  · simp only [elt,Prod.mk.injEq] at h
    exact ⟨-i,-j,by grind,by grind,aux (-i) (-j) (by grind) (by grind)⟩

end Erdos1206.CubeFactors
