import Erdos1206.Modulus
import Erdos1206.Reduced

/-! Terminating reduction on a basis of the kernel, with integrality,
discriminant and global minimality of the first coefficient. -/

namespace Erdos1206.Eisenstein

variable {p q m : Nat} {a b u v : E}

def cross (Q : E → Int) (u v : E) := Q (add u v) - Q u - Q v

theorem height_lin (p q : Nat) (a b u v w : E) :
    let Q := height p q a b
    Q (lin u v w) = Q u*w.1^2 + cross Q u v*w.1*w.2 + Q v*w.2^2 := by
  simp only [cross,height,real2,spin,lin,smul,add,mul,norm]
  grind

private theorem shear (p q : Nat) (a b u v : E) (k : Int) :
    let Q := height p q a b
    cross Q u (lin u v (-k,1)) = cross Q u v - 2*Q u*k := by
  dsimp only
  unfold cross
  rw [show add u (lin u v (-k,1)) = lin u v (1-k,1) by
    simp only [lin,add,smul,Prod.mk.injEq]; constructor <;> grind]
  rw [height_lin,height_lin]
  simp only [cross]
  grind

private theorem nonzero_left (hm : 0 < m) (e : det u v = m) : u ≠ (0,0) := by
  intro h; simp [h,det] at e; omega

private theorem descend (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q)
    (lt : q < p) (hm : 0 < m) (u v : E) (hu : Div m (T p q a b u))
    (hv : Div m (T p q a b v)) (de : det u v = m) :
    let Q := height p q a b
    ∃ x y, Div m (T p q a b x) ∧ Div m (T p q a b y) ∧ det x y = m ∧
      -Q x ≤ cross Q x y ∧ cross Q x y ≤ Q x ∧ Q x ≤ Q y := by
  let Q := height p q a b
  have pos : 0 < Q u := height_positive ha hb lt (nonzero_left hm de)
  obtain ⟨k,hk⟩ := nearest (cross Q u v) (by omega : 0 < 2*Q u)
  let w := lin u v (-k,1)
  have span : ∀ z, Div m (T p q a b z) ↔ ∃ r, z = lin u v r :=
    kernel_span (fun _ => primitive ha hb cop) hm hu hv de
  have hw := (span w).mpr ⟨_,rfl⟩
  have ew : det u w = m := by
    simp only [det,w,lin,add,smul] at de ⊢
    grind
  by_cases le : Q u ≤ Q w
  · have eq : cross Q u w = cross Q u v - 2*Q u*k := shear p q a b u v k
    have h1 : -Q u ≤ cross Q u w := by omega
    have h2 : cross Q u w ≤ Q u := by omega
    exact ⟨u,w,hu,hw,ew,h1,h2,le⟩
  · have h' := (span (lin u v (-1,0))).mpr ⟨_,rfl⟩
    have d' : det w (lin u v (-1,0)) = m := by
      simp only [det,lin,add,smul] at ew ⊢
      grind
    have pos' : 0 < Q w := height_positive ha hb lt (nonzero_left hm d')
    exact descend ha hb cop lt hm w _ hw h' d'
termination_by (height p q a b u).natAbs
decreasing_by change (Q w).natAbs < (Q u).natAbs; omega

/-- For every divisor, not just for the minimizing one, exhibit a
basis on which the integral form is reduced, and certify its minimum. -/
theorem reduced_basis (ha : norm a = p) (hb : norm b = q) (cop : p.Coprime q)
    (lt : q < p) (hm : 0 < m) (hd : (m:Int) ∣ (p:Int)^3-(q:Int)^3) :
    let Q := height p q a b
    ∃ (x y : E) (A B D : Int), det x y = m ∧
      (∀ z, Div m (T p q a b z) ↔ ∃ w, z = lin x y w) ∧
      (∀ w : E, Q (lin x y w) = m*(A*w.1^2+B*w.1*w.2+D*w.2^2)) ∧
      0 < A ∧ -A ≤ B ∧ B ≤ A ∧ A ≤ D ∧
      4*A*D-B^2 = 12*p*((p:Int)^3-(q:Int)^3) ∧
      A^2 ≤ 4*p*((p:Int)^3-(q:Int)^3) ∧ Q x = m*A ∧
      ∀ z, Div m (T p q a b z) → z ≠ (0,0) → Q x ≤ Q z := by
  intro Q
  obtain ⟨u,v,e,span⟩ := lattice_basis ha hb cop hm hd
  have hu := (span u).mpr ⟨(1,0),by simp [lin,smul,add]⟩
  have hv := (span v).mpr ⟨(0,1),by simp [lin,smul,add]⟩
  obtain ⟨x,y,hx,hy,de,h1,h2,h3⟩ := descend ha hb cop lt hm u v hu hv e
  have sp : ∀ z, Div m (T p q a b z) ↔ ∃ r, z = lin x y r :=
    kernel_span (fun _ => primitive ha hb cop) hm hx hy de
  have hxy := (sp (add x y)).mpr ⟨(1,1),by simp [lin,smul,add]⟩
  obtain ⟨A,hA⟩ := height_dvd ha hb hx
  obtain ⟨D,hD⟩ := height_dvd ha hb hy
  obtain ⟨B,hB⟩ : (m:Int) ∣ cross Q x y :=
    Int.dvd_sub (Int.dvd_sub (height_dvd ha hb hxy) (height_dvd ha hb hx)) (height_dvd ha hb hy)
  have pos := height_positive ha hb lt (nonzero_left hm de)
  have pm : 0 < (m:Int) := by omega
  change cross (height p q a b) x y = _ at hB
  rw [hB,hA] at h1 h2
  rw [hA,hD] at h3
  rw [hA] at pos
  have al := Int.pos_of_mul_pos_right pos (by omega)
  have bl := Int.le_of_mul_le_mul_left (by rw [Int.mul_neg]; exact h1 :
    (m:Int)*(-A) ≤ m*B) pm
  have bh := Int.le_of_mul_le_mul_left h2 pm
  have ad := Int.le_of_mul_le_mul_left h3 pm
  have disc : 4*A*D-B^2 = 12*p*((p:Int)^3-(q:Int)^3) := by
    have d := discriminant ha hb x y
    dsimp only at d
    unfold cross at hB
    rw [hB,hA,hD,de] at d
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos pm pm))
    clear h1 h2 h3 pos al bl bh ad hA hB hD
    grind
  have ev (w : E) : Q (lin x y w) = m*(A*w.1^2+B*w.1*w.2+D*w.2^2) := by
    unfold Q
    rw [height_lin,hA,hB,hD]
    grind
  refine ⟨x,y,A,B,D,de,sp,ev,al,bl,bh,ad,disc,Reduced.reduced_first_le bl bh ad disc,
    hA,?_⟩
  intro z hz hn
  obtain ⟨w,rfl⟩ := (sp z).mp hz
  have hw : w ≠ (0,0) := by intro h; simp [h,lin,smul,add] at hn
  rw [ev,show Q x = m*A from hA]
  exact Int.mul_le_mul_of_nonneg_left (Reduced.reduced_min bl bh ad hw) (by omega)

end Erdos1206.Eisenstein
