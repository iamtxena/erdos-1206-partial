import Erdos1206.LiftClasses
import Erdos1206.SharedRanges

/-! Counting signed representations by X²-XY+Y² using the two
Euclidean algorithms of split_pair. For fixed content the choices are
indexed by one ordinary divisor and a unit. -/
namespace Erdos1206.Eisenstein

private theorem units_six : Count (fun u : E => norm u = 1) 6 := by
  refine ⟨[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)],by decide,?_⟩
  rintro ⟨x,y⟩ h
  obtain ⟨a,b⟩ := SharedRanges.norm_lower x y
  rw [h] at a b
  have sm (i : Int) (s : 3*i^2 ≤ 4*1) : i = -1 ∨ i = 0 ∨ i = 1 := by
    have := Int.sq_nonneg (i-2)
    have := Int.sq_nonneg (i+2)
    grind
  rcases sm x a with rfl|rfl|rfl <;> rcases sm y b with rfl|rfl|rfl <;>
    first | decide | exact absurd h (by decide)

variable {n D B : Nat} {H J : E}

/-- A representation J of the same integer as H arises by conjugating a
factor of H and multiplying by a unit. -/
theorem conjugate_factor (nz : H ≠ (0,0)) (eq : norm H = norm J) :
    ∃ L M U, H = mul L M ∧ J = mul U (mul L (bar M)) ∧ norm U = 1 := by
  obtain ⟨a,b,l,m,na,nb,h,j⟩ := split_pair (b := J) (p := 1) (q := 1) (by decide)
    (by decide) nz (by rw [eq])
  refine ⟨mul (bar a) l,m,mul b a,h,?_,by rw [norm_mul,na,nb]; decide⟩
  have e : mul a (mul (bar a) l) = l := by
    rw [← emul_assoc a,emul_comm a (bar a),emul_assoc,emul_bar,na]
    simp [smul]
  rw [j,emul_assoc b a,← emul_assoc a,e,emul_assoc]

private def classAt (H J : E) (d : Nat) :=
  ∃ L M U, H = mul L M ∧ J = mul U (mul L (bar M)) ∧ norm U = 1 ∧ norm L = d

private theorem class_size (nz : H ≠ (0,0)) (pr : Joint H H) (d : Nat) :
    Count (fun J => classAt H J d) 6 := by
  by_cases ex : ∃ J, classAt H J d
  · obtain ⟨_,L,M,_,h,_,_,nl⟩ := ex
    have nL : L ≠ (0,0) := by rintro rfl; apply nz; rw [h]; simp [mul]
    obtain ⟨l,len,cov⟩ := units_six
    refine ⟨l.map (fun v => mul v (mul L (bar M))),by simpa,?_⟩
    rintro J ⟨A,B,U,h',j,nu,na⟩
    obtain ⟨u,n,e⟩ := common_associate pr nL (nl.trans na.symm)
      ⟨_,h⟩ ⟨_,h⟩ ⟨_,h'⟩ ⟨_,h'⟩
    rw [e,emul_comm u L,emul_assoc] at h'
    have m := emul_cancel nL (h.symm.trans h')
    have bm : bar B = mul u (bar M) := by
      rw [m,bar_mul,← emul_assoc u,emul_comm u (bar u),emul_assoc,emul_bar,n]
      simp [smul]
    refine List.mem_map.mpr ⟨mul U (mul u u),cov _ (by dsimp only; rw [norm_mul,norm_mul,nu,n]; decide),?_⟩
    rw [j,e,bm]
    simp only [mul,Prod.mk.injEq]
    constructor <;> grind
  · exact Count.empty fun J h => ex ⟨J,h⟩

theorem primitive_count (pos : 0 < n) (divs : Count (fun d => d ∣ n) D) :
    Count (fun z : E => norm z = n ∧ content z = 1) (D*6) := by
  by_cases ex : ∃ z, norm z = n ∧ content z = 1
  · obtain ⟨z,val,pr⟩ := ex
    have nz : z ≠ (0,0) := by intro e; rw [e] at val; simp [norm] at val; omega
    have j : Joint z z := fun _ h _ => Nat.eq_one_of_dvd_one (pr ▸ dvd_content h)
    apply divs.index (fun d y => classAt z y d)
    · rintro y ⟨v,_⟩
      obtain ⟨L,M,U,e,f,u⟩ := conjugate_factor nz (val.trans v.symm)
      have := congrArg Int.natAbs val
      rw [e,norm_mul,Int.natAbs_mul,Int.natAbs_natCast] at this
      exact ⟨_,⟨_,this.symm⟩,L,M,U,e,f,u,(Int.natAbs_of_nonneg (norm_nn L)).symm⟩
    · exact fun d _ => (class_size nz j d).mono fun _ h => h.2
  · exact Count.empty fun z h => ex ⟨z,h⟩

private theorem strip (z : E) (pos : 0 < n) (hz : norm z = n) :
    ∃ g : Nat, g ∣ n ∧ ∃ a : E, z = smul g a ∧ content a = 1 ∧ norm a = ↑(n/(g*g)) ∧
      0 < n/(g*g) := by
  let g := content z
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := content_dvd z
  have eq : z = smul g (x,y) := Prod.ext hx hy
  have nn := congrArg Int.natAbs hz
  have val : norm z = (g:Int)*g*norm (x,y) := by
    rw [eq]; simp only [norm,smul]; grind
  rw [val,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at nn
  have pg := Nat.pos_of_mul_pos_right (show 0 < g*g*(norm (x,y)).natAbs by omega)
  have cp : g = g * content (x,y) := by
    change content z = _
    rw [eq]
    simp only [content,smul,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]
  refine ⟨g,⟨g*(norm (x,y)).natAbs,by rw [← Nat.mul_assoc]; exact nn.symm⟩,
    (x,y),eq,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right pg)
      (by rw [← cp,Nat.mul_one]),?_,?_⟩
  · rw [← nn,Nat.mul_div_cancel_left _ pg,Int.natAbs_of_nonneg (norm_nn _)]
  · rw [← nn,Nat.mul_div_cancel_left _ pg]
    exact Nat.pos_of_mul_pos_left (by omega : 0 < g*g*(norm (x,y)).natAbs)

/-- No condition on the common gcd of the signed coordinates. -/
theorem norm_count (few : FewDivisors B D) (pos : 0 < n) (le : n ≤ B) :
    Count (fun z : E => norm z = n) (D*(D*6)) := by
  apply (few n pos le).index (fun g z => ∃ a : E, z = smul g a ∧ content a = 1 ∧
    norm a = ↑(n/(g*g)) ∧ 0 < n/(g*g)) (fun z hz => strip z pos hz)
  intro g _
  by_cases p : 0 < n/(g*g)
  · obtain ⟨l,ll,cov⟩ := primitive_count p (few _ p (Nat.le_trans (Nat.div_le_self _ _) le))
    refine ⟨l.map (smul g),by simpa,?_⟩
    rintro z ⟨_,a,rfl,cp,e,_⟩
    exact List.mem_map.mpr ⟨a,cov a ⟨e,cp⟩,rfl⟩
  · exact Count.empty (fun _ h => by obtain ⟨_,_,_,_,_,v⟩ := h; contradiction)

end Erdos1206.Eisenstein
