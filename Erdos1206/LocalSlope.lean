import Erdos1206.PrunedTree

/-!
For t*j = m*a, a is a primitive entry and m the content of a row.
The factor of a carried by j controls the number of dilations at t.
The determinant bounds below concern one projective residue class
on the ternary diagonal conic of a fixed slope.
-/
namespace Erdos1206.PrefixTree.LocalSlope

variable {N t j m a : Nat}

/-- The part of the coordinate left after removing the content. -/
def residual (j m : Nat) := j / Nat.gcd j m

/-- The factor d of t absent from the content must divide the primitive
entry. The quotient is exactly the residual coordinate. -/
theorem split_entry (node : Node N t) (pj : 0 < j) (bj : j ≤ N/t)
    (pm : 0 < m) (eq : t*j = m*a) :
    let g := Nat.gcd t m
    let d := t / g
    m / g = Nat.gcd j m ∧ a = d * residual j m ∧
    j = m / g * residual j m := by
  intro g d
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ node.pos
  have gt : g ∣ t := Nat.gcd_dvd_left t m
  have gm : g ∣ m := Nat.gcd_dvd_right t m
  have co : Nat.Coprime d (m/g) := Nat.coprime_div_gcd_div_gcd pg
  have ee : d*j = m/g*a := by
    apply Nat.eq_of_mul_eq_mul_left pg
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_div_cancel' gt,Nat.mul_div_cancel' gm,eq]
  have dvd : m/g ∣ j := co.symm.dvd_of_dvd_mul_left
    (by rw [ee]; exact Nat.dvd_mul_right _ _)
  have cp := Nat.Coprime.coprime_dvd_left gt (node.rough j pj bj)
  have g' : m/g = Nat.gcd j m := by
    rw [Nat.gcd_comm j,← Nat.mul_div_cancel' gm,cp.gcd_mul_left_cancel,
      Nat.gcd_eq_left dvd,Nat.mul_div_cancel_left _ pg]
  have ma : 0 < m/g := Nat.div_pos (Nat.le_of_dvd pm gm) pg
  have jj : j = m/g * residual j m := by
    unfold residual
    rw [← g',Nat.mul_div_cancel' dvd]
  refine ⟨g',?_,jj⟩
  apply Nat.eq_of_mul_eq_mul_left ma
  rw [← ee,Nat.mul_left_comm,jj.symm]

/-- At fixed t, g and primitive row, the only free parameter m/g is
at most h divided by the residual coordinate. -/
theorem copies (node : Node N t) (pj : 0 < j) (bj : j ≤ N/t) (pm : 0 < m)
    (eq : t*j = m*a) {J : Nat} (p : 0 < J) (large : J ≤ residual j m) :
    m / Nat.gcd t m ≤ (N/t)/J := by
  have e := (split_entry node pj bj pm eq).2.2
  exact (Nat.le_div_iff_mul_le p).mpr (Nat.le_trans
    (Nat.mul_le_mul_left _ large) (by rw [← e]; exact bj))

/-- When all coordinates are identical, every residual coordinate is one. -/
theorem homogeneous (pj : 0 < j) (h : j ∣ m) : residual j m = 1 := by
  rw [residual,Nat.gcd_eq_left h,Nat.div_self pj]

/-- For two slots in increasing order of child length the parts of m
in their coordinates are nested. A strict increase has multiplier
larger than the entire first child. -/
theorem nested_content {u k b : Nat} (T : Node N t) (V : Node N u)
    (len : N/t ≤ N/u) (pj : 0 < j) (bj : j ≤ N/t)
    (pk : 0 < k) (bk : k ≤ N/u) (pm : 0 < m)
    (e : t*j = m*a) (f : u*k = m*b) :
    ∃ c, Nat.gcd k m = Nat.gcd j m * c ∧ (c = 1 ∨ N/t < c) := by
  have hj : Nat.gcd t m * Nat.gcd j m = m := by
    rw [← (split_entry T pj bj pm e).1,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have hk : Nat.gcd u m * Nat.gcd k m = m := by
    rw [← (split_entry V pk bk pm f).1,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have pr : 0 < Nat.gcd j m := Nat.gcd_pos_of_pos_left _ pj
  have co : Nat.Coprime (Nat.gcd j m) (Nat.gcd u m) :=
    Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _)
      (V.rough _ pr (Nat.le_trans (Nat.le_of_dvd pj (Nat.gcd_dvd_left _ _))
        (Nat.le_trans bj len))).symm
  obtain ⟨c,hc⟩ := co.dvd_of_dvd_mul_left
    (show Nat.gcd j m ∣ Nat.gcd u m * Nat.gcd k m by rw [hk]; exact Nat.gcd_dvd_right _ _)
  refine ⟨c,hc,?_⟩
  rcases Nat.lt_or_ge (N/t) c with h|h
  · exact Or.inr h
  have pc := Nat.pos_of_mul_pos_left (show 0 < Nat.gcd j m * c by
    rw [← hc]; exact Nat.gcd_pos_of_pos_left _ pk)
  have dvd : c ∣ Nat.gcd t m := by
    refine ⟨Nat.gcd u m,Nat.eq_of_mul_eq_mul_right pr ?_⟩
    rw [hj]
    apply hk.symm.trans
    rw [hc]
    ac_rfl
  exact Or.inl ((T.rough _ pc h).symm.eq_one_of_dvd
    (Nat.dvd_trans dvd (Nat.gcd_dvd_left _ _)))

/-- Dividing both coordinate and content by a common divisor and
then multiplying by a positive integer leaves the residual unchanged. -/
theorem rescale_residual {D v : Nat} (dk : D ∣ j) (dm : D ∣ m) (pd : 0 < D) (pv : 0 < v) :
    residual (j/D*v) (m/D*v) = residual j m := by
  have eq (x y w : Nat) (pw : 0 < w) : residual (x*w) (y*w) = residual x y := by
    rw [residual,Nat.gcd_mul_right,Nat.mul_div_mul_right _ _ pw,residual]
  rw [eq _ _ _ pv,← eq (j/D) (m/D) D pd,Nat.div_mul_cancel dk,Nat.div_mul_cancel dm]

/-- At the shortest slot j, D divides the coordinate and is coprime to
the residual. Every replacement v in [1,D] then gives an integral slot
in every other block, with unchanged primitive entry and residual. -/
theorem parallel_slot {u k b D : Nat} (T : Node N t) (V : Node N u)
    (len : N/t ≤ N/u) (pj : 0 < j) (bj : j ≤ N/t)
    (pk : 0 < k) (bk : k ≤ N/u) (pm : 0 < m)
    (e : t*j = m*a) (f : u*k = m*b)
    (dj : D ∣ j) (co : D.Coprime (residual j m)) :
    D ∣ m ∧ D ∣ k ∧ ∀ v, 0 < v → v ≤ D →
      0 < k/D*v ∧ k/D*v ≤ N/u ∧ u*(k/D*v) = m/D*v*b ∧
        residual (k/D*v) (m/D*v) = residual k m := by
  have pd := Nat.pos_of_dvd_of_pos dj pj
  have dg : D ∣ Nat.gcd j m := co.dvd_of_dvd_mul_right
    (by rw [residual,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]; exact dj)
  obtain ⟨c,hc,_⟩ := nested_content T V len pj bj pk bk pm e f
  have dm := Nat.dvd_trans dg (Nat.gcd_dvd_right _ _)
  have dk : D ∣ k := Nat.dvd_trans (Nat.dvd_trans dg ⟨c,hc⟩) (Nat.gcd_dvd_left _ _)
  refine ⟨dm,dk,fun v pv hv => ⟨Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd pk dk) pd) pv,
    Nat.le_trans (Nat.mul_le_mul_left _ hv) (Nat.le_trans (Nat.div_mul_le_self k D) bk),
    ?_,rescale_residual dk dm pd pv⟩⟩
  have r : u*(k/D) = m/D*b := by
    apply Nat.eq_of_mul_eq_mul_right pd
    rw [Nat.mul_assoc,Nat.div_mul_cancel dk,Nat.mul_right_comm (m/D),Nat.div_mul_cancel dm,f]
  rw [← Nat.mul_assoc,r,Nat.mul_right_comm]

theorem coordinate_gap {u k b : Nat} (T : Node N t) (V : Node N u)
    (len : N/t ≤ N/u) (pj : 0 < j) (bj : j ≤ N/t)
    (pk : 0 < k) (bk : k ≤ N/u) (pm : 0 < m)
    (e : t*j = m*a) (f : u*k = m*b) :
    j * residual k m = k * residual j m ∨ N/t * j < k * residual j m := by
  obtain ⟨c,hc,h⟩ := nested_content T V len pj bj pk bk pm e f
  have a1 : Nat.gcd j m * residual j m = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have a2 : Nat.gcd k m * residual k m = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eq : k * residual j m = (c * j) * residual k m := by
    calc
      _ = ((Nat.gcd j m * c) * residual k m) * residual j m := by rw [← hc,a2]
      _ = (c * (Nat.gcd j m * residual j m)) * residual k m := by ac_rfl
      _ = _ := by rw [a1]
  rw [eq]
  rcases h with rfl|h
  · exact Or.inl (by rw [Nat.one_mul])
  have r : 0 < residual k m := Nat.pos_of_mul_pos_left (by rw [a2]; exact pk)
  exact Or.inr (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h pj)
    (Nat.le_mul_of_pos_right _ r))

/-- Away from the bottom of [1,N], a short residual at the shortest
child fixes the content factor at every slot in this length range.
There is no bound required on the second residual. -/
theorem common_multiplier {u k b D J : Nat} (T : Node N t) (V : Node N u)
    (len : N/t ≤ N/u) (pj : 0 < j) (bj : j ≤ N/t)
    (pk : 0 < k) (bk : k ≤ N/u) (pm : 0 < m)
    (e : t*j = m*a) (f : u*k = m*b)
    (big : N ≤ D * (t*j)) (small : residual j m ≤ J)
    (band : N/u * J * D ≤ N/t * (N/t)) :
    Nat.gcd k m = Nat.gcd j m ∧ k = Nat.gcd j m * residual k m := by
  have size : N/t ≤ D*j := by
    apply Nat.le_of_mul_le_mul_left _ T.pos
    exact Nat.le_trans (Nat.mul_div_le _ _) (by rw [Nat.mul_left_comm]; exact big)
  have pd : 0 < D := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le pj (Nat.le_trans bj size))
  have bound : k * residual j m ≤ N/t * j := by
    apply Nat.le_of_mul_le_mul_right _ pd
    calc
      _ ≤ N/u * J * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul bk small)
      _ ≤ N/t * (N/t) := band
      _ ≤ N/t * (D*j) := Nat.mul_le_mul_left _ size
      _ = _ := by ac_rfl
  have r := (coordinate_gap T V len pj bj pk bk pm e f).resolve_right (Nat.not_lt.mpr bound)
  have a1 : Nat.gcd j m * residual j m = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have a2 : Nat.gcd k m * residual k m = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have g : Nat.gcd k m = Nat.gcd j m := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (show 0 < Nat.gcd k m *
      residual k m by rw [a2]; exact pk))
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (show 0 < Nat.gcd j m *
      residual j m by rw [a1]; exact pj))
    rw [a2,← r,Nat.mul_right_comm,a1]
  exact ⟨g,by rw [← g,a2]⟩

noncomputable section
open Half

/-- Each child can use a separate list of residual coordinates. The same
divisor pays for all primitive rows and all dilations naming it. -/
def cover (N : Nat) (L : Nat → List Nat) :=
  (children N).flatMap fun t =>
    (L t).flatMap fun b => (List.range' 1 (N/t/b)).map fun i => t*(i*b)

theorem covered (ht : t ∈ children N) (pj : 0 < j) (bj : j ≤ N/t)
    (pm : 0 < m) (eq : t*j = m*a) {L : Nat → List Nat}
    (listed : residual j m ∈ L t) : t*j ∈ cover N L := by
  have e := (split_entry (mem_children.mp ht).1 pj bj pm eq).2.2
  have pi : 0 < m/Nat.gcd t m := Nat.pos_of_mul_pos_right (e ▸ pj)
  have pb : 0 < residual j m := Nat.pos_of_mul_pos_left (e ▸ pj)
  have h := (Nat.le_div_iff_mul_le pb).mpr (show m/Nat.gcd t m * residual j m ≤ N/t by
    rw [← e]; exact bj)
  exact List.mem_flatMap.mpr ⟨t,ht,List.mem_flatMap.mpr ⟨_,listed,List.mem_map.mpr
    ⟨_,List.mem_range'_1.mpr ⟨pi,show m/Nat.gcd t m < 1+N/t/residual j m by omega⟩,
      congrArg (t*·) e.symm⟩⟩⟩

theorem cover_length (N : Nat) (L : Nat → List Nat) :
    (cover N L).length = sum (children N) (fun t => sum (L t) (fun b => N/t/b)) := by
  simp only [cover,List.length_flatMap,List.length_map,List.length_range',sum]

theorem cover_bound {L : Nat → List Nat} {J K : Nat}
    (budget : ∀ t ∈ children N, J * sum (L t) (fun b => N/t/b) ≤ K * (N/t)) :
    J * (cover N L).length ≤ K*N := by
  rw [cover_length,← Half.mul]
  apply Nat.le_trans _ (Nat.mul_le_mul_left K (volume_le N))
  rw [volume,← Half.mul]
  exact Half.mono budget

theorem short_lists {L : Nat → List Nat} {J K : Nat}
    (budget : ∀ t ∈ children N, (L t).length ≤ K ∧ ∀ b ∈ L t, J ≤ b) :
    J * (cover N L).length ≤ K*N := by
  apply cover_bound
  intro t ht
  obtain ⟨len,large⟩ := budget t ht
  rw [← Half.mul]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (N/t) len)
  rw [← Half.const]
  apply Half.mono
  intro b hb
  exact Nat.le_trans (Nat.mul_le_mul_right _ (large b hb)) (Nat.mul_div_le _ _)

end

section Conic
variable {A B C l x y z u v w r s t : Int}

def det (x y z u v w r s t : Int) :=
  x*(v*t-w*s) - y*(u*t-w*r) + z*(u*s-v*r)

def onCone (A B C x y z : Int) := A*x^2 + B*y^2 + C*z^2 = 0

/-- Even at a singular reduction the two projective differences in each
of the other rows give a square. The factor x is a unit in the chart. -/
theorem square_det (a : l ∣ x*v-u*y) (b : l ∣ x*w-u*z)
    (c : l ∣ x*s-r*y) (d : l ∣ x*t-r*z) :
    l^2 ∣ x * det x y z u v w r s t := by
  rw [show l^2 = l*l by grind,show x * det x y z u v w r s t =
      (x*v-u*y)*(x*t-r*z) - (x*w-u*z)*(x*s-r*y) by unfold det; grind]
  exact Int.dvd_sub (Int.mul_dvd_mul a d) (Int.mul_dvd_mul b c)

/-- The first variation at a point of the conic vanishes modulo l². -/
theorem tangent (p : onCone A B C x y z) (q : onCone A B C u v w)
    (a : l ∣ x*v-u*y) (b : l ∣ x*w-u*z) :
    l^2 ∣ 2*u*(B*y*(x*v-u*y) + C*z*(x*w-u*z)) := by
  have eq : 2*u*(B*y*(x*v-u*y) + C*z*(x*w-u*z)) =
      -(B*((x*v-u*y)*(x*v-u*y)) + C*((x*w-u*z)*(x*w-u*z))) := by
    unfold onCone at p q
    grind
  rw [eq,Int.dvd_neg,show l^2 = l*l by grind]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.mul_dvd_mul a a))
    (Int.dvd_mul_of_dvd_right (Int.mul_dvd_mul b b))

/-- At a nonsingular projective point use a nonzero partial derivative
2*B*y in the chart. All factors multiplying the determinant are units
modulo the prime in this application. -/
theorem cube_det (p : onCone A B C x y z) (q : onCone A B C u v w)
    (h : onCone A B C r s t) (a : l ∣ x*v-u*y) (b : l ∣ x*w-u*z)
    (c : l ∣ x*s-r*y) (d : l ∣ x*t-r*z) :
    l^3 ∣ 2*B*y*x*u*r * det x y z u v w r s t := by
  have one := Int.mul_dvd_mul (tangent p q a b) (Int.dvd_mul_of_dvd_right (b := r) d)
  have two := Int.mul_dvd_mul (tangent p h c d) (Int.dvd_mul_of_dvd_right (b := u) b)
  rw [show (3 : Nat) = 2+1 by rfl, Int.pow_succ]
  rw [show 2*B*y*x*u*r * det x y z u v w r s t =
      2*u*(B*y*(x*v-u*y) + C*z*(x*w-u*z))*(r*(x*t-r*z)) -
      2*r*(B*y*(x*s-r*y) + C*z*(x*t-r*z))*(u*(x*w-u*z)) by unfold det; grind]
  exact Int.dvd_sub one two

end Conic
end Erdos1206.PrefixTree.LocalSlope
