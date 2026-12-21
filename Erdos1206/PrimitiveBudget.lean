import Erdos1206.FactorBudget

/-! Primitive rows certify every nontrivial subfactor. They therefore
permit a single recursive call, of strictly smaller product, even at a
composite scale. The full family gives a necessary and sufficient test. -/
namespace Erdos1206.PrefixTree.PrimeEscape
open Sieve Collisions RowExcess PrimeCoupling
variable {N a b d r v : Nat}

/-- A roughness obstruction or a primitive row. -/
def Ticket (a b : Nat) :=
  1 < a ∧ (a*a ≤ b ∨ ∃ q : Quad, q.b = b ∧ Rotation.gcd q = 1 ∧ Cert a q)

theorem Ticket.valid (h : Ticket a b) (hv : 1 < v) (dv : v ∣ a) : Valid v b := by
  obtain ⟨ha,rough|⟨q,rfl,pr,g,x,hx,y,hy,ne,dx,dy,_⟩⟩ := h
  · have le := Nat.le_of_dvd (show 0 < a by omega) dv
    exact Or.inl (Nat.le_trans (Nat.mul_le_mul le le) rough)
  right
  intro closed
  have hits := closed q g x hx y hy ne (Nat.dvd_trans dv dx) (Nat.dvd_trans dv dy)
  have div : v ∣ Rotation.gcd q := by
    rw [Rotation.gcd,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
    exact ⟨⟨hits _ (by simp [support]), hits _ (by simp [support])⟩,
      hits _ (by simp [support]), hits _ (by simp [support])⟩
  rw [pr] at div
  exact Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one div) hv

theorem peel (ticket : Ticket a b) (le : r*b ≤ N) (ran : 0 < r*a ∧ r*a ≤ N) :
    r*a ∈ outside N ↔ r ∈ outside N := by
  refine ⟨fun h => outside_down h (Nat.pos_of_mul_pos_right ran.1) (Nat.dvd_mul_right _ _),?_⟩
  intro sub
  refine mem_outside.mpr ⟨ran.1,ran.2,?_⟩
  intro t ht dv
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp dv
  have node := (mem_children.mp ht).1
  have pj := Nat.pos_of_mul_pos_left node.pos
  have h1 : j ≠ 1 := by
    rintro rfl
    exact (mem_outside.mp sub).2.2 _ ht (by simpa using hi)
  have lt : 1 < j := by omega
  exact exclude_factor lt (ticket.valid lt hj) (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_mul_pos_right ran.1) hi)) le) node

/-- A non-sealed scale supplies a primitive ticket with the exact
ambient budget, retaining the incomplete last interval. -/
theorem exists_row_ticket (pd : 0 < d) (bad : ¬Sealed N d) :
    ∃ r a b, d = r*a ∧ Ticket a b ∧ r*b ≤ N := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro q g x hx y hy ne dx dy z hz
  let m := Rotation.gcd q
  have pm : 0 < m := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ g.1)
  let f := Dilation.divide m q
  have eq : Narrow.dil m f = q := Dilation.restore rfl
  have e : support q = (support f).map (m*·) := congrArg support eq.symm
  obtain ⟨⟨i,j,k,o,vb,sum⟩,pr⟩ := (Dilation.dilate_iff pm N f).mp
    (by rw [eq]; exact ⟨g,rfl⟩)
  let r := Nat.gcd d m
  let a := d/r
  have pos : 0 < r := Nat.gcd_pos_of_pos_left m pd
  have shift : r*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have lift (u : Nat) : d ∣ m*u ↔ a ∣ u := by
    constructor
    · intro h
      apply (Nat.coprime_div_gcd_div_gcd (show 0 < Nat.gcd d m from pos)).dvd_of_dvd_mul_left
      apply Nat.dvd_of_mul_dvd_mul_left pos
      rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right d m),
        Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)]
      exact h
    intro h
    rw [← shift]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right d m) h
  rw [e] at hx hy hz
  obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
  obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hy
  obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hz
  apply (lift Z).mpr
  apply Classical.byContradiction
  intro nz
  have pa := Nat.pos_of_mul_pos_left (show 0 < r*a by rwa [shift])
  have one : a ≠ 1 := fun e => nz (by rw [e]; exact Nat.one_dvd _)
  have cert : Cert a f := ⟨⟨i,j,k,o,Nat.le_refl _,sum⟩,X,hX,Y,hY,
    fun h => ne (congrArg (m*·) h),(lift X).mp dx,(lift Y).mp dy,Z,hZ,nz⟩
  have left := (Nat.le_div_iff_mul_le pm).mp vb
  rw [Nat.mul_comm] at left
  exact no ⟨r,a,f.b,shift.symm,⟨by omega,Or.inr ⟨f,rfl,pr,cert⟩⟩,
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd pm (Nat.gcd_dvd_right d m))) left⟩

theorem exists_ticket (ran : 0 < d ∧ d ≤ N) (bad : ¬Node N d) :
    ∃ r a b, d = r*a ∧ Ticket a b ∧ r*b ≤ N := by
  by_cases h : Sealed N d
  · apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨ran.1,ran.2,?_,h⟩
    intro i pi hi
    let a := Nat.gcd d i
    have pos : 0 < a := Nat.gcd_pos_of_pos_left i ran.1
    change a = 1
    apply Classical.byContradiction
    intro ne
    obtain ⟨r,rr⟩ := (show a ∣ d from Nat.gcd_dvd_left d i)
    rw [Nat.mul_comm] at rr
    refine no ⟨r,a,a*a,rr,⟨by omega,Or.inl (Nat.le_refl _)⟩,?_⟩
    rw [← Nat.mul_assoc,← rr,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le ran.1).mp (Nat.le_trans
      (Nat.le_of_dvd pi (Nat.gcd_dvd_right d i)) hi)
  exact exists_row_ticket ran.1 h

theorem outside_step (hd : 1 < d) (le : d ≤ N) :
    d ∈ outside N ↔ ∃ r a b, d = r*a ∧ Ticket a b ∧ r*b ≤ N ∧ r ∈ outside N := by
  constructor
  · intro h
    have bad : ¬Node N d := by
      intro node
      obtain ⟨t,child,dv⟩ := node.parent_child hd
      exact (mem_outside.mp h).2.2 t (mem_children.mpr child) dv
    obtain ⟨r,a,b,rfl,ticket,cost⟩ := exists_ticket ⟨by omega,le⟩ bad
    exact ⟨r,a,b,rfl,ticket,cost,(peel ticket cost ⟨by omega,le⟩).mp h⟩
  rintro ⟨r,a,b,rfl,ticket,cost,sub⟩
  exact (peel ticket cost ⟨by omega,le⟩).mpr sub

theorem lifted_pair (low : r*1017316 ≤ N) (sub : r ∈ outside N) :
    r*112283 ∈ outside N := by
  have pr := (mem_outside.mp sub).1
  have tk : Ticket 112283 1017316 :=
    ⟨by decide,Or.inr ⟨⟨540029,1017316,785981,898264⟩,rfl,by decide,by decide⟩⟩
  exact (peel tk low ⟨Nat.mul_pos pr (by decide),
    Nat.le_trans (Nat.mul_le_mul_left r (by decide)) low⟩).mpr sub

def value (L : List (Nat × Nat)) := (L.map Prod.fst).prod

/-- Tickets are listed in the order they are removed, unlike the stored
prime list of 'budget'. Include the product to enforce the ambient range. -/
def threshold : List (Nat × Nat) → Nat
  | [] => 1
  | (a,b) :: L => max (value L * max a b) (threshold L)

def Certified (N d : Nat) :=
  ∃ L, value L = d ∧ (∀ t ∈ L, Ticket t.1 t.2) ∧ threshold L ≤ N

theorem certified_iff : Certified N d ↔ d ∈ outside N := by
  constructor
  · rintro ⟨L,rfl,good,h⟩
    induction L with
    | nil =>
      exact mem_outside.mpr ⟨Nat.zero_lt_one,h,fun t ht dv =>
        Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one dv) (mem_children.mp ht).2.1⟩
    | cons t L ih =>
      obtain ⟨a,b⟩ := t
      obtain ⟨le,k⟩ := Nat.max_le.mp h
      have sub := ih (fun s hs => good s (.tail _ hs)) k
      have tk : Ticket a b := good (a,b) (.head _)
      have bound {x} (hx : x ≤ max a b) := Nat.le_trans (Nat.mul_le_mul_left (value L) hx) le
      rw [show value ((a,b)::L) = value L*a by simp [value,Nat.mul_comm]]
      exact (peel tk (bound (Nat.le_max_right _ _)) ⟨Nat.mul_pos (mem_outside.mp sub).1
        (Nat.lt_trans Nat.zero_lt_one tk.1),bound (Nat.le_max_left _ _)⟩).mpr sub
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h
    obtain ⟨pd,le,_⟩ := mem_outside.mp h
    by_cases one : d = 1
    · exact ⟨[],one.symm,by simp,by simpa [threshold,one] using le⟩
    obtain ⟨r,a,b,rfl,tk,cost,sub⟩ := (outside_step (by omega) le).mp h
    have lt := Nat.mul_lt_mul_of_pos_left tk.1 (mem_outside.mp sub).1
    obtain ⟨L,e,g,c⟩ := ih r (by omega) sub
    refine ⟨(a,b)::L,?_,?_,Nat.max_le.mpr ⟨?_,c⟩⟩
    · change a * value L = _
      rw [e,Nat.mul_comm]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hs
      · exact tk
      exact g t hs
    rw [e]
    rcases Nat.le_total a b with k|k
    · rwa [Nat.max_eq_right k]
    rwa [Nat.max_eq_left k]

theorem certified_bound {D : List Nat} (Y : Nat → Nat)
    (nd : D.Nodup) (cert : ∀ d ∈ D, Certified N d)
    (cut : ∀ d ∈ D, Y d ≤ N ∧ FiniteSlices.RoughPart (Y d - 1) d) :
    Half.sum D (fun d => gain (Y d) (N/d)) ≤ loss best N :=
  outside_bound Y nd (fun d hd => certified_iff.mp (cert d hd)) cut

end Erdos1206.PrefixTree.PrimeEscape
