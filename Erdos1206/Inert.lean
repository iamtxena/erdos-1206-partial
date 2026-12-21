import Erdos1206.Polar
import Erdos1206.Sieve

/-!
For primes ℓ ≥ 5 congruent to 2 mod 3 the form 3x²+y² is anisotropic.
The reduced slope conic therefore excludes valuation one on either side.
-/
namespace Erdos1206.Inert
open Sieve Slopes Collisions

variable {l a b x y : Nat}

private theorem cop (hl : Prime l) (h : ¬ l ∣ a) : l.Coprime a := by
  apply Nat.gcd_eq_one_iff.mpr
  intro t ht ha
  exact (hl.2 t ht).resolve_right (fun e => h (e ▸ ha))

private theorem cancel (h : l.Coprime a) (e : a*x%l = a*y%l) : x%l = y%l := by
  have aux {i j : Nat} (hij : i ≤ j) (eq : a*i%l = a*j%l) : i%l = j%l := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.mul_add] at eq
    obtain ⟨u,v,hu⟩ := Nat.mod_eq_mod_iff.mp eq
    have dv : l ∣ a*d := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left l v)).mpr
      exact ⟨u,by rw [Nat.mul_comm l]; omega⟩
    obtain ⟨z,hz⟩ := h.dvd_of_dvd_mul_left dv
    rw [hz,Nat.add_mul_mod_self_left]
  rcases Nat.le_total x y with hxy|hyx
  · exact aux hxy e
  · exact (aux hyx e.symm).symm

private theorem product_eq {s t : List Nat} (hp : s.Perm t) : s.prod = t.prod := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.prod_cons,ih]
  | swap => simp only [List.prod_cons]; grind
  | trans _ _ i j => exact i.trans j

theorem fermat (hl : Prime l) (ha : ¬ l ∣ a) : a^(l-1)%l = 1%l := by
  let L := List.range' 1 (l-1)
  let f (i : Nat) := a*i%l
  have ca := cop hl ha
  have hl' := hl.1
  have range (i : Nat) : i ∈ L ↔ 0 < i ∧ i < l := by
    unfold L
    rw [List.mem_range'_1]
    omega
  have nd (i : Nat) (hi : i ∈ L) : ¬ l ∣ i := fun d =>
    Nat.not_le_of_lt ((range i).mp hi).2 (Nat.le_of_dvd ((range i).mp hi).1 d)
  have sub : L.map f ⊆ L := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have ne : a*j%l ≠ 0 := fun h => nd j hj (ca.dvd_of_dvd_mul_left (Nat.dvd_iff_mod_eq_zero.mpr h))
    exact (range _).mpr ⟨Nat.pos_of_ne_zero ne,Nat.mod_lt _ (by omega)⟩
  have nod (s : List Nat) (hs : s ⊆ L) (hd : s.Nodup) : (s.map f).Nodup := by
    induction s with
    | nil => simp
    | cons i s ih =>
      obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hd
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,ih (fun _ h => hs (List.mem_cons_of_mem _ h)) hnd⟩
      intro h
      obtain ⟨j,hj,he⟩ := List.mem_map.mp h
      have hh := cancel ca he
      rw [Nat.mod_eq_of_lt ((range j).mp (hs (List.mem_cons_of_mem _ hj))).2,
        Nat.mod_eq_of_lt ((range i).mp (hs (.head _))).2] at hh
      exact hi (hh ▸ hj)
  have hL : L.Nodup := List.nodup_range'
  have hm := nod L (fun _ h => h) hL
  have perm : (L.map f).Perm L := by
    apply (List.perm_ext_iff_of_nodup hm hL).mpr
    intro i
    refine ⟨fun h => sub h,fun h => ?_⟩
    apply Classical.byContradiction
    intro hn
    have hd := List.nodup_cons.mpr ⟨hn,hm⟩
    have ss : i :: L.map f ⊆ L := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact h
      · exact sub hj
    have := hd.length_le_of_subset ss
    simp at this; omega
  have prod (s : List Nat) : (s.map f).prod%l = (s.prod*a^s.length)%l := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,List.prod_cons,Nat.pow_succ]
      simp only [f] at *
      rw [Nat.mul_mod,ih,Nat.mod_mod,← Nat.mul_mod]
      congr 1
      grind
  have unit (s : List Nat) (hs : s ⊆ L) : l.Coprime s.prod := by
    induction s with
    | nil => simp [Nat.Coprime]
    | cons i s ih =>
      rw [List.prod_cons]
      exact (cop hl (nd i (hs (.head _)))).mul_right (ih (fun _ h => hs (List.mem_cons_of_mem _ h)))
  apply cancel (unit L (fun _ h => h))
  have h := prod L
  rw [product_eq perm,show L.length = l-1 by simp [L]] at h
  rwa [Nat.mul_one,Eq.comm]

theorem cube_inj (hl : Prime l) (hr : l%3 = 2) (h : x^3%l = y^3%l) : x%l = y%l := by
  let k := 2*(l/3)+1
  have he : 3*k = (l-1)*2+1 := by unfold k; omega
  have inv (n : Nat) : (n^3)^k%l = n%l := by
    rw [← Nat.pow_mul,he]
    by_cases hn : l ∣ n
    · rw [Nat.pow_succ,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hn,Nat.mul_zero,Nat.zero_mod]
    · rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod,fermat hl hn,← Nat.pow_mod,
        Nat.one_pow,← Nat.mul_mod,Nat.one_mul]
  rw [← inv x,← inv y,Nat.pow_mod (x^3),h,← Nat.pow_mod]

theorem anisotropic (hl : Prime l) (hb : 5 ≤ l) (hr : l%3 = 2)
    (h : l ∣ 3*x^2+y^2) : l ∣ x ∧ l ∣ y := by
  let u := x+l*y
  let v := u-y
  have hu : v+y = u := Nat.sub_add_cancel (Nat.le_trans
    (Nat.le_mul_of_pos_left y (show 0 < l by omega)) (Nat.le_add_left _ _))
  have hu' : l ∣ 3*u^2+y^2 := by
    obtain ⟨d,hd⟩ := h
    refine ⟨d+6*x*y+3*l*y^2,?_⟩
    unfold u
    grind
  have eq : (v+2*y)^3 = v^3+2*y*(3*u^2+y^2) := by rw [← hu]; grind
  have dv := Nat.dvd_trans hu' (Nat.dvd_mul_left _ (2*y))
  have hc := cube_inj (x := v+2*y) (y := v) hl hr (by
    obtain ⟨d,hd⟩ := dv
    rw [eq,hd,Nat.add_mul_mod_self_left])
  obtain ⟨i,j,hij⟩ := Nat.mod_eq_mod_iff.mp hc
  have d2 : l ∣ 2*y := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left l i)).mpr
    exact ⟨j,by rw [Nat.mul_comm l];omega⟩
  have dy := (hl.split d2).resolve_left (fun f => by have := Nat.le_of_dvd (by decide : 0 < 2) f; omega)
  have dx := (Nat.dvd_add_iff_left (show l ∣ y^2 from
    Nat.dvd_trans dy (by rw [Nat.pow_two]; exact Nat.dvd_mul_left _ _))).mpr h
  have dx' := (hl.split dx).resolve_left (fun f => by have := Nat.le_of_dvd (by decide : 0 < 3) f; omega)
  rw [Nat.pow_two] at dx'
  exact ⟨(hl.split dx').elim id id,dy⟩

private theorem square {p q z : Nat} (hl : Prime l) (hb : 5 ≤ l) (hr : l%3 = 2)
    (hpq : p.Coprime q) (hz : 0 < z)
    (he : p*(3*y^2+(p*z)^2) = q*(3*x^2+(q*z)^2)) (hp : l ∣ p) : l^2 ∣ p := by
  induction z using Nat.strongRecOn generalizing x y with
  | ind z ih =>
    have hq := hpq.coprime_dvd_left hp
    have d := hq.dvd_of_dvd_mul_left (show l ∣ q*(3*x^2+(q*z)^2) by
      rw [← he]; exact Nat.dvd_trans hp (Nat.dvd_mul_right _ _))
    obtain ⟨dx,dz⟩ := anisotropic hl hb hr d
    have dz' := hq.dvd_of_dvd_mul_left dz
    by_cases dy : l ∣ y
    · obtain ⟨i,rfl⟩ := dx
      obtain ⟨j,rfl⟩ := dy
      obtain ⟨k,rfl⟩ := dz'
      have hk := Nat.pos_of_mul_pos_left hz
      have hk' : k < l*k := by have := Nat.mul_lt_mul_of_pos_right hl.1 hk; omega
      apply ih k hk' (x := i) (y := j) hk
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) (show 0 < l by omega))
      grind
    · have h : ¬ l ∣ 3*y^2+(p*z)^2 := fun h => dy (anisotropic hl hb hr h).1
      apply ((cop hl h).pow_left 2).dvd_of_dvd_mul_right
      rw [he]
      exact Nat.dvd_trans (Nat.dvd_add
        (Nat.dvd_trans ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr dx)
          (Nat.dvd_mul_left _ _))
        ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr dz)) (Nat.dvd_mul_left _ _)

/-- The two forbidden local events used by the slope sieve. -/
theorem slope {p h W : Nat} {r : Param} (hs : Slope W p h r)
    (hl : Prime l) (hb : 5 ≤ l) (hr : l%3 = 2) :
    (l ∣ p → l^2 ∣ p) ∧ (l ∣ p-h → l^2 ∣ p-h) := by
  have he := hs.eqn
  have hh : p*(3*(pt r).y^2+(p*(pt r).z)^2) =
      (p-h)*(3*(pt r).x^2+((p-h)*(pt r).z)^2) := by
    have h1 : delta p h+(p-h)^3 = p^3 :=
      Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)
    have h2 := congrArg (· * (pt r).z^2) h1
    unfold Spacing.Eqn at he
    grind
  have hpq : p.Coprime (p-h) := hs.cop
  exact ⟨square hl hb hr hpq hs.bounds.1 hh,square hl hb hr hpq.symm hs.bounds.1 hh.symm⟩

/-- h must have a factorization with both nonconstant factors small.
In the range p and h of order W^(2/3) these are balanced. -/
theorem split_step {p h W : Nat} {r : Param} (hs : Slope W p h r) :
    ∃ i e f : Nat, i ∣ 12 ∧ e ∣ r.v ∧ f ∣ r.w ∧ e ≤ z r ∧ f ≤ z r ∧ h = i*e*f := by
  obtain ⟨⟨hk,_,_,_,_,_,he⟩,hv,hw⟩ := hs.clean.1
  have hd : r.k ∣ 12*r.u*r.v*r.w := by
    have h2 : r.k ∣ 6*r.k*(r.u*r.v+r.u*r.w+r.v*r.w) :=
      Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
    apply (Nat.dvd_add_iff_left h2).mpr
    rw [he]
    exact ⟨r.k^2+3*(r.u^2+r.v^2+r.w^2),by grind⟩
  have hc : h.Coprime (p-h) := by
    apply Nat.gcd_eq_one_iff.mpr
    intro t ht hq
    have := Nat.dvd_add hq ht
    rw [Nat.sub_add_cancel (Nat.le_of_lt hs.lt)] at this
    exact Nat.gcd_eq_one_iff.mp hs.cop t this hq
  have hu : r.u = z r*(p-h) := by rw [Nat.mul_sub,← hs.top,← hs.gap]; omega
  have hvw : h ∣ 12*r.v*r.w := by
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hs.bounds.1
    rwa [← hs.gap,show z r*((p-h)*(12*r.v*r.w)) = 12*r.u*r.v*r.w by rw [hu]; grind]
  obtain ⟨t,f,ht,hf,heq⟩ := Nat.dvd_mul.mp hvw
  obtain ⟨i,e,hi,he,het⟩ := Nat.dvd_mul.mp ht
  have eq : h = i*e*f := by rw [het,heq]
  have ek : e ∣ r.k := by rw [hs.gap,eq];exact ⟨z r*i*f,by grind⟩
  have fk : f ∣ r.k := by rw [hs.gap,eq];exact ⟨z r*(i*e),by grind⟩
  exact ⟨i,e,f,hi,he,hf,Nat.le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk)
    (Nat.dvd_gcd he ek)) hv,Nat.le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk)
    (Nat.dvd_gcd hf fk)) hw,eq⟩

end Erdos1206.Inert
