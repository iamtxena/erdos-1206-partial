import Erdos1206.RoughSums

/-!
Finite density of rough integers. A period containing every small prime
has at least a constant times 1/log Y of its entries Y-rough. Count
integers with a bounded smooth part using FiniteSlices.big_tail. No
prime number estimates or limit operations are needed.
-/

namespace Erdos1206.RoughFrequency
open Sieve Density FiniteSlices Classical

def Period (y D : Nat) := ∀ p, Prime p → p ≤ y → p ∣ D

noncomputable def freq (y D : Nat) := (points (RoughPart y) D).length

variable {y D E N j m : Nat}

theorem common (K : Nat) : ∃ D, 0 < D ∧ ∀ x, 0 < x → x ≤ K → x ∣ D := by
  induction K with
  | zero => exact ⟨1,by decide,by omega⟩
  | succ K ih =>
    obtain ⟨D,hd,h⟩ := ih
    refine ⟨(K+1)*D,Nat.mul_pos (Nat.succ_pos _) hd,fun x hx hb => ?_⟩
    by_cases e : x = K+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (h x hx (by omega)) (Nat.dvd_mul_left _ _)

theorem Period.mul (hd : Period y D) (t : Nat) : Period y (t*D) :=
  fun p hp h => Nat.dvd_trans (hd p hp h) (Nat.dvd_mul_left _ _)

theorem Period.shift (hd : Period y D) (x : Nat) :
    RoughPart y (D+x) ↔ RoughPart y x := by
  constructor
  · intro h p hp dv
    apply Nat.lt_of_not_ge
    intro le
    exact Nat.not_lt_of_ge le (h p hp (Nat.dvd_add (hd p hp le) dv))
  · intro h p hp dv
    apply Nat.lt_of_not_ge
    intro le
    exact Nat.not_lt_of_ge le (h p hp ((Nat.dvd_add_iff_right (hd p hp le)).mpr dv))

theorem freq_add (hd : Period y D) (E : Nat) :
    freq y (D+E) = freq y D + freq y E := by
  unfold freq points
  rw [← List.range'_append,Nat.one_mul,Nat.add_comm 1 D,← List.map_add_range',
    List.filter_append,List.length_append,List.filter_map,List.length_map]
  congr 1
  apply congrArg List.length
  exact List.filter_congr (fun x _ => by simp only [Function.comp_apply,hd.shift])

theorem freq_mul (hd : Period y D) (t : Nat) : freq y (t*D) = t*freq y D := by
  induction t with
  | zero => simp [freq,points]
  | succ t ih => rw [Nat.succ_mul,Nat.succ_mul,freq_add (hd.mul t),ih]

theorem freq_mono (h : D ≤ E) (y : Nat) : freq y D ≤ freq y E := by
  apply (nodup _ _).length_le_of_subset
  intro x hx
  obtain ⟨a,b,c⟩ := Density.mem.mp hx
  exact Density.mem.mpr ⟨a,Nat.le_trans b h,c⟩

private theorem harmonic (hd : ∀ u, 0 < u → u ≤ 2^j → Period y (N/u) ∧ u ∣ N) :
    ((List.range' 1 (2^j)).map (fun u => freq y (N/u))).sum ≤ (j+1)*freq y N := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := ih fun u hu h => hd u hu (Nat.le_trans h
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))
    have hh := hd (2^j) (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
    have top := freq_mul hh.1 (2^j)
    rw [Nat.mul_div_cancel' hh.2] at top
    have bd (L : List Nat) (hl : ∀ u ∈ L, 2^j ≤ u) :
        (L.map (fun u => freq y (N/u))).sum ≤ L.length * freq y (N/2^j) := by
      induction L with
      | nil => simp
      | cons a L ind =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
        refine Nat.add_le_add (ind (fun u hu => hl _ (List.mem_cons_of_mem _ hu))) (freq_mono ?_ _)
        apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr
        exact Nat.le_trans (Nat.mul_le_mul_left _ (hl _ (.head _))) (Nat.div_mul_le_self _ _)
    rw [Nat.pow_succ,Nat.mul_two,← List.range'_append,List.map_append,List.sum_append,
      Nat.succ_mul (j+1)]
    apply Nat.add_le_add step
    have e := bd (List.range' (1+1*2^j) (2^j)) (fun u hu => by
      have := List.mem_range'_1.mp hu; omega)
    rwa [List.length_range',← top] at e

/-- A lower bound in any period, even when D is smaller than the
cutoff used for the smooth-part tail estimate. -/
theorem period_bound (hp : 0 < D) (hd : Period y D) (hm : 0 < m) (hy : y ≤ 2^(16*m)) :
    D ≤ 1026*m*freq y D := by
  let Y := 2^(16*m)
  let H := 2^(128*m*4)
  obtain ⟨T,ht,dv⟩ := common H
  let t := Y*Y*T
  let X := t*D
  have py : 0 < Y := Nat.two_pow_pos _
  have pt : 0 < t := Nat.mul_pos (Nat.mul_pos py py) ht
  have le : Y*Y ≤ X := Nat.le_trans (Nat.le_mul_of_pos_right _ ht) (Nat.le_mul_of_pos_right _ hp)
  have ph : ∀ u, 0 < u → u ≤ H → Period y (X/u) ∧ u ∣ X := by
    intro u hu hb
    have d := Nat.dvd_trans (dv u hu hb) (Nat.dvd_mul_left T (Y*Y))
    obtain ⟨v,hv⟩ := d
    have eq : X = u*(v*D) := by change t*D = _; rw [show t = u*v from hv,Nat.mul_assoc]
    rw [eq,Nat.mul_div_cancel_left _ hu]
    exact ⟨hd.mul v,Nat.dvd_mul_right _ _⟩
  let V := (List.range' 1 H).flatMap (fun u => (points (RoughPart y) (X/u)).map (u * ·))
  have sub : List.range' 1 X ⊆ points (Spike Y) X ++ points (Big Y H) X ++ V := by
    intro x hx
    obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hx
    by_cases h : Spike Y x
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (Density.mem.mpr ⟨hl,by omega,h⟩))))
    obtain ⟨d,u,rfl,hr,hs⟩ := FiniteSlices.split Y hl
    by_cases b : H < u
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (Density.mem.mpr ⟨hl,by omega,h,u,Nat.dvd_mul_left _ _,hs,b⟩))))
    have up := Nat.pos_of_mul_pos_left hl
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨u,
      List.mem_range'_1.mpr (by omega),List.mem_map.mpr ⟨d,Density.mem.mpr
        ⟨Nat.pos_of_mul_pos_right hl,(Nat.le_div_iff_mul_le up).mpr (by omega),
          fun p hp dv => Nat.lt_of_le_of_lt hy (hr p hp dv)⟩,Nat.mul_comm _ _⟩⟩))
  have a := List.Nodup.length_le_of_subset List.nodup_range' sub
  rw [List.length_range',List.length_append,List.length_append] at a
  have b : 4*(points (Spike Y) X).length ≤ X :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by have : 16*m < Y := Nat.lt_two_pow_self; omega)) (spikes Y X)
  have c : 4*(points (Big Y H) X).length ≤ X := big_tail hm rfl le
  have e : V.length ≤ (128*m*4+1)*freq y X := by
    simp only [V,List.length_flatMap,List.length_map]
    exact harmonic ph
  have f := Nat.mul_le_mul_right (freq y X) (by omega : 2*(128*m*4+1) ≤ 1026*m)
  have g : X ≤ 1026*m*freq y X := by rw [Nat.mul_assoc 2] at f; omega
  change t*D ≤ 1026*m*freq y (t*D) at g
  rw [freq_mul hd,Nat.mul_left_comm] at g
  exact Nat.le_of_mul_le_mul_left g pt

end Erdos1206.RoughFrequency

namespace Erdos1206.RoughFrequency
open Sieve Density FiniteSlices RoughSums Classical

variable {D N x y Q : Nat} {L : List Nat}

def mass (f : Nat → Nat) (L : List Nat) := (L.map f).sum

theorem mass_mono {f g : Nat → Nat} (h : ∀ a ∈ L, f a ≤ g a) : mass f L ≤ mass g L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    exact Nat.add_le_add (h _ (.head _)) (ih fun t ht => h _ (List.mem_cons_of_mem _ ht))

theorem mass_add (L : List Nat) (f g : Nat → Nat) :
    mass (fun a => f a + g a) L = mass f L + mass g L := by
  induction L with
  | nil => simp [mass]
  | cons a L ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    omega

theorem mass_mul (L : List Nat) (b : Nat) (f : Nat → Nat) :
    mass (fun a => b*f a) L = b*mass f L := by
  induction L with
  | nil => simp [mass]
  | cons a L ih =>
    unfold mass at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,ih]

theorem mass_const (L : List Nat) (b : Nat) : mass (fun _ => b) L = L.length*b := by
  induction L with
  | nil => simp [mass]
  | cons a L ih =>
    unfold mass at *
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih,Nat.add_comm]

/-- Transpose the two finite summations without a Fubini assumption. -/
theorem transpose (A B : List Nat) (f : Nat → Nat → Nat) :
    mass (fun a => mass (f a) B) A = mass (fun b => mass (fun a => f a b) A) B := by
  induction A with
  | nil => change 0 = mass (fun _ => 0) B; rw [mass_const,Nat.mul_zero]
  | cons a A ih =>
    change mass (f a) B + mass (fun a => mass (f a) B) A =
      mass (fun b => f a b + mass (fun a => f a b) A) B
    rw [mass_add,ih]

/-- Each complete period in the quotient bucket N/d=x contributes
exactly its rough entries. -/
private theorem bucket (hx : 0 < x) (hD : 0 < D) (per : Period y D)
    (e : N = x*(x+1)*D) :
    N ≤ 1026*(y.log2+1)*(x*(x+1))*
      ((points (RoughPart y) N).filter (fun d => decide (N/d = x))).length := by
  let V := (points (RoughPart y) D).map (fun b => x*D+b)
  have nd : V.Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (Nat.add_left_cancel eq)) (nodup _ _))
  have sub : V ⊆ (points (RoughPart y) N).filter (fun d => decide (N/d = x)) := by
    intro d h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,u,r⟩ := Density.mem.mp hb
    have low : x*(x*D+b) ≤ N := by
      rw [e,Nat.mul_assoc x (x+1),Nat.succ_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left u _)
    have hi : N < (x+1)*(x*D+b) := by
      rw [e,Nat.mul_comm x (x+1),Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact List.mem_filter.mpr ⟨Density.mem.mpr ⟨by omega,
      Nat.le_trans (Nat.le_mul_of_pos_left _ hx) low,((per.mul x).shift b).mpr r⟩,
      decide_eq_true (Nat.div_eq_of_lt_le low hi)⟩
  have card := nd.length_le_of_subset sub
  simp only [V,List.length_map] at card
  have hper := period_bound hD per (Nat.succ_pos y.log2)
    (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) (by omega)))
  have h := Nat.mul_le_mul_left (x*(x+1)) (Nat.le_trans hper (Nat.mul_le_mul_left _ card))
  rw [← e,Nat.mul_left_comm] at h
  rwa [Nat.mul_assoc (1026*_)]

private theorem count_buckets {A : List Nat} (nd : L.Nodup) (F : Nat → Nat) (N : Nat) :
    mass (fun x => ((A.filter (fun d => decide (N/d = x))).length * F x)) L ≤
      mass (fun d => F (N/d)) A := by
  induction A with
  | nil => simp only [List.filter_nil,List.length_nil,Nat.zero_mul,mass_const,Nat.mul_zero]
           exact Nat.le_refl _
  | cons a A ih =>
    have once (v : Nat) : mass (fun x => if v = x then F x else 0) L ≤ F v := by
      clear ih
      induction L with
      | nil => exact Nat.zero_le _
      | cons x L ind =>
        obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
        change (if v = x then F x else 0) + mass (fun i => if v = i then F i else 0) L ≤ _
        by_cases he : v = x
        · subst x
          have z := mass_mono (L := L) (f := fun i => if v = i then F i else 0)
            (g := fun _ => 0) (by intro i hi; split <;> grind)
          rw [mass_const,Nat.mul_zero] at z
          rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right he,Nat.zero_add]
          exact ind nd
    have step (x : Nat) :
        (((a::A).filter (fun d => decide (N/d = x))).length * F x) =
        (if N/a = x then F x else 0) + ((A.filter (fun d => decide (N/d = x))).length * F x) := by
      by_cases h : N/a = x <;> simp [h,Nat.add_mul,Nat.add_comm]
    simp only [step,mass_add]
    exact Nat.add_le_add (once _) ih

/-- N can be chosen simultaneously for any finite range of quotient
values and any finite range of prime cutoffs. -/
def Ready (K N : Nat) := ∀ x, 0 < x → x ≤ K → ∃ D, 0 < D ∧ Period K D ∧ N = x*(x+1)*D

theorem ready (K : Nat) : ∃ N, 0 < N ∧ K ≤ N ∧ Ready K N := by
  obtain ⟨T,ht,t⟩ := common (K*(K+1))
  obtain ⟨P,hp,p⟩ := common (K+1)
  have hi := Nat.le_of_dvd hp (p _ (Nat.succ_pos K) (Nat.le_refl _))
  refine ⟨T*P,Nat.mul_pos ht hp,Nat.le_trans (by omega : K ≤ P)
    (Nat.le_mul_of_pos_left _ ht),fun x hx hk => ?_⟩
  obtain ⟨v,hv⟩ := t (x*(x+1)) (Nat.mul_pos hx (Nat.succ_pos _))
    (Nat.mul_le_mul hk (Nat.succ_le_succ hk))
  rw [hv] at ht
  have per : Period K P := fun q hq h => p _ (by have := hq.1; omega) (by omega)
  exact ⟨v*P,Nat.mul_pos (Nat.pos_of_mul_pos_left ht) hp,per.mul v,by rw [hv,Nat.mul_assoc]⟩

theorem local_bound {K : Nat} (h : Ready K N) (hy : y ≤ K) (nd : L.Nodup)
    (bounds : ∀ x ∈ L, 0 < x ∧ x ≤ K) (F w : Nat → Nat)
    (cost : ∀ x ∈ L, (y.log2+1)*(x*(x+1))*w x ≤ Q*F x) :
    N*mass w L ≤ 1026*Q*total y F N := by
  let A := points (RoughPart y) N
  let c (x : Nat) := (A.filter (fun d => decide (N/d = x))).length
  have b (x) (hx : x ∈ L) : N*w x ≤ 1026*Q*(c x*F x) := by
    obtain ⟨lo,hi⟩ := bounds x hx
    obtain ⟨D,pd,per,e⟩ := h x lo hi
    have u := bucket (y := y) lo pd (fun q hq h => per q hq (Nat.le_trans h hy)) e
    change N ≤ 1026*(y.log2+1)*(x*(x+1))*c x at u
    refine Nat.le_trans (Nat.mul_le_mul_right (w x) u) ?_
    have v := Nat.mul_le_mul_left (1026*c x) (cost x hx)
    exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans v (Nat.le_of_eq (by grind)))
  have u := mass_mono b
  rw [mass_mul,mass_mul] at u
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (count_buckets nd F N))

end Erdos1206.RoughFrequency
