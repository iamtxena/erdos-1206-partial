import Erdos1206.DivisorSampling
import Erdos1206.Powers

/-!
Prime-power tickets with integer multiplicities.  Rounding down
log₂(p^(B+1)) loses at most log₂ p.  The short quotient estimate
only uses the masses at N and at a smaller prefix.
-/
namespace Erdos1206.LogTickets
open DivisorSampling Sieve Density Powers

def copies (B p : Nat) := (p^(B+1)).log2

def column (B L p : Nat) :=
  (List.range' 1 L).flatMap fun j => List.replicate (copies B p) (p^j)

noncomputable def tickets (B L Y : Nat) :=
  (points Prime Y).flatMap (column B L)

variable {B L Y x y p j : Nat}

theorem pos (B L Y : Nat) : ∀ d ∈ tickets B L Y, 0 < d := by
  intro d hd
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hd
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hj
  exact Nat.pow_pos (Density.mem.mp hp).1

private theorem val_bound (hp : Prime p) (hx : 0 < x) :
    val p x ≤ x := by
  obtain ⟨a,ha,_,_⟩ := Powers.split hp hx
  have dv : p^val p x ∣ x := ⟨a,ha⟩
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self hp.1)) (Nat.le_of_dvd hx dv)

private theorem dvd_iff (hp : Prime p) (hx : 0 < x) :
    p^j ∣ x ↔ j ≤ val p x := by
  obtain ⟨a,ha,_,hnd⟩ := Powers.split hp hx
  constructor
  · intro hd
    apply Nat.le_of_not_gt
    intro gt
    have hu := Nat.dvd_trans (Nat.pow_dvd_pow p gt) hd
    rw [Nat.pow_succ] at hu
    obtain ⟨b,hb⟩ := hu
    have he := ha.symm.trans hb
    rw [Nat.mul_assoc] at he
    exact hnd ⟨b,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by have := hp.1; omega)) he⟩
  · intro h
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ h) ⟨a,ha⟩

private theorem hit_column (hp : Prime p) (hx : 0 < x) (hL : x ≤ L) :
    hits (column B L p) x = val p x * copies B p := by
  suffices hits (column B L p) x = min L (val p x) * copies B p by
    rwa [Nat.min_eq_right (Nat.le_trans (val_bound hp hx) hL)] at this
  clear hL
  induction L with
  | zero => simp [column,hits]
  | succ L ih =>
    rw [column,List.range'_1_concat,List.flatMap_append]
    unfold hits column at ih
    simp only [hits,List.filter_append,List.length_append,ih,List.flatMap_singleton,
      List.filter_replicate,decide_eq_true_eq,dvd_iff hp hx]
    by_cases h : 1+L ≤ val p x
    · rw [ite_eq_left h,List.length_replicate,Nat.min_eq_left (by omega),
        Nat.min_eq_left (by omega),Nat.succ_mul]
    · rw [ite_eq_right h,List.length_nil,Nat.add_zero,Nat.min_eq_right (by omega),
        Nat.min_eq_right (by omega)]

theorem add (hx : 0 < x) (hy : 0 < y) (hL : x*y ≤ L) :
    hits (tickets B L Y) (x*y) = hits (tickets B L Y) x + hits (tickets B L Y) y := by
  have ax := Nat.le_trans (Nat.le_mul_of_pos_right x hy) hL
  have ay := Nat.le_trans (Nat.le_mul_of_pos_left y hx) hL
  unfold tickets
  have all (p) (hp : p ∈ points Prime Y) := (Density.mem.mp hp).2.2
  generalize points Prime Y = P at all ⊢
  induction P with
  | nil => simp [hits]
  | cons p P ih =>
    have hp := all p (.head _)
    have h := ih (fun q hq => all q (List.mem_cons_of_mem _ hq))
    have step (z : Nat) : hits ((p::P).flatMap (column B L)) z =
        hits (column B L p) z + hits (P.flatMap (column B L)) z := by
      simp only [hits,List.flatMap_cons,List.filter_append,List.length_append]
    rw [step,step,step,hit_column hp (Nat.mul_pos hx hy) hL,hit_column hp hx ax,
      hit_column hp hy ay,Powers.add hp hx hy,Nat.add_mul,h]
    omega

private theorem prime_hits (hp : Prime p) (hL : p ≤ L) (hY : p ≤ Y) :
    hits (tickets B L Y) p = copies B p := by
  have hn : 0 < p := by have := hp.1; omega
  have he : val p p = 1 := by
    have hl := (Powers.pos_iff hp hn).mpr (Nat.dvd_refl p)
    have hu : p^val p p ≤ p := Nat.le_of_dvd hn ((dvd_iff hp hn).mpr (Nat.le_refl _))
    exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right hp.1).mp (by simpa using hu)) hl
  have hmem : p ∈ points Prime Y := Density.mem.mpr ⟨hn,hY,hp⟩
  have nd := Density.nodup Prime Y
  have all (q) (hq : q ∈ points Prime Y) := (Density.mem.mp hq).2.2
  unfold tickets
  suffices hits ((points Prime Y).flatMap (column B L)) p =
      (if p ∈ points Prime Y then copies B p else 0) by simpa [hmem] using this
  clear hmem
  generalize points Prime Y = P at all nd ⊢
  induction P with
  | nil => simp [hits]
  | cons q P ih =>
    have hq := all q (.head _)
    obtain ⟨notmem,nd⟩ := List.nodup_cons.mp nd
    have h := ih (fun t ht => all t (List.mem_cons_of_mem _ ht)) nd
    have step : hits ((q::P).flatMap (column B L)) p =
        hits (column B L q) p + hits (P.flatMap (column B L)) p := by
      simp only [hits,List.flatMap_cons,List.filter_append,List.length_append]
    rw [step,hit_column hq hn hL,h]
    by_cases e : p = q
    · subst q
      simp [he,notmem]
    · have h0 : val q p = 0 := by
        have := mt (Powers.pos_iff hq hn).mp (fun hd => e (hq.eq hp hd).symm)
        omega
      simp [e,h0]

theorem count_prime (hp : Prime p) (hL : 0 < L) (hY : p ≤ Y) :
    copies B p ≤ (tickets B L Y).count p := by
  have hn : 0 < p := by have := hp.1; omega
  have hmem : p ∈ points Prime Y := Density.mem.mpr ⟨hn,hY,hp⟩
  unfold tickets
  generalize points Prime Y = P at hmem ⊢
  induction P with
  | nil => contradiction
  | cons q P ih =>
    rw [List.flatMap_cons,List.count_append]
    rcases List.mem_cons.mp hmem with rfl|h
    · apply Nat.le_add_right_of_le
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
      simp [column,List.range'_succ,List.count_append]
    · exact Nat.le_add_left_of_le (ih h)

theorem sandwich (hx : 0 < x) (hL : x ≤ L) (hY : x ≤ Y) :
    x^B ≤ 2^hits (tickets B L Y) x ∧ 2^hits (tickets B L Y) x ≤ x^(B+1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h1 : x = 1
    · subst x
      have := add (B := B) (Y := Y) hx hx (show 1*1 ≤ L by omega)
      rw [Nat.one_mul] at this
      have hz : hits (tickets B L Y) 1 = 0 := by omega
      simp [hz]
    obtain ⟨p,hp,m,rfl⟩ := Representative.factor (show 1 < x by omega)
    have hn : 0 < p := by have := hp.1; omega
    have hm := Nat.pos_of_mul_pos_left hx
    have hl : m < p*m := by have := Nat.mul_lt_mul_of_pos_right hp.1 hm; omega
    have pp := Nat.le_mul_of_pos_right p hm
    obtain ⟨hlo,hhi⟩ := ih m hl hm (by omega) (by omega)
    rw [add hn hm hL,prime_hits hp (by omega) (by omega),Nat.pow_add,
      Nat.mul_pow,Nat.mul_pow]
    refine ⟨Nat.mul_le_mul ?_ hlo, Nat.mul_le_mul (Nat.log2_self_le
      (Nat.ne_of_gt (Nat.pow_pos hn))) hhi⟩
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    have := Nat.lt_log2_self (n := p^(B+1))
    rw [Nat.pow_succ 2, Nat.pow_succ p] at this
    exact Nat.le_trans (Nat.mul_le_mul_left _ hp.1) (Nat.le_of_lt this)

theorem lower (hx : 0 < x) (hL : x ≤ L) (hY : x ≤ Y) (hj : 2^j ≤ x) :
    j*B ≤ hits (tickets B L Y) x := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hj B) (sandwich hx hL hY).1

theorem upper (hx : 0 < x) (hL : x ≤ L) (hY : x ≤ Y) (hj : x ≤ 2^j) :
    hits (tickets B L Y) x ≤ j*(B+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul]
  exact Nat.le_trans (sandwich hx hL hY).2 (Nat.pow_le_pow_left hj _)

end Erdos1206.LogTickets
