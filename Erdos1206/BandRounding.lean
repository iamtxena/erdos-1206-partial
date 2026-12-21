import Erdos1206.Mixture

/-!
Rounding a fractional packing against many targets. Each token conflicts
with at most D tokens (counting copies and itself). A greedy choice gives
one compatible list whose hit count on every target is at least the token
hit count divided by 2D and rounded down, less the binary coding cost.
Tokens can be tagged by band, so only intersections in the same band count.
-/
namespace Erdos1206.BandRounding
open MinimalCover.Mixture

/-- Linear interpolation between successive doublings, scaled by m. -/
def credit (m x : Nat) := (m + x % m) * 2^(x/m)

theorem grow {m x y : Nat} (hm : 0 < m) (hy : y ≤ m) :
    m * credit m (x+y) ≤ (m+y) * credit m x := by
  have hr := Nat.mod_lt x hm
  have decomp := Nat.div_add_mod x m
  have rest := Nat.div_add_mod (x+y) m
  unfold credit
  by_cases small : x%m+y < m
  · have eq : (x+y)/m = x/m := Nat.div_eq_of_lt_le
      (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul,Nat.mul_comm (x/m)]; omega)
    rw [eq] at rest ⊢
    rw [show (x+y)%m = x%m+y by omega,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by grind)
  · have eq : (x+y)/m = x/m+1 := Nat.div_eq_of_lt_le
      (by rw [Nat.succ_mul,Nat.mul_comm (x/m)]; omega)
      (by rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_comm (x/m)]; omega)
    rw [eq,Nat.mul_succ] at rest
    rw [eq,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc,
      ← Nat.mul_assoc,Nat.mul_right_comm _ (2^(x/m))]
    apply Nat.mul_le_mul_right
    have r : m + (x+y)%m = x%m+y := by omega
    rw [r]
    have h := Nat.mul_le_mul_right (m-y) (Nat.le_of_lt hr)
    rw [Nat.mul_sub,Nat.mul_sub] at h
    have := Nat.mul_le_mul_left m hy
    have := Nat.mul_le_mul_left (x%m) hy
    grind

variable {α β : Type} (hit : α → β → Bool)
def count (A : α) (W : List β) := (W.filter (hit A)).length

def gain (F : List α) (w : α → Nat) (e : β) :=
  (F.map fun A => if hit A e then w A else 0).sum

private theorem peak (f : β → Nat) {W : List β} (ne : W ≠ []) :
    ∃ e ∈ W, ∀ b ∈ W, f b ≤ f e := by
  induction W with
  | nil => contradiction
  | cons a W ih =>
    by_cases h : W = []
    · exact ⟨a,.head _,by simp [h]⟩
    obtain ⟨e,he,best⟩ := ih h
    by_cases le : f a ≤ f e
    · exact ⟨e,.tail _ he,List.forall_mem_cons.mpr ⟨le,best⟩⟩
    exact ⟨a,.head _,List.forall_mem_cons.mpr
      ⟨Nat.le_refl _,fun b hb => Nat.le_trans (best b hb) (by omega)⟩⟩

private theorem charge (F : List α) (w : α → Nat) (L : List β) :
    (F.map fun A => count hit A L * w A).sum = (L.map (gain hit F w)).sum := by
  induction L with
  | nil => simp [count,List.map_const',List.sum_replicate_nat]
  | cons e L ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    unfold gain
    rw [← sum_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro A _
    cases h : hit A e <;> simp [count,h,Nat.succ_mul,Nat.add_comm]

private theorem boundary {D x y w : Nat} (hd : 0 < D) (hy : y ≤ D) (b : Bool) :
    D * (credit (2*D) (x+y) * (w * (if b then 1 else 2))) +
        D * (if b then credit (2*D) x * w else 0) ≤
      2*D * (credit (2*D) x * w) + y * (credit (2*D) x * w) := by
  have h := Nat.mul_le_mul_right w (grow (x:=x) (m:=2*D) (y:=y) (by omega) (by omega))
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> grind

private theorem budget (F : List α) (x w : α → Nat) {D : Nat} (hd : 0 < D)
    (L : List β) (size : L.length ≤ D) (e : β)
    (best : ∀ b ∈ L, gain hit F (fun A => credit (2*D) (x A) * w A) b ≤
                      gain hit F (fun A => credit (2*D) (x A) * w A) e) :
    (F.map fun A => credit (2*D) (x A + count hit A L) *
        (w A * (if hit A e then 1 else 2))).sum ≤
      2 * (F.map fun A => credit (2*D) (x A) * w A).sum := by
  let v := fun A => credit (2*D) (x A) * w A
  have total :
      D * (F.map fun A => credit (2*D) (x A + count hit A L) *
          (w A * (if hit A e then 1 else 2))).sum + D * gain hit F v e ≤
        2*D * (F.map v).sum + (F.map fun A => count hit A L * v A).sum := by
    clear best
    induction F with
    | nil => simp [gain]
    | cons A F ih =>
      have cur := boundary (x:=x A) (w:=w A) hd
        (Nat.le_trans (List.length_filter_le (hit A) L) size) (hit A e)
      change D * (_ + _) + D * ((if hit A e then v A else 0) + gain hit F v e) ≤
        2*D * (v A + _) + (count hit A L * v A + _)
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
      rw [Nat.add_add_add_comm, Nat.add_add_add_comm (2*D*v A)]
      exact Nat.add_le_add cur ih
  rw [charge] at total
  have cap := sum_le_sum L (gain hit F v) (fun _ => gain hit F v e) best
  rw [List.map_const',List.sum_replicate_nat] at cap
  have := Nat.le_trans cap (Nat.mul_le_mul_right _ size)
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← Nat.mul_assoc,Nat.mul_comm D 2]
  unfold v at *
  omega

private theorem split (A : α) (W : List β) (p : β → Bool) :
    count hit A (W.filter p) + count hit A (W.filter fun e => !p e) = count hit A W := by
  induction W with
  | nil => rfl
  | cons e W ih =>
    cases h : p e <;> cases t : hit A e <;> simp [count,h,t] at * <;> omega

private theorem unit (A : α) (F : List α) (ha : A ∈ F) (v : α → Nat) :
    v A ≤ (F.map v).sum := by
  induction F with
  | nil => cases ha
  | cons B F ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl|u
    · omega
    · exact Nat.le_trans (ih u) (Nat.le_add_left _ _)

/-- We double the multiplier of a target that misses the chosen token.
The greedy rule makes total credit grow by a factor at most two. -/
theorem round_aux (bad : β → β → Bool) (F : List α) {D : Nat} (hd : 0 < D)
    (W : List β) (self : ∀ e ∈ W, bad e e = true)
    (degree : ∀ e ∈ W, (W.filter (bad e)).length ≤ D)
    (x w : α → Nat) :
    ∃ M : List β, M ⊆ W ∧ M.Pairwise (fun e f => bad e f = false) ∧
      ∀ A ∈ F, credit (2*D) (x A + count hit A W) * w A ≤
        2 ^ count hit A M * (F.map fun B => credit (2*D) (x B) * w B).sum := by
  induction W using (measure List.length).wf.induction generalizing x w with
  | h W ih =>
    by_cases ne : W = []
    · subst W
      refine ⟨[],List.Subset.refl _,List.Pairwise.nil,fun A ha => ?_⟩
      simpa [count] using unit A F ha (fun B => credit (2*D) (x B) * w B)
    obtain ⟨e,he,best⟩ := peak (gain hit F (fun A => credit (2*D) (x A) * w A)) ne
    let L := W.filter (bad e)
    let T := W.filter (fun f => !bad e f)
    have ts : T.Sublist W := List.filter_sublist
    have short : T.length < W.length := by
      have h := filter_split' (bad e) W
      have p := List.length_pos_of_mem (List.mem_filter.mpr ⟨he,self e he⟩ :
        e ∈ W.filter (bad e))
      unfold T; omega
    have pay := budget hit F x w hd L (degree _ he) e
      (fun b hb => best b (List.mem_filter.mp hb).1)
    obtain ⟨M,sub,ok,win⟩ := ih T short (fun f hf => self _ (ts.subset hf))
      (fun f hf => Nat.le_trans (ts.filter _).length_le (degree _ (ts.subset hf)))
      (fun A => x A + count hit A L) (fun A => w A * (if hit A e then 1 else 2))
    refine ⟨e::M,List.cons_subset.mpr ⟨he,fun _ h => ts.subset (sub h)⟩,
      List.pairwise_cons.mpr ⟨fun f hf => by simpa using (List.mem_filter.mp (sub hf)).2,ok⟩,
        fun A ha => ?_⟩
    have h := Nat.le_trans (win A ha) (Nat.mul_le_mul_left _ pay)
    have eq : count hit A L + count hit A T = count hit A W := split hit A W (bad e)
    rw [Nat.add_assoc,eq,← Nat.mul_assoc] at h
    cases t : hit A e
    · simp only [t,Bool.false_eq_true,ite_false,Nat.mul_assoc,
        Nat.mul_comm 2 (List.sum _)] at h
      rw [← Nat.mul_assoc,← Nat.mul_assoc] at h
      simpa only [count,List.filter_cons,t,Bool.false_eq_true,ite_false] using
        Nat.le_of_mul_le_mul_right h (by decide : 0 < 2)
    · simp only [t,ite_true,Nat.mul_one] at h
      simpa only [count,List.filter_cons,t,ite_true,List.length_cons,Nat.pow_succ,
        Nat.mul_assoc] using h

/-- An arbitrary multiset of tokens with closed conflict degrees at most D.
An integral independent choice simultaneously approximates every target. -/
theorem round (bad : β → β → Bool) (F : List α) {D bits : Nat} (hd : 0 < D)
    (few : F.length ≤ 2^bits) (W : List β) (self : ∀ e ∈ W, bad e e = true)
    (degree : ∀ e ∈ W, (W.filter (bad e)).length ≤ D) :
    ∃ M : List β, M ⊆ W ∧ M.Pairwise (fun e f => bad e f = false) ∧
      ∀ A ∈ F, count hit A W / (2*D) ≤ bits + count hit A M := by
  obtain ⟨M,s,h,r⟩ := round_aux hit bad F hd W self degree (fun _ => 0) (fun _ => 1)
  refine ⟨M,s,h,fun A ha => ?_⟩
  have hh := r A ha
  simp only [Nat.zero_add,Nat.mul_one,List.map_const',List.sum_replicate_nat] at hh
  have init : credit (2*D) 0 = 2*D := by simp [credit]
  rw [init,← Nat.mul_assoc] at hh
  have lo : 2^(count hit A W / (2*D)) * (2*D) ≤ credit (2*D) (count hit A W) := by
    unfold credit
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have p := Nat.le_of_mul_le_mul_right (Nat.le_trans lo hh) (by omega : 0 < 2*D)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.add_comm,Nat.pow_add]
  exact Nat.le_trans p (Nat.mul_le_mul_left _ few)

/-- A row labelled with its height band. Multiplicities encode rational weights. -/
abbrev Token := Nat × List Nat

def clash (e f : Token) :=
  decide (e.1 = f.1 ∧ ∃ x ∈ e.2, x ∈ f.2)

def load (W : List Token) (i x : Nat) :=
  (W.filter (fun f => decide (i = f.1 ∧ x ∈ f.2))).length

def inside (A : List Nat) (e : Token) := decide (e.2 ⊆ A)

theorem load_bound (W : List Token) (i : Nat) (L : List Nat) {Q : Nat}
    (cap : ∀ x, load W i x ≤ Q) :
    (W.filter (clash (i,L))).length ≤ L.length * Q := by
  induction L with
  | nil => simp [clash]
  | cons x L ih =>
    have step : (W.filter (clash (i,x::L))).length ≤
        load W i x + (W.filter (clash (i,L))).length := by
      clear cap ih
      induction W with
      | nil => simp [load]
      | cons f W ih =>
        simp only [load,List.filter_cons] at *
        split <;> split <;> split <;> simp only [clash,decide_eq_true_eq,
          List.mem_cons,List.length_cons] at * <;> grind
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans step (Nat.add_le_add (cap x) ih)

def inBand (i : Nat) (M : List Token) :=
  (M.filter (fun e => decide (i = e.1))).map Prod.snd

theorem matching {M : List Token} (h : M.Pairwise (fun e f => clash e f = false))
    (i : Nat) : MinimalCover.Matching (inBand i M) := by
  induction M with
  | nil => exact List.Pairwise.nil
  | cons e M ih =>
    obtain ⟨away,ok⟩ := List.pairwise_cons.mp h
    unfold inBand
    rw [List.filter_cons]
    split
    · rename_i he
      rw [List.map_cons]
      refine List.pairwise_cons.mpr ⟨?_,ih ok⟩
      intro L hl x hx hx'
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hl
      obtain ⟨hf,eq⟩ := List.mem_filter.mp hf
      have hh := away f hf
      simp only [clash,decide_eq_true_eq,decide_eq_false_iff_not] at he eq hh
      exact hh ⟨he.symm.trans eq,x,hx,hx'⟩
    · exact ih ok

/-- Per-band load Q. No deletion assumption on the targets, and all
matchings are chosen before testing any particular target. -/
theorem bands (F : List (List Nat)) (W : List Token) {Q bits : Nat}
    (hq : 0 < Q) (few : F.length ≤ 2^bits)
    (four : ∀ e ∈ W, e.2.length = 4) (cap : ∀ i x, load W i x ≤ Q) :
    ∃ M : List Token, M ⊆ W ∧ (∀ i, MinimalCover.Matching (inBand i M)) ∧
      ∀ A ∈ F, count inside A W / (8*Q) ≤ bits + count inside A M := by
  have self (e) (he : e ∈ W) : clash e e = true := by
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by rw [four e he]; decide : 0 < e.2.length)
    exact decide_eq_true ⟨rfl,x,hx,hx⟩
  have deg (e) (he : e ∈ W) : (W.filter (clash e)).length ≤ 4*Q := by
    have h := load_bound W e.1 e.2 (cap e.1)
    rw [four e he] at h
    exact h
  obtain ⟨M,sub,h,r⟩ := round inside clash F (by omega) few W self deg
  rw [← Nat.mul_assoc] at r
  exact ⟨M,sub,matching h,r⟩

end Erdos1206.BandRounding
