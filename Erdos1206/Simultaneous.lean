import Erdos1206.MatchingGame

/-!
One separated matching against a list of possible sets of vertices.
At each step weight a target by 2 raised to its number of misses.
Averaging over the surviving rows gives multiplicative decay relative
to doubling every weight. No probability or real logarithms are needed.
-/
namespace Erdos1206.Simultaneous
open MinimalCover Mixture
abbrev Rows := List (List Nat)
abbrev Balls := Nat → List Nat

/-- Distinct points are outside each other's prescribed neighbourhoods. -/
def Apart (B : Balls) (A : List Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ B x

/-- A separated sublist covering the original list by its neighbourhoods. -/
theorem extract (B : Balls) (R : Nat) (size : ∀ x, (B x).length ≤ R)
    (sym : ∀ x y, y ∈ B x → x ∈ B y) (self : ∀ x, x ∈ B x) (A : List Nat)
    (nd : A.Nodup) :
    ∃ U : List Nat, U.Nodup ∧ U ⊆ A ∧ Apart B U ∧ A.length ≤ R * U.length := by
  suffices ∃ U : List Nat, U.Nodup ∧ U ⊆ A ∧ Apart B U ∧ A ⊆ U.flatMap B by
    obtain ⟨U,nu,s,h,cover⟩ := this
    refine ⟨U,nu,s,h,Nat.le_trans (nd.length_le_of_subset cover) ?_⟩
    clear nu s h cover
    induction U with
    | nil => simp
    | cons x L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add ih (size x)
  induction A with
  | nil => exact ⟨[],by simp [Apart]⟩
  | cons x L ih =>
    obtain ⟨nx,nl⟩ := List.nodup_cons.mp nd
    obtain ⟨U,nu,s,h,cover⟩ := ih nl
    by_cases hx : x ∈ U.flatMap B
    · exact ⟨U,nu,fun _ v => .tail _ (s v),h,List.cons_subset.mpr ⟨hx,cover⟩⟩
    have away (y) (hy : y ∈ U) : x ∉ B y :=
      fun hit => hx (List.mem_flatMap.mpr ⟨y,hy,hit⟩)
    refine ⟨x::U,List.nodup_cons.mpr ⟨fun u => nx (s u),nu⟩,
      List.cons_subset.mpr ⟨.head _,fun _ v => .tail _ (s v)⟩,?_,?_⟩
    · intro a ha b hb ne hit
      rcases List.mem_cons.mp ha with rfl|ha1 <;> rcases List.mem_cons.mp hb with rfl|hb1
      · exact ne rfl
      · exact away b hb1 (sym _ _ hit)
      · exact away a ha1 hit
      · exact h a ha1 b hb1 ne hit
    · rw [List.flatMap_cons]
      exact List.cons_subset.mpr ⟨List.mem_append_left _ (self x),
        fun _ h => List.mem_append_right _ (cover h)⟩

def hits (M : Rows) (A : List Nat) := (M.filter fun e => decide (e ⊆ A)).length
def misses (M : Rows) (A : List Nat) := (M.filter fun e => !decide (e ⊆ A)).length

theorem hits_add (M : Rows) (A : List Nat) : hits M A + misses M A = M.length :=
  filter_split' _ M

def mass (F M : Rows) := (F.map fun A => 2 ^ misses M A).sum
def benefit (F M : Rows) (e : List Nat) :=
  (F.map fun A => if e ⊆ A then 2 ^ misses M A else 0).sum

theorem update (F M : Rows) (e : List Nat) :
    mass F (e::M) + benefit F M e = 2 * mass F M := by
  induction F with
  | nil => simp [mass,benefit]
  | cons A F ih =>
    unfold mass benefit misses at *
    simp only [List.filter_cons] at ih
    by_cases t : e ⊆ A <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,t,decide_true,decide_false,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,List.length_cons,
        Nat.pow_succ] <;> omega

private theorem average_hits (F M W : Rows) (N : Nat)
    (many : ∀ A ∈ F, N ≤ hits W A) :
    N * mass F M ≤ (W.map (benefit F M)).sum := by
  induction F with
  | nil => simp [mass]
  | cons A F ih =>
    have prev := ih (fun X h => many X (.tail _ h))
    have step : (W.map (benefit (A::F) M)).sum =
        hits W A * 2^misses M A + (W.map (benefit F M)).sum := by
      clear many prev ih
      induction W with
      | nil => simp [hits]
      | cons e W ih =>
        rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]
        change ((if e ⊆ A then 2^misses M A else 0) + benefit F M e) + _ = _
        by_cases hit : e ⊆ A <;> simp [hits,hit,Nat.succ_mul] <;> omega
    rw [step]
    change N * (2^misses M A + mass F M) ≤ _
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (many A (.head _))) prev

theorem one {F M W : Rows} {N C : Nat} (pos : 0 < N) (ne : F ≠ [])
    (cap : W.length ≤ C*N) (many : ∀ A ∈ F, N ≤ hits W A) :
    ∃ e ∈ W, C * mass F (e::M) ≤ (2*C-1) * mass F M := by
  obtain ⟨k,hk,h⟩ := average W (fun _ => 1) (benefit F M)
  simp only [Nat.one_mul,List.map_const',List.sum_replicate_nat,Nat.mul_one] at h
  have large : mass F M ≤ C*k := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc,Nat.mul_comm N C]
    exact Nat.le_trans (average_hits F M W N many) (Nat.le_trans h (Nat.mul_le_mul_right _ cap))
  rcases hk with rfl|⟨e,he,rfl⟩
  · cases F with
    | nil => contradiction
    | cons A F =>
      have : 0 < 2 ^ misses M A := Nat.pow_pos (by decide)
      simp only [mass,List.map_cons,List.sum_cons,Nat.mul_zero] at large
      omega
  · refine ⟨e,he,?_⟩
    have u := congrArg (C * ·) (update F M e)
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm C 2] at u
    rw [Nat.sub_mul,Nat.one_mul]
    omega

/-- The order here is last selected first. Each new row avoids all
neighbourhoods of points of previously selected rows. -/
def Spaced (B : Balls) (M : Rows) :=
  M.Pairwise (fun e f => ∀ x ∈ e, ∀ y ∈ f, x ∉ B y)

theorem Spaced.matching {B : Balls} {M : Rows} (h : Spaced B M) (self : ∀ x, x ∈ B x) :
    Matching M :=
  List.Pairwise.imp (fun dis x hx hxf => dis x hx x hxf (self x)) h

private theorem ball_cost {B : Balls} {R : Nat} (small : ∀ x, (B x).length ≤ R)
    {M : Rows} (four : ∀ e ∈ M, e.length ≤ 4) :
    (M.flatten.flatMap B).length ≤ 4*R*M.length := by
  have b (A : List Nat) : (A.flatMap B).length ≤ A.length * R := by
    induction A with
    | nil => simp
    | cons x A ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (small x)
  apply Nat.le_trans (b _)
  rw [Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  induction M with
  | nil => simp
  | cons e M ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih (fun f hf => four _ (.tail _ hf))) (four e (.head _))

theorem iterate {F W : Rows} {B : Balls} {N C R : Nat} (pos : 0 < N) (ne : F ≠ [])
    (small : ∀ x, (B x).length ≤ R) (four : ∀ e ∈ W, e.length ≤ 4)
    (cap : W.length ≤ C*N) (s : Nat)
    (many : ∀ D : List Nat, D.length ≤ 4*R*s → ∀ A ∈ F, N ≤ hits (missed W D) A) :
    ∃ M : Rows, M ⊆ W ∧ Spaced B M ∧ M.length = s ∧
      C^s * mass F M ≤ (2*C-1)^s * F.length := by
  induction s with
  | zero =>
    refine ⟨[],by simp,List.Pairwise.nil,rfl,?_⟩
    simp [mass,misses,List.map_const',List.sum_replicate_nat]
  | succ s ih =>
    obtain ⟨M,sub,sp,len,h⟩ := ih (fun D hd => many D
      (Nat.le_trans hd (Nat.mul_le_mul_left _ (Nat.le_succ s))))
    let D := M.flatten.flatMap B
    have hd : D.length ≤ 4*R*(s+1) :=
      Nat.le_trans (ball_cost small (fun e he => four e (sub he))) (by rw [len,Nat.mul_succ]; omega)
    have lim : (missed W D).length ≤ C*N :=
      Nat.le_trans (List.length_filter_le _ _) cap
    obtain ⟨e,he,le⟩ := one (M := M) pos ne lim (many D hd)
    obtain ⟨ew,avoid⟩ := mem_missed.mp he
    refine ⟨e::M,List.cons_subset.mpr ⟨ew,sub⟩,List.pairwise_cons.mpr ⟨?_,sp⟩,
      by simp [len],?_⟩
    · exact fun f hf x hx y hy hyx => avoid x hx (List.mem_flatMap.mpr
        ⟨y,List.mem_flatten.mpr ⟨f,hf,hy⟩,hyx⟩)
    · rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
      have r := Nat.mul_le_mul_left (C^s) le
      rw [Nat.mul_left_comm (C^s) (2*C-1)] at r
      rw [Nat.mul_comm ((2*C-1)^s) (2*C-1),Nat.mul_assoc]
      exact Nat.le_trans r (Nat.mul_le_mul_left _ h)

private theorem bernoulli (a n : Nat) :
    (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc a ((a+1)^n)]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    rw [← Nat.mul_assoc,Nat.mul_right_comm,Nat.mul_right_comm (a+n)]
    exact Nat.mul_le_mul_right _ (by grind)

theorem decay {C m s : Nat} (hc : 0 < C) (eq : s = 4*C*m) :
    2^m * ((2*C-1)^s * 2^m) ≤ 2^s * C^s := by
  let a := 2*C-1
  have ha : a+1 = 2*C := by unfold a; omega
  have hb : 0 < a := by omega
  have h : 2*a^(2*C) ≤ (2*C)^(2*C) := by
    have r := bernoulli a (2*C)
    rw [ha] at r
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) r
  have r := Nat.pow_le_pow_left h (m+m)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
    show 2*C*(m+m) = s by grind,Nat.pow_add,Nat.mul_pow] at r
  rw [← Nat.mul_assoc,Nat.mul_right_comm]
  exact r

theorem simultaneous {F W : Rows} {B : Balls} {N C R m : Nat}
    (pos : 0 < N) (hc : 0 < C) (small : ∀ x, (B x).length ≤ R)
    (four : ∀ e ∈ W, e.length ≤ 4) (cap : W.length ≤ C*N)
    (few : F.length ≤ 2^m)
    (many : ∀ D : List Nat, D.length ≤ 4*R*(4*C*m) → ∀ A ∈ F, N ≤ hits (missed W D) A) :
    ∃ M : Rows, M ⊆ W ∧ Spaced B M ∧ M.length ≤ 4*C*m ∧ ∀ A ∈ F, m ≤ hits M A := by
  by_cases ne : F = []
  · exact ⟨[],by simp,List.Pairwise.nil,by simp,by simp [ne]⟩
  let s := 4*C*m
  obtain ⟨M,sub,sp,len,h⟩ := iterate pos ne small four cap s many
  refine ⟨M,sub,sp,Nat.le_of_eq len,?_⟩
  intro A ha
  have unit : 2^misses M A ≤ mass F M := by
    clear h few ne many
    induction F with
    | nil => contradiction
    | cons X F ih =>
      change _ ≤ 2^misses M X + mass F M
      rcases List.mem_cons.mp ha with rfl|u
      · omega
      · exact Nat.le_trans (ih u) (Nat.le_add_left _ _)
  have pow : 2^(m + misses M A) ≤ 2^s := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := s) hc)
    rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (2^misses M A)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul_left _ unit) (Nat.le_trans h (Nat.mul_le_mul_left _ few))))
      (decay hc rfl)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow
  have := hits_add M A
  omega

end Erdos1206.Simultaneous
