import Erdos1206.Partition

/-!
Repeatedly query a forbidden pattern of bits. Reveal the bits in
order only until the first zero. Every such reply is one subproblem.
The answer consisting entirely of ones kills all its states.
For a row transverse to independent parts the tests below are just
lower bounds on the two one-bit probabilities in each separate part.
-/
namespace Erdos1206.TransversalSearch

variable {α : Type}
abbrev Bits (α : Type) := List (α → Bool)

def hit (W : List α) : Bits α → List α
  | [] => W
  | b::R => hit (W.filter b) R

def replies (W : List α) : Bits α → List (List α)
  | [] => []
  | b::R => (W.filter fun a => !b a) :: replies (W.filter b) R

/-- At each step along the all-ones branch, inclusion has probability
at least 1/k and exclusion at least 1/d. They need not be comparable. -/
def balanced (k d : Nat) (W : List α) : Bits α → Prop
  | [] => True
  | b::R => W.length ≤ k * (W.filter b).length ∧
      W.length ≤ d * (W.filter fun a => !b a).length ∧ balanced k d (W.filter b) R

theorem mem_hit {W : List α} {R : Bits α} {a : α} :
    a ∈ hit W R ↔ a ∈ W ∧ ∀ b ∈ R, b a = true := by
  induction R generalizing W with
  | nil => simp [hit]
  | cons b R ih => simp [hit,ih,and_assoc]

theorem hit_lower {k d : Nat} {W : List α} {R : Bits α} (h : balanced k d W R) :
    W.length ≤ k^R.length * (hit W R).length := by
  induction R generalizing W with
  | nil => simp [hit]
  | cons b R ih =>
    rw [hit,List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans h.1 (Nat.mul_le_mul_left _ (ih h.2.2))

theorem reply_lower {k d : Nat} {W U : List α} {R : Bits α} (pk : 0 < k)
    (h : balanced k d W R) (u : U ∈ replies W R) :
    W.length ≤ k^(R.length-1) * d * U.length := by
  induction R generalizing W with
  | nil => simp [replies] at u
  | cons b R ih =>
    rw [replies] at u
    rw [List.length_cons,Nat.add_sub_cancel,Nat.mul_assoc]
    rcases List.mem_cons.mp u with rfl|u
    · exact Nat.le_trans h.2.1 (Nat.le_mul_of_pos_left _ (Nat.pow_pos pk))
    · have a := Nat.le_trans h.1 (Nat.mul_le_mul_left k (ih h.2.2 u))
      cases R with
      | nil => simp [replies] at u
      | cons c R =>
        rw [List.length_cons,Nat.add_sub_cancel,Nat.mul_assoc] at a
        rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
        exact a

def count (g : α → Bool) (W : List α) := (W.filter g).length

private theorem bisect (g b : α → Bool) (W : List α) :
    count g (W.filter fun a => !b a) + count g (W.filter b) = count g W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    unfold count at *
    simp only [List.filter_filter] at ih
    cases h : b a <;> cases u : g a <;> simp [h,u] <;> omega

theorem split (g : α → Bool) (W : List α) (R : Bits α) :
    ((replies W R).map (count g)).sum + count g (hit W R) = count g W := by
  induction R generalizing W with
  | nil => simp [replies,hit]
  | cons b R ih =>
    rw [replies,hit,List.map_cons,List.sum_cons,Nat.add_assoc,ih,bisect]

theorem sizes (W : List α) (R : Bits α) :
    ((replies W R).map List.length).sum + (hit W R).length = W.length := by
  have t : count (fun _ : α => true) = List.length := by
    funext V
    simp [count]
  simpa only [t] using split (fun _ => true) W R

/-- Only legal, balanced four-bit tests may be chosen. The strategy
can depend arbitrarily on the full history through the current state
list. No test with a surviving all-ones outcome is allowed. -/
inductive Deep (g : α → Bool) (k d : Nat) : Nat → List α → Prop
  | zero (W : List α) : Deep g k d 0 W
  | query {t : Nat} {W : List α} (R : Bits α) (len : R.length = 4)
      (bal : balanced k d W R) (kill : ∀ a ∈ hit W R, g a = false)
      (next : ∀ U ∈ replies W R, Deep g k d t U) : Deep g k d (t+1) W

private theorem combine (L : List (List α)) (g : α → Bool) (a b : Nat)
    (h : ∀ U ∈ L, a * count g U ≤ b * U.length) :
    a * (L.map (count g)).sum ≤ b * (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons U L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (h U (.head _)) (ih fun T ht => h T (.tail _ ht))

/-- If every possible sequence of replies lasts at least t queries,
the fraction of surviving states is at most (1-1/k^4)^t. -/
theorem decay {g : α → Bool} {t k d : Nat} {W : List α} (h : Deep g k d t W) :
    (k^4)^t * count g W ≤ (k^4-1)^t * W.length := by
  induction h with
  | zero W => simpa [count] using List.length_filter_le g W
  | @query t W R len bal kill _ ih =>
    have zero : count g (hit W R) = 0 := by
      rw [count,List.filter_eq_nil_iff.mpr (fun x hx => by simp [kill x hx]),List.length_nil]
    have eq := split g W R
    rw [zero,Nat.add_zero] at eq
    have low := hit_lower bal
    rw [len] at low
    have bound : k^4 * ((replies W R).map List.length).sum ≤ (k^4-1) * W.length := by
      have := congrArg (k^4 * ·) (sizes W R)
      rw [Nat.mul_add] at this
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    have s := combine (replies W R) g ((k^4)^t) ((k^4-1)^t) ih
    rw [eq] at s
    rw [Nat.pow_succ' (m := k^4) (n := t),Nat.pow_succ (k^4-1) t,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ s) (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ bound)

/-- A terminal path may choose any allowed replies. -/
inductive Path (allow : List α → Bits α → Prop) (k d : Nat) : Nat → List α → List α → Prop
  | zero (W : List α) : Path allow k d 0 W W
  | step {W U V : List α} {t : Nat} (R : Bits α) (len : R.length = 4)
      (ok : allow W R) (bal : balanced k d W R) (u : U ∈ replies W R) (rest : Path allow k d t U V) :
      Path allow k d (t+1) W V

variable {allow : List α → Bits α → Prop}

theorem path_size {k d t : Nat} {W V : List α} (pk : 0 < k) (p : Path allow k d t W V) :
    W.length ≤ (k^3*d)^t * V.length := by
  induction p with
  | zero => simp
  | step R len _ bal u _ ih =>
    have a := reply_lower pk bal u
    rw [len] at a
    rw [Nat.pow_succ' (m := k^3*d),Nat.mul_assoc]
    exact Nat.le_trans a (Nat.mul_le_mul_left _ ih)

/-- Above the decay bound every allowed strategy admits a short path to
a state list with no further balanced query. The strategy specifies
which tests may be used, for example just the first eligible row. -/
theorem short_path {g : α → Bool} {k d t : Nat} {W : List α}
    (legal : ∀ L R, allow L R → R.length = 4 ∧ ∀ a ∈ hit L R, g a = false)
    (many : (k^4-1)^t * W.length < (k^4)^t * count g W) :
    ∃ j V, j < t ∧ Path allow k d j W V ∧ ∀ R, allow V R → ¬balanced k d V R := by
  have no : ¬ Deep g k d t W := fun h => Nat.not_lt_of_ge (decay h) many
  clear many
  induction t generalizing W with
  | zero => exact (no (.zero W)).elim
  | succ t ih =>
    by_cases stop : ∀ R, allow W R → ¬balanced k d W R
    · exact ⟨0,W,Nat.succ_pos _,.zero _,stop⟩
    obtain ⟨R,h⟩ := Classical.not_forall.mp stop
    obtain ⟨ok,f⟩ := Classical.not_imp.mp h
    have bal := Classical.not_not.mp f
    obtain ⟨len,kill⟩ := legal W R ok
    have bad : ¬∀ U ∈ replies W R, Deep g k d t U := fun h => no (.query R len bal kill h)
    obtain ⟨U,hU⟩ := Classical.not_forall.mp bad
    obtain ⟨u,n⟩ := Classical.not_imp.mp hU
    obtain ⟨j,V,lt,p,d⟩ := ih n
    exact ⟨j+1,V,Nat.succ_lt_succ lt,.step R len ok bal u p,d⟩

end Erdos1206.TransversalSearch
