import Erdos1206.ContainerEntropy
import Erdos1206.TransversalSearch

/-!
Decode a terminal query state at activity 2^m. A set of size r has
2^(m*r) copies in the state list. Each copy spends 2^(m*(v-r))
tickets, so even all 2^v different sets fit the budget below.
-/
namespace Erdos1206.TransversalSearch
open Half

variable {α : Type}

def ticket (m v : Nat) (size : α → Nat) (x : α) := 2^(m*(v-size x))

/-- Expand each distinct state into its prescribed number of copies. -/
def weighted (m : Nat) (size : α → Nat) (L : List α) :=
  L.flatMap fun x => List.replicate (2^(m*size x)) x

theorem ticket_budget {m v : Nat} {L : List α} {size : α → Nat}
    (num : L.length ≤ 2^v) (small : ∀ a ∈ L, size a ≤ v) :
    ((weighted m size L).map (ticket m v size)).sum ≤ 2^(v+m*v) := by
  have aux (T : List α) (h : ∀ a ∈ T, size a ≤ v) :
      ((weighted m size T).map (ticket m v size)).sum = T.length * 2^(m*v) := by
    induction T with
    | nil => simp [weighted]
    | cons a T ih =>
      have t := ih (fun x hx => h x (.tail _ hx))
      rw [weighted,List.flatMap_cons,List.map_append,List.sum_append,
        List.map_replicate,List.sum_replicate_nat,List.length_cons,Nat.succ_mul]
      rw [weighted] at t
      rw [t,ticket,← Nat.pow_add,← Nat.mul_add,Nat.add_sub_of_le (h a (.head _)),Nat.add_comm]
  rw [aux L small,Nat.pow_add]
  exact Nat.mul_le_mul_right _ num

private theorem ticket_power (L : List α) (m v : Nat) (size : α → Nat) :
    2^(m*v*L.length) ≤ (L.map (ticket m v size)).prod * 2^(m * sum L size) := by
  induction L with
  | nil => simp [sum]
  | cons x L ih =>
    have step : 2^(m*v) ≤ ticket m v size x * 2^(m*size x) := by
      rw [ticket,← Nat.pow_add,← Nat.mul_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,List.map_cons,List.prod_cons]
    have eq : sum (x::L) size = size x + sum L size := rfl
    rw [eq,Nat.mul_add,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul ih step) (Nat.le_of_eq (by ac_rfl))

theorem entropy {L : List α} {m v : Nat} {size : α → Nat}
    (budget : (L.map (ticket m v size)).sum ≤ 2^(v+m*v)) :
    L.length^L.length ≤ 2^(v*L.length + m * sum L size) := by
  have a := list_amgm (L.map (ticket m v size))
  rw [List.length_map] at a
  have b := Nat.le_trans a (Nat.pow_le_pow_left budget L.length)
  rw [← Nat.pow_mul,Nat.add_mul,Nat.pow_add] at b
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := m*v*L.length) (by decide : 0 < 2))
  rw [Nat.pow_add]
  calc
    _ ≤ ((L.map (ticket m v size)).prod * 2^(m * sum L size)) * L.length^L.length :=
      Nat.mul_le_mul_right _ (ticket_power L m v size)
    _ = L.length^L.length * (L.map (ticket m v size)).prod * 2^(m * sum L size) := by ac_rfl
    _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_right _ b) (Nat.le_of_eq (by ac_rfl))

/-- The expected size pays for at most J high vertices, 3j pinned ones
and v/m low vertices. Low incidences are counted over the entire list. -/
theorem mean_bound (L : List α) (size : α → Nat) (low : List Nat) (has : α → Nat → Bool)
    {m J j v : Nat} (num : low.length ≤ v)
    (point : ∀ a ∈ L, size a ≤ J + 3*j + sum low (fun x => if has a x then 1 else 0))
    (rare : ∀ x ∈ low, m * sum L (fun a => if has a x then 1 else 0) ≤ L.length) :
    m * sum L size ≤ (m*(J+3*j)+v)*L.length := by
  have q := Half.mono point
  rw [Half.add,Half.const,Half.transpose] at q
  have t := Nat.mul_le_mul_left m q
  rw [Nat.mul_add,← Half.mul low] at t
  have r := Half.mono rare
  rw [Half.const] at r
  have z := Nat.le_trans r (Nat.mul_le_mul_right L.length num)
  rw [Nat.add_mul,Nat.mul_right_comm m (J+3*j)]
  exact Nat.le_trans t (Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) z)

theorem decode {m v s J j : Nat} {L W : List α} {size : α → Nat}
    {allow : List α → Bits α → Prop} (pm : 0 < m)
    (path : Path allow m (1+2^m) j W L)
    (start : 2^(m*s) ≤ W.length)
    (budget : (L.map (ticket m v size)).sum ≤ 2^(v+m*v))
    (mean : m * sum L size ≤ (m*(J+3*j)+v)*L.length) :
    m*s ≤ m*J + 2*v + 8*m*j := by
  have e := entropy budget
  have u := Nat.le_trans start (path_size pm path)
  have pl : 0 < L.length := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) u)
  have cap : m^3*(1+2^m) ≤ 2^(5*m) := by
    have big := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := m))) 3
    have l : 1+2^m ≤ 2^(m+1) := by
      rw [Nat.pow_succ]
      have := Nat.pow_pos (n := m) (by decide : 0 < 2)
      omega
    refine Nat.le_trans (Nat.mul_le_mul big l) ?_
    rw [← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have w := Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap j))
  rw [← Nat.pow_mul] at w
  have q := Nat.pow_le_pow_left w L.length
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at q
  have b := Nat.le_trans q (Nat.mul_le_mul_left _ e)
  rw [← Nat.pow_add] at b
  have r := Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge b (Nat.pow_lt_pow_right (by decide) h))
  apply Nat.le_of_mul_le_mul_right _ pl
  refine Nat.le_trans r (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left mean _) _) ?_)
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by grind)

end Erdos1206.TransversalSearch
