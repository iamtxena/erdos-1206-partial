import Erdos1206.Chain
import Erdos1206.UniformBits
import Erdos1206.Half

/-!
Cost of capturing uniform independent subsets with partial containers.
G is a subfamily of F. An omitted vertex of G-degree at most D charges
a factor 1+(7/8)^D. We pay once for changing the reference partition
function from F to G. A transversal of the extra rows bounds this cost.
-/
namespace Erdos1206.Capture
noncomputable section
open Classical Partition Concentration FreeBits Half

variable {α : Type} {G F : List (List α)} {V U T : List α} {D m : Nat}

def deg (G : List (List α)) (x : α) := (G.filter fun e => decide (x ∈ e)).length

theorem deg_le (V : List α) (G : List (List α)) (x : α) :
    (triplesAt V G x).length ≤ deg G x := by
  have eq : G.filter (fun e => decide (x ∈ e ∧ e ⊆ V)) =
      (G.filter fun e => decide (x ∈ e)).filter fun e => decide (e ⊆ V) := by
    rw [List.filter_filter]
    congr 1; funext e; apply Bool.eq_iff_iff.mpr; simp [and_comm]
  rw [triplesAt,List.length_map,eq]
  exact List.length_filter_le _ _

/-- Adjoining a point while keeping the other rows in force. -/
theorem grow {x : α} (nd : (x::V).Nodup) (four : ∀ e ∈ G, e.Nodup ∧ e.length = 4)
    (low : deg G x ≤ D) :
    (8^D+7^D)*Z 1 1 V G ≤ 8^D*Z 1 1 (x::V) G := by
  have odd := induced_odds nd List.mem_cons_self G four
  have sp := erase_count nd List.mem_cons_self G
  simp only [List.erase_cons_head] at odd sp
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (deg_le (x::V) G x) low)
  have t := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 7 ≤ 8) d) odd
  rw [Nat.add_mul,← sp,Nat.mul_add, Nat.pow_add,Nat.pow_add]
  exact Nat.add_le_add_left (by
    simp only [Nat.mul_left_comm (_ ^ d),← Nat.mul_assoc] at t
    exact t) _

theorem many (nd : (U ++ T).Nodup) (four : ∀ e ∈ G, e.Nodup ∧ e.length = 4)
    (low : ∀ x ∈ U, deg G x ≤ D) :
    (8^D+7^D)^U.length * Z 1 1 T G ≤ (8^D)^U.length * Z 1 1 (U++T) G := by
  induction U with
  | nil => simp
  | cons x U ih =>
    rw [List.cons_append] at nd ⊢
    have h := ih (List.nodup_cons.mp nd).2 (fun y hy => low y (.tail _ hy))
    have step := grow nd four (low x (.head _))
    rw [List.length_cons,Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
    rw [Nat.mul_left_comm, Nat.mul_comm (8^D) ((8^D)^U.length), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ step

/-- The probability of staying inside C under the G-law decays
exponentially in the number of omitted points. -/
theorem omit_bound (nd : V.Nodup) (four : ∀ e ∈ G, e.Nodup ∧ e.length = 4)
    (sub : G ⊆ F) (C : List α) (miss : m ≤ out (mem' C) V)
    (low : ∀ x ∈ V, x ∉ C → deg G x ≤ D) :
    (8^D+7^D)^m * mass 1 1 V (fun A => A ⊆ C ∧ free F A) ≤ (8^D)^m * Z 1 1 V G := by
  have perm : (keep C V ++ portion C V).Perm V := by
    simpa [keep,portion] using List.filter_append_perm (fun x => decide (x ∉ C)) V
  have h := many (perm.symm.nodup nd) four (D := D) (fun x hx =>
    low x (List.mem_filter.mp hx).1 (of_decide_eq_true (List.mem_filter.mp hx).2))
  rw [Swap.Z_perm perm,Chain.keep_length] at h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le miss
  rw [hd,Nat.pow_add,Nat.pow_add] at h
  rw [part_count]
  have z : Z 1 1 (portion C V) F ≤ Z 1 1 (portion C V) G :=
    mass_mono 1 1 _ fun A fr e he => fr e (sub he)
  have pos : 0 < (8^D)^d := Nat.pow_pos (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc,Nat.mul_comm ((8^D)^d),← Nat.mul_assoc,
    Nat.mul_comm ((8^D)^d)]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)) z) h

/-- A common prefix family G may be used for a whole list. No
assumption that this list covers all independent subsets. -/
theorem list_bound (nd : V.Nodup) (four : ∀ e ∈ G, e.Nodup ∧ e.length = 4)
    (sub : G ⊆ F) (Cs : List (List α)) (miss : ∀ C ∈ Cs, m ≤ out (mem' C) V)
    (low : ∀ C ∈ Cs, ∀ x ∈ V, x ∉ C → deg G x ≤ D) :
    (8^D+7^D)^m * mass 1 1 V (fun A => ∃ C ∈ Cs, A ⊆ C ∧ free F A) ≤
      Cs.length * ((8^D)^m * Z 1 1 V G) := by
  let g (C : List α) : Event α := fun A => A ⊆ C ∧ free F A
  refine Nat.le_trans (Nat.mul_le_mul_left _ (any_le V Cs g)) ?_
  change (8^D+7^D)^m * sum Cs (fun C => mass 1 1 V (g C)) ≤ _
  rw [← Half.mul,← Half.const]
  exact mono (fun C hc => omit_bound nd four sub C (miss C hc) (low C hc))

theorem transfer (V B : List α)
    (hit : ∀ e ∈ F, e ∉ G → ∃ x ∈ e, x ∈ B) :
    Z 1 1 V G ≤ 2 ^ cnt (mem' B) V * Z 1 1 V F := by
  have lower : Z 1 1 (keep B V) G ≤ Z 1 1 V F := by
    refine mass_sublist List.filter_sublist (free G) (free F) ?_
    intro A a fr e he s
    by_cases h : e ∈ G
    · exact fr e h s
    obtain ⟨x,hx,bx⟩ := hit e he h
    exact (of_decide_eq_true (List.mem_filter.mp (a.subset (s hx))).2) bx
  exact Nat.le_trans (lift B V (free G) (free G)
    (fun _ => free_down G List.filter_sublist.subset)) (Nat.mul_le_mul_left _ lower)

theorem sparse_tail (nd : V.Nodup) (four : ∀ e ∈ G, e.Nodup ∧ e.length = 4)
    (sub : G ⊆ F) (Cs : List (List α)) (miss : ∀ C ∈ Cs, m ≤ out (mem' C) V)
    (low : ∀ C ∈ Cs, ∀ x ∈ V, x ∉ C → deg G x ≤ D)
    (B : List α) (hit : ∀ e ∈ F, e ∉ G → ∃ x ∈ e, x ∈ B) :
    (8^D+7^D)^m * mass 1 1 V (fun A => ∃ C ∈ Cs, A ⊆ C ∧ free F A) ≤
      Cs.length * ((8^D)^m * (2 ^ cnt (mem' B) V * Z 1 1 V F)) :=
  Nat.le_trans (list_bound nd four sub Cs miss low)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (transfer V B hit)))

end
end Erdos1206.Capture
