import Erdos1206.Partition

/-! A sharp one-vertex test for extracting an independent set under the
uniform law. Conditioning on earlier vertices being present can only
reduce the *count* of states in which x is blocked. -/
namespace Erdos1206.Partition
noncomputable section
open Classical

variable {α : Type} {V : List α} {F : List (List α)} {x : α}

/-- Insertion loss on a cylinder is at most the full insertion loss. -/
theorem hit_step (nd : V.Nodup) (hx : x ∈ V) (F : List (List α)) (B : List α)
    (out : x ∉ B) :
    hit 1 1 V F B + 2*hit 1 1 V F [x] ≤ Z 1 1 V F + 2*hit 1 1 V F (x :: B) := by
  let ok : Event α := fun A => free F (x::A)
  have old := split 1 1 V (free F) ok
  have withB := split 1 1 V (fun A => B ⊆ A ∧ free F A) ok
  have le := mass_mono 1 1 V (g := fun A => ¬ok A ∧ (B ⊆ A ∧ free F A))
    (h := fun A => ¬ok A ∧ free F A) (fun _ h => ⟨h.1,h.2.2⟩)
  have ins (A : List α) (h : ok A) : free F A :=
    free_down F (List.subset_cons_of_subset x (List.Subset.refl _)) h
  have one : (fun A => ok A ∧ free F A) = ok := by
    funext A; exact propext ⟨And.left,fun h => ⟨h,ins A h⟩⟩
  have two : (fun A => ok A ∧ (B ⊆ A ∧ free F A)) =
      (fun A => B ⊆ x :: A ∧ free F (x::A)) := by
    funext A; apply propext
    exact ⟨fun h => ⟨List.subset_cons_of_subset _ h.2.1,h.1⟩,
      fun h => ⟨h.2,fun y hy => (List.mem_cons.mp (h.1 hy)).resolve_left
        (fun eq => out (eq ▸ hy)),ins A h.2⟩⟩
  have p := pin_one 1 1 nd hx (g := free F) (fun _ _ s _ => free_down F s)
  have q := pin_one 1 1 nd hx (g := fun A => B ⊆ A ∧ free F A)
    (fun _ _ s t h => ⟨List.Subset.trans h.1 t,free_down F s h.2⟩)
  rw [one] at old
  rw [two] at withB
  simp only [hit,Z,List.cons_subset,List.nil_subset,and_true,and_assoc]
  unfold ok at *
  omega

/-- If every point of a four-set passes threshold (7Z+8H)/15, its
joint count must exceed H. At H=0 the constant is sharp on one row. -/
theorem four_high {a b c d : α} {H : Nat} (nd : V.Nodup)
    (four : [a,b,c,d].Nodup) (sub : [a,b,c,d] ⊆ V)
    (hi : ∀ x ∈ [a,b,c,d], 7*Z 1 1 V F + 8*H < 15*hit 1 1 V F [x]) :
    H < hit 1 1 V F [a,b,c,d] := by
  obtain ⟨oa,tail⟩ := List.nodup_cons.mp four
  obtain ⟨ob,tail⟩ := List.nodup_cons.mp tail
  obtain ⟨oc,_⟩ := List.nodup_cons.mp tail
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  have := hit_step nd (sub ha) F _ oa
  have := hit_step nd (sub hb) F _ ob
  have := hit_step nd (sub hc) F _ oc
  have := hi a ha
  have := hi b hb
  have := hi c hc
  have := hi d hd
  omega

theorem row_ceiling {a b c d : α} (nd : V.Nodup) (four : [a,b,c,d].Nodup)
    (sub : [a,b,c,d] ⊆ V) (mem : [a,b,c,d] ∈ F) :
    ∃ x ∈ [a,b,c,d], 15*hit 1 1 V F [x] ≤ 7*Z 1 1 V F := by
  apply Classical.byContradiction
  intro no
  have h := four_high (F := F) (H := 0) nd four sub (fun x hx => by
    have := Nat.lt_of_not_ge (fun le => no ⟨x,hx,le⟩)
    simpa using this)
  have z : mass 1 1 V (fun _ => False) = 0 := by
    clear no h sub nd
    induction V <;> simp_all [mass]
  have zero := mass_mono 1 1 V (h := fun _ => False)
    (g := fun A => [a,b,c,d] ⊆ A ∧ free F A) (fun _ t => t.2 _ mem t.1)
  exact Nat.not_lt_of_ge (Nat.le_trans zero (Nat.le_of_eq z)) h

end
end Erdos1206.Partition
