import Erdos1206.Mixture

/-!
Cheap row tests versus uniform laws on sublists. A token e costs c(e)
and is tested against every member of F. The incidence relation is
arbitrary. There are no assumptions on the size or maximum degree of
the pool of tests.
-/
namespace Erdos1206.Profile
open MinimalCover.Mixture
variable {α β : Type} (hit : α → β → Bool) (c : β → Nat)

def hits (F : List α) (e : β) := (F.filter fun x => hit x e).length

def Law (F : List α) (E : List β) (Q : Nat) :=
  ∃ G : List α, G.Sublist F ∧ G ≠ [] ∧ ∀ e ∈ E, Q * hits hit G e ≤ c e * G.length

private theorem restrict_law {F G : List α} {E : List β} {Q : Nat}
    (no : ¬ Law hit c F E Q) (sub : G.Sublist F) : ¬ Law hit c G E Q := by
  rintro ⟨A,h,n,p⟩
  exact no ⟨A,h.trans sub,n,p⟩

/-- While at least B targets remain, pay at most Q/B for each removed
target on average. The inequality is written without division. -/
theorem phase (F : List α) (E : List β) (Q B : Nat) (pos : 0 < B) (no : ¬ Law hit c F E Q) :
    ∃ (M : List β) (G : List α), M ⊆ E ∧ G.Sublist F ∧ G.length < B ∧
      B * (M.map c).sum + Q * G.length ≤ Q * F.length ∧
      ∀ x ∈ F, x ∈ G ∨ ∃ e ∈ M, hit x e = true := by
  induction F using (measure List.length).wf.induction with
  | h F ih =>
    by_cases small : F.length < B
    · exact ⟨[],F,by simp,List.Sublist.refl _,small,by simp,fun _ h => .inl h⟩
    obtain ⟨e,he,exp⟩ : ∃ e ∈ E, c e * F.length < Q * hits hit F e := by
      apply Classical.byContradiction
      intro none
      exact no ⟨F,List.Sublist.refl _,by intro h; simp [h,pos] at small,fun e he =>
        Nat.le_of_not_gt (fun h => none ⟨e,he,h⟩)⟩
    let T := F.filter fun x => !hit x e
    have split : hits hit F e + T.length = F.length := filter_split' _ _
    have short : T.length < F.length := by
      have := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) exp)
      omega
    have sub : T.Sublist F := List.filter_sublist
    obtain ⟨M,G,me,gt,sz,pay,cover⟩ := ih T short (restrict_law hit c no sub)
    refine ⟨e::M,G,List.cons_subset.mpr ⟨he,me⟩,gt.trans sub,sz,?_,fun x hx => ?_⟩
    · have step : B * c e ≤ Q * hits hit F e :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_gt small))
          (by rw [Nat.mul_comm]; omega)
      have := congrArg (Q * ·) split
      rw [Nat.mul_add] at this
      rw [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
    · by_cases yes : hit x e = true
      · exact .inr ⟨e,.head _,yes⟩
      rcases cover x (List.mem_filter.mpr ⟨hx,by simp [yes]⟩) with g|⟨f,hf,h⟩
      · exact .inl g
      · exact .inr ⟨f,.tail _ hf,h⟩

theorem cheap (F : List α) (E : List β) (Q k : Nat) (few : F.length ≤ 2^k)
    (no : ¬ Law hit c F E Q) :
    ∃ M : List β, M ⊆ E ∧ (M.map c).sum ≤ (2*k+1)*Q ∧
      ∀ x ∈ F, ∃ e ∈ M, hit x e = true := by
  induction k generalizing F with
  | zero =>
    obtain ⟨M,G,sub,_,sz,pay,cover⟩ := phase hit c F E Q 1 (by decide) no
    have le := Nat.mul_le_mul_left Q few
    simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul] at le pay
    refine ⟨M,sub,by simp; omega,fun x hx => (cover x hx).resolve_left ?_⟩
    exact fun h => by have := List.length_pos_of_mem h; omega
  | succ k ih =>
    obtain ⟨M,G,sub,t,sz,pay,cover⟩ := phase hit c F E Q (2^k) (Nat.pow_pos (by decide)) no
    obtain ⟨R,r,p,u⟩ := ih G (Nat.le_of_lt sz) (restrict_law hit c no t)
    refine ⟨M++R,List.append_subset.mpr ⟨sub,r⟩,?_,fun x hx => ?_⟩
    · have le : (M.map c).sum ≤ 2*Q := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n:=k))
        calc
          _ ≤ Q * F.length := by omega
          _ ≤ Q * 2^(k+1) := Nat.mul_le_mul_left _ few
          _ = _ := by rw [Nat.pow_succ]; grind
      rw [List.map_append,List.sum_append]
      grind
    · rcases cover x hx with g|⟨e,he,h⟩
      · obtain ⟨e,he,h⟩ := u x g
        exact ⟨e,List.mem_append_right _ he,h⟩
      · exact ⟨e,List.mem_append_left _ he,h⟩

/-- Either a uniform distribution on targets with every row probability
at most c(e)/Q, or one subfamily hitting every target at small total cost. -/
theorem alternative (F : List α) (E : List β) (Q k : Nat) (few : F.length ≤ 2^k) :
    Law hit c F E Q ∨
    ∃ M : List β, M ⊆ E ∧ (M.map c).sum ≤ (2*k+1)*Q ∧
      ∀ x ∈ F, ∃ e ∈ M, hit x e = true := by
  by_cases h : Law hit c F E Q
  · exact .inl h
  · exact .inr (cheap hit c F E Q k few h)

/-- Finite dual estimate. G records the law by multiplicities and W
records integer row penalties. For deletion cost d and penalty unit
B, a uniform lower bound z on penalized cost gives a lower bound
on expected deletions after subtracting the cap costs. -/
theorem penalty (G : List α) (W : List β) (d : α → Nat) (Q B z : Nat)
    (caps : ∀ e ∈ W, Q * hits hit G e ≤ c e * G.length)
    (test : ∀ x ∈ G, z ≤ B*d x + (W.filter (hit x)).length) :
    Q * (G.length * z) ≤ Q * (B * (G.map d).sum) + (W.map c).sum * G.length := by
  have swap : (G.map fun x => (W.filter (hit x)).length).sum =
      (W.map (hits hit G)).sum := by
    clear caps test
    induction W with
    | nil => simp [List.map_const',List.sum_replicate_nat]
    | cons e W ih =>
      rw [List.map_cons,List.sum_cons,← ih]
      clear ih
      induction G with
      | nil => simp [hits]
      | cons x G ih =>
        cases h : hit x e <;> simp [hits,h] at ih ⊢ <;> omega
  have cost : Q * (W.map (hits hit G)).sum ≤ (W.map c).sum * G.length := by
    clear test swap
    induction W with
    | nil => simp
    | cons e W ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul]
      exact Nat.add_le_add (caps e (.head _)) (ih fun f hf => caps _ (.tail _ hf))
  have dc : (G.map fun x => B*d x).sum = B * (G.map d).sum := by
    clear test caps swap cost
    induction G with
    | nil => simp
    | cons x G ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  have pay := sum_le_sum G (fun _ => z) (fun x => B*d x + (W.filter (hit x)).length) test
  rw [sum_add G (fun x => B*d x) (fun x => (W.filter (hit x)).length),dc,swap,
    List.map_const',List.sum_replicate_nat] at pay
  exact Nat.le_trans (Nat.mul_le_mul_left Q pay) (by rw [Nat.mul_add]; omega)

end Erdos1206.Profile
