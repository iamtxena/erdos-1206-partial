/-! A diagonal subsequence argument for finite colourings of longer prefixes. -/
namespace Erdos1206.Compact

private def Cofinal (P : Nat → Prop) := ∀ n, ∃ t, n ≤ t ∧ P t

private theorem pigeon (m : Nat) (f : Nat → Nat) (P : Nat → Prop) (h : Cofinal P)
    (hf : ∀ t, P t → f t < m) : ∃ j, j < m ∧ Cofinal (fun t => P t ∧ f t = j) := by
  induction m generalizing P with
  | zero =>
    obtain ⟨t,_,ht⟩ := h 0
    have := hf t ht
    omega
  | succ m ih =>
    by_cases hc : Cofinal (fun t => P t ∧ f t = m)
    · exact ⟨m,by omega,hc⟩
    unfold Cofinal at hc
    obtain ⟨n,hn⟩ := Classical.not_forall.mp hc
    have h' : Cofinal (fun t => n ≤ t ∧ P t) := by
      intro k
      obtain ⟨t,ht,hp⟩ := h (k+n)
      exact ⟨t,by omega,by omega,hp⟩
    have hf' (t : Nat) (ht : n ≤ t ∧ P t) : f t < m := by
      have := hf t ht.2
      have hne : f t ≠ m := fun he => hn ⟨t,ht.1,ht.2,he⟩
      omega
    obtain ⟨j,hj,hco⟩ := ih _ h' hf'
    refine ⟨j,by omega,fun k => ?_⟩
    obtain ⟨t,ht,hp,he⟩ := hco k
    exact ⟨t,ht,hp.2,he⟩

/-- Some limit colouring agrees on each finite prefix with arbitrarily
late members of the sequence F. -/
theorem diagonal (m : Nat) (F : Nat → Nat → Nat) (hf : ∀ n i, F n i < m) :
    ∃ g : Nat → Nat, (∀ i, g i < m) ∧
      ∀ N B, ∃ n, B ≤ n ∧ ∀ i ≤ N, g i = F n i := by
  let S := {P : Nat → Prop // Cofinal P}
  have pick (i : Nat) (s : S) := pigeon m (fun n => F n i) s.val s.property
    (fun n _ => hf n i)
  let c (i : Nat) (s : S) := Classical.choose (pick i s)
  let step (i : Nat) (s : S) : S :=
    ⟨fun n => s.val n ∧ F n i = c i s, (Classical.choose_spec (pick i s)).2⟩
  let seq : Nat → S := Nat.rec (motive := fun _ => S)
    ⟨fun _ => True, fun n => ⟨n,Nat.le_refl _,trivial⟩⟩ step
  let g (i : Nat) := c i (seq i)
  have he (k n : Nat) (hn : (seq k).val n) (i : Nat) (hi : i < k) : g i = F n i := by
    induction k with
    | zero => omega
    | succ k ih =>
      change (seq k).val n ∧ F n k = g k at hn
      rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl | h
      · exact hn.2.symm
      · exact ih hn.1 h
  refine ⟨g, fun i => (Classical.choose_spec (pick i (seq i))).1, fun N B => ?_⟩
  obtain ⟨n,hn,hp⟩ := (seq (N+1)).property B
  exact ⟨n,hn,fun i hi => he (N+1) n hp i (by omega)⟩

end Erdos1206.Compact
