/-!
# A kernel-friendly cube-Sidon test (Round 42, Claude)

`List.Nodup` by `decide` is quadratic, and functions compiled through
`brecOn` reduce slowly in the kernel. Here every executable function is
written directly with `Nat.rec`/`List.rec` (hence `noncomputable`: they
are meant only for `decide +kernel`). A fuelled merge sort is shown to
permute its input for **every** fuel value; sortedness is never proved but
tested by `incr`. If the fuel is too small the test simply fails.
-/
namespace Erdos1206.SortCheck

/-- `incr l p`: the list is strictly increasing and its head exceeds `p`. -/
noncomputable def incr (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun a _ ih p => Nat.blt p a && ih a) l

noncomputable def mF (f : Nat) : List Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat → List Nat) (fun l m => l ++ m)
    (fun _ ih l m => List.casesOn (motive := fun _ => List Nat) l m (fun a l' =>
      List.casesOn (motive := fun _ => List Nat) m (a :: l') (fun b m' =>
        Bool.casesOn (motive := fun _ => List Nat) (Nat.ble a b)
          (b :: ih (a :: l') m') (a :: ih l' (b :: m'))))) f

noncomputable def halve (l : List Nat) : List Nat × List Nat :=
  List.rec (motive := fun _ => List Nat × List Nat) ([], [])
    (fun a _ ih => (a :: ih.2, ih.1)) l

noncomputable def ms (f : Nat) : List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun l => l)
    (fun _ ih l => List.casesOn (motive := fun _ => List Nat) l [] (fun a t =>
      List.casesOn (motive := fun _ => List Nat) t [a] (fun _ _ =>
        mF 1048576 (ih (halve l).1) (ih (halve l).2)))) f

noncomputable def rowS (a : Nat) (l : List Nat) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun b _ ih acc => ih ((a^3 + b^3) :: acc)) l

/-- All sums `a³+b³` with `a` before or equal to `b` in the list. -/
noncomputable def sums (A : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun a l ih => rowS a (a :: l) ih) A

/-! ### Soundness -/

theorem mF_perm (f : Nat) (l m : List Nat) : (mF f l m).Perm (l ++ m) := by
  induction f generalizing l m with
  | zero => exact List.Perm.refl _
  | succ f ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a l =>
      cases m with
      | nil => simp [mF]
      | cons b m =>
        show (Bool.casesOn (motive := fun _ => List Nat) (Nat.ble a b)
          (b :: mF f (a :: l) m) (a :: mF f l (b :: m))).Perm _
        cases Nat.ble a b
        · exact ((ih (a :: l) m).cons b).trans List.perm_middle.symm
        · exact (ih l (b :: m)).cons a

theorem halve_perm (l : List Nat) : ((halve l).1 ++ (halve l).2).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    show (a :: ((halve l).2 ++ (halve l).1)).Perm (a :: l)
    exact (List.perm_append_comm.trans ih).cons a

theorem ms_perm (f : Nat) (l : List Nat) : (ms f l).Perm l := by
  induction f generalizing l with
  | zero => exact List.Perm.refl _
  | succ f ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a t =>
      cases t with
      | nil => exact List.Perm.refl _
      | cons b t =>
        show (mF 1048576 (ms f (halve (a :: b :: t)).1)
          (ms f (halve (a :: b :: t)).2)).Perm _
        exact (mF_perm _ _ _).trans (((ih _).append (ih _)).trans (halve_perm _))

theorem blt_lt {p a : Nat} (h : Nat.blt p a = true) : p < a :=
  Nat.le_of_ble_eq_true h

theorem incr_cons {a : Nat} {l : List Nat} {p : Nat} :
    incr (a :: l) p = (Nat.blt p a && incr l a) := rfl

theorem incr_mono : ∀ {l : List Nat} {p q : Nat}, q ≤ p → incr l p = true → incr l q = true
  | [], _, _, _, _ => rfl
  | y :: l, p, q, hqp, hp => by
    rw [incr_cons, Bool.and_eq_true] at hp ⊢
    refine ⟨?_, hp.2⟩
    have : q < y := Nat.lt_of_le_of_lt hqp (blt_lt hp.1)
    exact Nat.ble_eq_true_of_le this

theorem incr_lt : ∀ {l : List Nat} {p : Nat}, incr l p = true → ∀ x ∈ l, p < x
  | [], _, _, _, hx => by cases hx
  | a :: l, p, h, x, hx => by
    have h' : Nat.blt p a = true ∧ incr l a = true := by
      simpa [incr] using h
    have hpa : p < a := blt_lt h'.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpa
    · exact Nat.lt_trans hpa (incr_lt h'.2 x hx)

theorem nodup_of_incr : ∀ {l : List Nat} {p : Nat}, incr l p = true → l.Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, p, h => by
    have h' : Nat.blt p a = true ∧ incr l a = true := by
      simpa [incr] using h
    exact List.nodup_cons.mpr
      ⟨fun hm => Nat.lt_irrefl a (incr_lt h'.2 a hm), nodup_of_incr h'.2⟩

/-- Sound duplicate test for any fuel. -/
theorem nodup_of_check (f : Nat) {l : List Nat} (h : incr (ms f l) 0 = true) : l.Nodup :=
  (ms_perm f l).nodup_iff.mp (nodup_of_incr h)

/-! ### From distinct sums to the cube-Sidon property -/

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: l => (a :: l).map (fun b => (a, b)) ++ pairs l

theorem rowS_eq (a : Nat) (l acc : List Nat) :
    rowS a l acc = (l.map fun b => a^3 + b^3).reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    show rowS a l ((a^3 + b^3) :: acc) = _
    rw [ih]; simp

theorem sums_perm (A : List Nat) :
    (sums A).Perm ((pairs A).map fun p => p.1^3 + p.2^3) := by
  induction A with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    show (rowS a (a :: l) (sums l)).Perm _
    rw [rowS_eq, pairs, List.map_append, List.map_map]
    exact (List.reverse_perm _).append ih

theorem mem_pairs : ∀ {A : List Nat} {a b : Nat}, incr A 0 = true →
    a ∈ A → b ∈ A → a ≤ b → (a, b) ∈ pairs A
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, a, b, h, ha, hb, hab => by
    have h' : Nat.blt 0 x = true ∧ incr l x = true := by simpa [incr] using h
    have hl := incr_lt h'.2
    have h0 : incr l 0 = true := incr_mono (Nat.zero_le _) h'.2
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd hab (Nat.not_le.mpr (hl a ha'))
      · exact List.mem_append_right _ (mem_pairs h0 ha' hb' hab)

theorem sidon_of_check (f : Nat) {A : List Nat} (hA : incr A 0 = true)
    (h : incr (ms f (sums A)) 0 = true) :
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → a = c ∧ b = d := by
  intro a ha b hb c hc d hd hab hcd he
  have hn := (sums_perm A).nodup_iff.mp (nodup_of_check f h)
  have hp := mem_pairs hA ha hb hab
  have hq := mem_pairs hA hc hd hcd
  have key : ∀ {ps : List (Nat × Nat)}, (ps.map fun p => p.1^3 + p.2^3).Nodup →
      ∀ {p q : Nat × Nat}, p ∈ ps → q ∈ ps → p.1^3 + p.2^3 = q.1^3 + q.2^3 → p = q := by
    intro ps
    induction ps with
    | nil => intro _ _ _ hp; cases hp
    | cons r ps ih =>
      intro hn p q hp hq he
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨_, hq', he.symm⟩) hn.1
      · exact absurd (List.mem_map.mpr ⟨_, hp', he⟩) hn.1
      · exact ih hn.2 hp' hq' he
  exact Prod.mk.inj (key hn hp hq he)

end Erdos1206.SortCheck
