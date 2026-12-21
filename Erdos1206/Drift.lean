/-!
One-step algebra for selecting vertices in a sparse 4-uniform hypergraph.
A type j edge has j other open vertices. Its weight is j*s^(j-1)/q^j,
where s decreases by 2h each step and q changes by a factor A/(A+u).
The inequalities clear the denominators after multiplying by q^j.
-/
namespace Erdos1206.Drift

def coeff (j s : Nat) := j*s^(j-1)

/-- If loss probability is at least j*u/(A+u) and transition probability
to the next lower type is j*h/q, the expected next contribution is at
most the current one. Here s and h are in common integer units. -/
theorem step (A u s h j : Nat) (hu : 3*u ≤ A) (hj : 1 ≤ j) (ht : j ≤ 3) :
    (A+u-j*u)*(A+u)^(j-1)*coeff j s +
      j*h*A*(A+u)^(j-1)*coeff (j-1) s ≤ A^j*coeff j (s+2*h) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hu
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
  · simp [coeff]
  · rw [show A+u-2*u = 2*u+k by omega,hk]
    simp only [coeff]
    grind
  · rw [show A+u-3*u = u+k by omega,hk]
    simp only [coeff]
    grind

/-- Each pair of vertices lies on at most one edge. Vertices and edge
identifiers are natural numbers and I denotes incidence. -/
def Linear (I : Nat → Nat → Prop) : Prop :=
  ∀ a b i j, a ≠ b → I a i → I b i → I a j → I b j → i = j

def NoTriangle (I : Nat → Nat → Prop) : Prop :=
  ∀ a b c i j k, a ≠ b → b ≠ c → c ≠ a → i ≠ j → j ≠ k → k ≠ i →
    I a i → I b i → I b j → I c j → I c k → I a k → False

def NoSquare (I : Nat → Nat → Prop) : Prop :=
  ∀ a b c d i j k l, [a,b,c,d].Nodup → [i,j,k,l].Nodup →
    I a i → I b i → I b j → I c j → I c k → I d k → I d l → I a l → False

/-- A closing edge contains exactly the two open vertices x and y. -/
def Closes (I : Nat → Nat → Prop) (O : Nat → Prop) (x y : Nat) :=
  x ≠ y ∧ ∃ e, I x e ∧ I y e ∧ ∀ z, O z → I z e → z = x ∨ z = y

/-- An open arm is affected if it is selected itself or closed by x. -/
def Affected (I : Nat → Nat → Prop) (O : Nat → Prop) (v x y : Nat) :=
  O y ∧ v ≠ y ∧ (∃ i, I v i ∧ I y i) ∧ (x = y ∨ Closes I O x y)

variable {I : Nat → Nat → Prop} {O : Nat → Prop} {v x a b : Nat}

private theorem selected (lin : Linear I) (tri : NoTriangle I) (hv : O v) (hx : v ≠ x)
    (s : Affected I O v x x) (t : Affected I O v x b) : x = b := by
  obtain ⟨_,_,⟨i,vi,xi⟩,_⟩ := s
  obtain ⟨_,vb,⟨j,vj,bj⟩,rfl|⟨xb,k,xk,bk,hk⟩⟩ := t
  · rfl
  have vk : ¬ I v k := fun h => (hk v hv h).elim hx vb
  have ij : i ≠ j := by
    rintro rfl
    exact vk (lin x b i k xb xi bj xk bk ▸ vi)
  exact False.elim (tri v x b i k j hx xb (Ne.symm vb)
    (fun h => vk (h ▸ vi)) (fun h => vk (h ▸ vj)) (Ne.symm ij)
    vi xi xk bk bj vj)

/-- Ignoring selection of v itself, a single action affects at most
one other open vertex on all the edges through v combined. -/
theorem single_change (lin : Linear I) (tri : NoTriangle I) (sq : NoSquare I)
    (hv : O v) (hx : v ≠ x) (s : Affected I O v x a) (t : Affected I O v x b) : a = b := by
  by_cases xa : x = a
  · subst a
    exact selected lin tri hv hx s t
  by_cases xb : x = b
  · subst b
    exact (selected lin tri hv hx t s).symm
  obtain ⟨oa,va,⟨i,vi,ai⟩,sa⟩ := s
  obtain ⟨_,vb,⟨j,vj,bj⟩,sb⟩ := t
  obtain ⟨_,k,xk,ak,hk⟩ := sa.resolve_left xa
  obtain ⟨_,l,xl,bl,hl⟩ := sb.resolve_left xb
  have vk : ¬ I v k := fun h => (hk v hv h).elim hx va
  have vl : ¬ I v l := fun h => (hl v hv h).elim hx vb
  apply Classical.byContradiction
  intro ab
  have kl : k ≠ l := fun h => (hl a oa (h ▸ ak)).elim (Ne.symm xa) ab
  by_cases ij : i = j
  · subst j
    exact tri a x b k l i (Ne.symm xa) xb (Ne.symm ab) kl
      (fun h => vl (h ▸ vi)) (fun h => vk (h ▸ vi)) ak xk xl bl bj ai
  · exact sq v a x b i k l j (by simp; grind) (by simp; grind) vi ai ak xk xl bl bj vj

end Erdos1206.Drift
