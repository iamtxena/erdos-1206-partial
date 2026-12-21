import Erdos1206.CubeProgression

/-! Six additive collisions on seven points, with the incidences of
six complements of lines of the Fano plane. The labels in Faces and
Corner are the actual values, e.g. cubes, not their roots. -/
namespace Erdos1206.Corner

def Edge (a b c d : Nat) := a+b = c+d ∨ a+c = b+d ∨ a+d = b+c

/-- A fixed triple of positive cubes has at most one completion.
The off-diagonal cases would give a progression with nonzero centre. -/
theorem completion {a b c d e : Nat}
    (u : Edge (a^3) (b^3) (c^3) (d^3)) (v : Edge (a^3) (b^3) (c^3) (e^3))
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) : d = e := by
  have ha : d^3+e^3 ≠ a^3+a^3 := fun h => ad (CubeProgression.natural h).1.symm
  have hb : d^3+e^3 ≠ b^3+b^3 := fun h => bd (CubeProgression.natural h).1.symm
  have hc : d^3+e^3 ≠ c^3+c^3 := fun h => cd (CubeProgression.natural h).1.symm
  apply (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp
  unfold Edge at u v
  omega

variable {w x y z a b c : Nat}

def Faces (w x y z a b c : Nat) :=
  Edge w x b c ∧ Edge w y a c ∧ Edge w z a b ∧
  Edge x y a b ∧ Edge x z a c ∧ Edge y z b c

def Sums (x y z a b c : Nat) := x+a = y+b ∧ x+a = z+c

def Seven (w x y z a b c : Nat) := Sums x y z a b c ∧ w+(x+a) = a+b+c

/-- For three pairs with collisions between every two, any common
sum for two pairs forces the same sum for all three pairs. -/
theorem star (h : [x,y,z,a,b,c].Nodup)
    (u : Edge x y a b) (v : Edge x z a c) (t : Edge y z b c)
    (s : x+a = y+b ∨ x+a = z+c ∨ y+b = z+c) : Sums x y z a b c := by
  simp at h
  unfold Edge at u v t
  unfold Sums
  grind

theorem of_sums (h : [w,x,y,z,a,b,c].Nodup) (f : Faces w x y z a b c)
    (s : Sums x y z a b c) :
    Seven w x y z a b c ∧ ¬ Edge w x y z := by
  simp at h
  obtain ⟨fx,fy,fz,_⟩ := f
  unfold Edge at fx fy fz
  unfold Seven Sums Edge
  unfold Sums at s
  grind

/-- One of four possible choices of the unpaired point has the required
three equal sums. A seventh collision on the four degree-three points
is impossible. -/
theorem classify (h : [w,x,y,z,a,b,c].Nodup) (f : Faces w x y z a b c) :
    (Seven w x y z a b c ∨ Seven x w z y a b c ∨
     Seven y z w x a b c ∨ Seven z y x w a b c) ∧ ¬ Edge w x y z := by
  have h' := h
  simp at h'
  have fw := f
  unfold Faces Edge at fw
  have fx : Faces x w z y a b c := by unfold Faces Edge; grind
  have fy : Faces y z w x a b c := by unfold Faces Edge; grind
  have fz : Faces z y x w a b c := by unfold Faces Edge; grind
  have aux {w x y z : Nat} (h : [w,x,y,z,a,b,c].Nodup) (t : Faces w x y z a b c)
      (hs : x+a = y+b ∨ x+a = z+c ∨ y+b = z+c) :
      Seven w x y z a b c ∧ ¬ Edge w x y z :=
    of_sums h t (star (List.nodup_cons.mp h).2 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 hs)
  by_cases hw : x+a = y+b ∨ x+a = z+c ∨ y+b = z+c
  · have g := aux h f hw
    exact ⟨Or.inl g.1,g.2⟩
  by_cases hx : w+a = z+b ∨ w+a = y+c ∨ z+b = y+c
  · have g := aux (by simp; grind) fx hx
    exact ⟨Or.inr (Or.inl g.1),by have := g.2; unfold Edge at this ⊢; grind⟩
  by_cases hy : z+a = w+b ∨ z+a = x+c ∨ w+b = x+c
  · have g := aux (by simp; grind) fy hy
    exact ⟨Or.inr (Or.inr (Or.inl g.1)),by have := g.2; unfold Edge at this ⊢; grind⟩
  have hz : y+a = x+b ∨ y+a = w+c ∨ x+b = w+c := by
    obtain ⟨_,_,u,v,t,k⟩ := fw
    have he : x+y = a+b → w+z = a+b → x+z = a+c → w+y = a+c → False := by grind
    grind
  have g := aux (by simp; grind) fz hz
  exact ⟨Or.inr (Or.inr (Or.inr g.1)),by have := g.2; unfold Edge at this ⊢; grind⟩

theorem seven_faces (s : Seven w x y z a b c) : Faces w x y z a b c := by
  unfold Seven Sums at s
  unfold Faces Edge
  omega

/-- Every cover of the six faces costs at least six for vertex prices
2 on the four degree-three points and 3 on the three degree-four points. -/
theorem price (w x y z a b c : Nat) (u : 1 ≤ w+x+b+c)
    (v : 1 ≤ w+y+a+c) (t : 1 ≤ w+z+a+b) (i : 1 ≤ x+y+a+b)
    (j : 1 ≤ x+z+a+c) (k : 1 ≤ y+z+b+c) :
    6 ≤ 2*(w+x+y+z)+3*(a+b+c) := by
  by_cases h : 2 ≤ a+b+c
  · omega
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  have hc : c = 0 ∨ c = 1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> omega

end Erdos1206.Corner
