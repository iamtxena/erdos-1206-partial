/-!
A finite obstruction to the additive reduction for m = 2.
Each call to `edge` checks a primitive collision by computation. Its four
arguments give factorizations of a,c,d,b. The 59 resulting constraints
involve only 28 prime colours. Eliminating the Boolean variables in the
specified order lets the kernel prune partial assignments early.
-/
namespace Erdos1206.Parity

private def odd (n : Nat) := decide (n%2 = 1)

private theorem add (n m : Nat) : odd (n+m) = (odd n ^^ odd m) := by
  unfold odd
  by_cases hn : n%2 = 1 <;> by_cases hm : m%2 = 1 <;>
    simp [hn,hm] <;> omega

private def Col (f : Nat → Nat) (n : Nat) (c : Bool) : Prop := 0 < n ∧ odd (f n) = c

private theorem split (f : Nat → Nat) (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
    {a b : Nat} {s t : Bool} (ha : Col f a s) (hb : Col f b t) :
    Col f (a*b) (s ^^ t) :=
  ⟨Nat.mul_pos ha.1 hb.1,by rw [hf a b ha.1 hb.1,add,ha.2,hb.2]⟩

def Obstruction (f : Nat → Nat) : Prop :=
  ∃ a b c d : Nat, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧ b ≤ 527 ∧
    a^3+b^3 = c^3+d^3 ∧ Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 ∧
    f a % 2 = f b % 2 ∧ f c % 2 = f b % 2 ∧ f d % 2 = f b % 2

private def Mixed (x y z w : Bool) : Prop := ¬ (x = w ∧ y = w ∧ z = w)

private instance (x y z w : Bool) : Decidable (Mixed x y z w) := by
  unfold Mixed
  infer_instance

private theorem edge {f : Nat → Nat} (h : ¬ Obstruction f) {a b c d : Nat}
    {x y z w : Bool} (ha : Col f a x) (hc : Col f c y) (hd : Col f d z) (hb : Col f b w)
    (he : a < c ∧ c < d ∧ d < b ∧ b ≤ 527 ∧ a^3+b^3 = c^3+d^3 ∧
      Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1) : Mixed x y z w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := he
  intro hm
  have hh {a b : Nat} (h : odd a = odd b) : a%2 = b%2 := by
    simp [odd] at h
    omega
  exact h ⟨a,b,c,d,ha.1,h1,h2,h3,h4,h5,h6,hh (ha.2.trans (hm.1.trans hb.2.symm)),
    hh (hc.2.trans (hm.2.1.trans hb.2.symm)),hh (hd.2.trans (hm.2.2.trans hb.2.symm))⟩

set_option synthInstance.maxSize 50000
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable (f : Nat → Nat) (hf : ∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y)
local infixl:70 " ⊗ " => split f hf

include hf in
/-- Every completely additive colouring mod 2 has a monochromatic primitive
collision among the first 527 positive bases. -/
theorem obstruction : Obstruction f := by
  apply Classical.byContradiction
  intro h
  have c1 : Col f 1 false := by
    have := hf 1 1 (by decide) (by decide)
    rw [Nat.mul_one] at this
    exact ⟨by decide, by rw [show f 1 = 0 by omega]; rfl⟩
  have c2 : Col f 2 (odd (f 2)) := ⟨by decide,rfl⟩
  have c3 : Col f 3 (odd (f 3)) := ⟨by decide,rfl⟩
  have c5 : Col f 5 (odd (f 5)) := ⟨by decide,rfl⟩
  have c73 : Col f 73 (odd (f 73)) := ⟨by decide,rfl⟩
  have c67 : Col f 67 (odd (f 67)) := ⟨by decide,rfl⟩
  have c11 : Col f 11 (odd (f 11)) := ⟨by decide,rfl⟩
  have c17 : Col f 17 (odd (f 17)) := ⟨by decide,rfl⟩
  have c19 : Col f 19 (odd (f 19)) := ⟨by decide,rfl⟩
  have c29 : Col f 29 (odd (f 29)) := ⟨by decide,rfl⟩
  have c23 : Col f 23 (odd (f 23)) := ⟨by decide,rfl⟩
  have c7 : Col f 7 (odd (f 7)) := ⟨by decide,rfl⟩
  have c31 : Col f 31 (odd (f 31)) := ⟨by decide,rfl⟩
  have c167 : Col f 167 (odd (f 167)) := ⟨by decide,rfl⟩
  have c59 : Col f 59 (odd (f 59)) := ⟨by decide,rfl⟩
  have c97 : Col f 97 (odd (f 97)) := ⟨by decide,rfl⟩
  have c61 : Col f 61 (odd (f 61)) := ⟨by decide,rfl⟩
  have c41 : Col f 41 (odd (f 41)) := ⟨by decide,rfl⟩
  have c47 : Col f 47 (odd (f 47)) := ⟨by decide,rfl⟩
  have c79 : Col f 79 (odd (f 79)) := ⟨by decide,rfl⟩
  have c37 : Col f 37 (odd (f 37)) := ⟨by decide,rfl⟩
  have c53 : Col f 53 (odd (f 53)) := ⟨by decide,rfl⟩
  have c89 : Col f 89 (odd (f 89)) := ⟨by decide,rfl⟩
  have c163 : Col f 163 (odd (f 163)) := ⟨by decide,rfl⟩
  have c101 : Col f 101 (odd (f 101)) := ⟨by decide,rfl⟩
  have c43 : Col f 43 (odd (f 43)) := ⟨by decide,rfl⟩
  have c151 : Col f 151 (odd (f 151)) := ⟨by decide,rfl⟩
  have c83 : Col f 83 (odd (f 83)) := ⟨by decide,rfl⟩
  have c149 : Col f 149 (odd (f 149)) := ⟨by decide,rfl⟩
  have e1 := edge h c1 (c3 ⊗ c3) (c2 ⊗ c5) (c2 ⊗ c2 ⊗ c3) (by decide)
  have e2 := edge h c2 (c3 ⊗ c3) (c3 ⊗ c5) (c2 ⊗ c2 ⊗ c2 ⊗ c2) (by decide)
  have e3 := edge h c1 c73 (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c3 ⊗ c3) (c2 ⊗ c3 ⊗ c5 ⊗ c5) (by decide)
  have e4 := edge h (c3 ⊗ c3) (c2 ⊗ c2 ⊗ c2 ⊗ c2) (c3 ⊗ c11) (c2 ⊗ c17) (by decide)
  have e5 := edge h c17 (c2 ⊗ c2 ⊗ c2 ⊗ c3) (c2 ⊗ c3 ⊗ c3 ⊗ c3) (c5 ⊗ c11) (by decide)
  have e6 := edge h c17 (c2 ⊗ c19) c73 (c2 ⊗ c2 ⊗ c19) (by decide)
  have e7 := edge h (c3 ⊗ c3 ⊗ c3) (c2 ⊗ c2 ⊗ c5 ⊗ c5) (c2 ⊗ c2 ⊗ c2 ⊗ c19) (c3 ⊗ c5 ⊗ c11) (by decide)
  have e8 := edge h (c3 ⊗ c3) (c2 ⊗ c11) (c3 ⊗ c19) (c2 ⊗ c29) (by decide)
  have e9 := edge h (c2 ⊗ c3 ⊗ c5) (c3 ⊗ c17) (c2 ⊗ c29) c67 (by decide)
  have e10 := edge h c5 (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c3) (c3 ⊗ c23) (c2 ⊗ c2 ⊗ c19) (by decide)
  have e11 := edge h c29 (c2 ⊗ c2 ⊗ c3 ⊗ c5) (c2 ⊗ c2 ⊗ c23) (c3 ⊗ c3 ⊗ c11) (by decide)
  have e12 := edge h c23 (c2 ⊗ c2 ⊗ c3 ⊗ c5) (c5 ⊗ c19) (c2 ⊗ c3 ⊗ c17) (by decide)
  have e13 := edge h c23 (c5 ⊗ c19) (c2 ⊗ c2 ⊗ c29) (c2 ⊗ c67) (by decide)
  have e14 := edge h (c2 ⊗ c3 ⊗ c7) (c7 ⊗ c7) (c2 ⊗ c2 ⊗ c2 ⊗ c3 ⊗ c5) (c11 ⊗ c11) (by decide)
  have e15 := edge h (c3 ⊗ c3 ⊗ c5) (c7 ⊗ c19) (c2 ⊗ c3 ⊗ c29) (c2 ⊗ c2 ⊗ c7 ⊗ c7) (by decide)
  have e16 := edge h (c5 ⊗ c7) (c3 ⊗ c3 ⊗ c11) (c2 ⊗ c2 ⊗ c3 ⊗ c23) (c2 ⊗ c2 ⊗ c2 ⊗ c5 ⊗ c7) (by decide)
  have e17 := edge h (c3 ⊗ c7) (c2 ⊗ c7 ⊗ c17) (c5 ⊗ c73) (c2 ⊗ c2 ⊗ c3 ⊗ c3 ⊗ c11) (by decide)
  have e18 := edge h (c2 ⊗ c2 ⊗ c3) c31 (c3 ⊗ c11) (c2 ⊗ c2 ⊗ c2 ⊗ c5) (by decide)
  have e19 := edge h c5 (c2 ⊗ c2 ⊗ c2 ⊗ c31) (c2 ⊗ c2 ⊗ c3 ⊗ c3 ⊗ c7) (c3 ⊗ c3 ⊗ c5 ⊗ c7) (by decide)
  have e20 := edge h (c2 ⊗ c31) (c5 ⊗ c5 ⊗ c5) (c3 ⊗ c5 ⊗ c29) (c2 ⊗ c3 ⊗ c73) (by decide)
  have e21 := edge h (c2 ⊗ c31) (c3 ⊗ c3 ⊗ c3 ⊗ c3 ⊗ c3) (c3 ⊗ c5 ⊗ c19) (c2 ⊗ c167) (by decide)
  have e22 := edge h (c3 ⊗ c5 ⊗ c7) (c2 ⊗ c3 ⊗ c3 ⊗ c3 ⊗ c3) (c2 ⊗ c167) (c7 ⊗ c7 ⊗ c7) (by decide)
  have e23 := edge h c3 (c17 ⊗ c19) (c2 ⊗ c167) (c2 ⊗ c3 ⊗ c3 ⊗ c23) (by decide)
  have e24 := edge h c1 (c2 ⊗ c167) (c2 ⊗ c3 ⊗ c73) (c3 ⊗ c3 ⊗ c5 ⊗ c11) (by decide)
  have e25 := edge h (c3 ⊗ c19) (c5 ⊗ c5 ⊗ c11) (c3 ⊗ c167) (c17 ⊗ c31) (by decide)
  have e26 := edge h c3 (c2 ⊗ c11) c59 (c2 ⊗ c2 ⊗ c3 ⊗ c5) (by decide)
  have e27 := edge h (c5 ⊗ c7) c59 (c2 ⊗ c2 ⊗ c23) (c2 ⊗ c7 ⊗ c7) (by decide)
  have e28 := edge h (c2 ⊗ c5 ⊗ c5) c167 (c3 ⊗ c59) (c2 ⊗ c2 ⊗ c2 ⊗ c3 ⊗ c3 ⊗ c3) (by decide)
  have e29 := edge h (c3 ⊗ c23) (c2 ⊗ c97) (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c3 ⊗ c5) (c5 ⊗ c5 ⊗ c11) (by decide)
  have e30 := edge h
    (c3 ⊗ c3 ⊗ c3) (c2 ⊗ c2 ⊗ c2 ⊗ c19) (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c3 ⊗ c5) (c5 ⊗ c97) (by decide)
  have e31 := edge h (c2 ⊗ c3 ⊗ c7) (c2 ⊗ c2 ⊗ c2 ⊗ c7) c61 (c3 ⊗ c23) (by decide)
  have e32 := edge h (c2 ⊗ c3 ⊗ c3) (c11 ⊗ c11) (c2 ⊗ c61) (c3 ⊗ c3 ⊗ c17) (by decide)
  have e33 := edge h (c2 ⊗ c7) (c2 ⊗ c2 ⊗ c5 ⊗ c7) (c3 ⊗ c61) (c3 ⊗ c3 ⊗ c23) (by decide)
  have e34 := edge h (c2 ⊗ c29) (c3 ⊗ c61) (c2 ⊗ c2 ⊗ c5 ⊗ c11) (c3 ⊗ c5 ⊗ c17) (by decide)
  have e35 := edge h c73 (c3 ⊗ c59) (c2 ⊗ c2 ⊗ c61) (c2 ⊗ c3 ⊗ c3 ⊗ c3 ⊗ c5) (by decide)
  have e36 := edge h (c3 ⊗ c17) (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2) (c3 ⊗ c5 ⊗ c5) (c2 ⊗ c41) (by decide)
  have e37 := edge h (c5 ⊗ c5) (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2) (c2 ⊗ c2 ⊗ c41) c167 (by decide)
  have e38 := edge h (c2 ⊗ c73) (c3 ⊗ c3 ⊗ c23) (c11 ⊗ c19) (c2 ⊗ c3 ⊗ c41) (by decide)
  have e39 := edge h c11 (c2 ⊗ c3 ⊗ c3 ⊗ c5) (c2 ⊗ c2 ⊗ c3 ⊗ c41) (c17 ⊗ c29) (by decide)
  have e40 := edge h c23 (c3 ⊗ c3 ⊗ c7) (c2 ⊗ c2 ⊗ c3 ⊗ c7) (c2 ⊗ c47) (by decide)
  have e41 := edge h c47 (c2 ⊗ c3 ⊗ c11) (c2 ⊗ c3 ⊗ c3 ⊗ c5) c97 (by decide)
  have e42 := edge h (c2 ⊗ c79) (c5 ⊗ c5 ⊗ c11) (c3 ⊗ c5 ⊗ c19) (c2 ⊗ c3 ⊗ c3 ⊗ c19) (by decide)
  have e43 := edge h (c2 ⊗ c17) (c3 ⊗ c79) (c2 ⊗ c2 ⊗ c2 ⊗ c47) (c3 ⊗ c3 ⊗ c3 ⊗ c3 ⊗ c5) (by decide)
  have e44 := edge h c7 (c3 ⊗ c5 ⊗ c17) (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c7) (c2 ⊗ c3 ⊗ c79) (by decide)
  have e45 := edge h c37 (c3 ⊗ c3 ⊗ c3 ⊗ c7) (c2 ⊗ c2 ⊗ c2 ⊗ c5 ⊗ c7) (c2 ⊗ c3 ⊗ c3 ⊗ c17) (by decide)
  have e46 := edge h (c5 ⊗ c37) (c2 ⊗ c3 ⊗ c37) (c3 ⊗ c5 ⊗ c31) (c2 ⊗ c2 ⊗ c2 ⊗ c59) (by decide)
  have e47 := edge h (c2 ⊗ c2 ⊗ c2) c29 (c2 ⊗ c5 ⊗ c5) c53 (by decide)
  have e48 := edge h c41 (c2 ⊗ c2 ⊗ c2 ⊗ c3 ⊗ c3) (c2 ⊗ c3 ⊗ c53) (c11 ⊗ c29) (by decide)
  have e49 := edge h (c3 ⊗ c17) (c5 ⊗ c23) (c2 ⊗ c3 ⊗ c3 ⊗ c3 ⊗ c3) (c2 ⊗ c89) (by decide)
  have e50 := edge h (c2 ⊗ c2) c67 c101 (c2 ⊗ c5 ⊗ c11) (by decide)
  have e51 := edge h (c2 ⊗ c101) (c2 ⊗ c3 ⊗ c3 ⊗ c17) (c5 ⊗ c89) (c3 ⊗ c3 ⊗ c53) (by decide)
  have e52 := edge h
    (c2 ⊗ c2 ⊗ c3 ⊗ c7) (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c11) (c3 ⊗ c3 ⊗ c7 ⊗ c7) (c5 ⊗ c101) (by decide)
  have e53 := edge h (c2 ⊗ c2 ⊗ c3) (c2 ⊗ c19) c43 (c3 ⊗ c17) (by decide)
  have e54 := edge h c2 c41 (c2 ⊗ c43) c89 (by decide)
  have e55 := edge h (c2 ⊗ c3 ⊗ c3) c151 (c2 ⊗ c2 ⊗ c59) (c3 ⊗ c5 ⊗ c17) (by decide)
  have e56 := edge h (c2 ⊗ c2 ⊗ c2 ⊗ c3) c151 (c2 ⊗ c5 ⊗ c29) (c3 ⊗ c101) (by decide)
  have e57 := edge h c1 (c3 ⊗ c3 ⊗ c3 ⊗ c5) (c5 ⊗ c47) (c3 ⊗ c83) (by decide)
  have e58 := edge h (c3 ⊗ c31) c149 (c2 ⊗ c83) (c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c2 ⊗ c3) (by decide)
  have e59 := edge h (c5 ⊗ c29) (c3 ⊗ c101) (c3 ⊗ c149) (c5 ⊗ c97) (by decide)
  clear h hf c1 c2 c3 c5 c73 c67 c11 c17 c19 c29 c23 c7 c31 c167 c59 c97 c61 c41 c47 c79 c37 c53 c89 c163 c101 c43 c151 c83 c149
  generalize odd (f 2) = x2,
    odd (f 3) = x3,
    odd (f 5) = x5,
    odd (f 73) = x73,
    odd (f 67) = x67,
    odd (f 11) = x11,
    odd (f 17) = x17,
    odd (f 19) = x19,
    odd (f 29) = x29,
    odd (f 23) = x23,
    odd (f 7) = x7,
    odd (f 31) = x31,
    odd (f 167) = x167,
    odd (f 59) = x59,
    odd (f 97) = x97,
    odd (f 61) = x61,
    odd (f 41) = x41,
    odd (f 47) = x47,
    odd (f 79) = x79,
    odd (f 37) = x37,
    odd (f 53) = x53,
    odd (f 89) = x89,
    odd (f 163) = x163,
    odd (f 101) = x101,
    odd (f 43) = x43,
    odd (f 151) = x151,
    odd (f 83) = x83,
    odd (f 149) = x149 at *
  revert x149
  revert x83
  revert x151
  revert x43
  revert x101
  revert x163
  revert x89
  revert x53
  revert x37
  revert x79
  revert x47
  revert x41
  revert x61
  revert x97
  revert x59
  revert x167
  revert x31
  revert x7
  revert x23
  revert x29
  revert x19
  revert x17
  revert x11
  revert x67
  revert x73
  revert x5
  revert x3
  revert x2
  decide +kernel

end Erdos1206.Parity
