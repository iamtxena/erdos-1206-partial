import Erdos1206.Descent

/-!
Square classes for the positive rational points of y² = X(X+1)(X+16).
All rationals are represented by numerator and denominator. In particular
`Point` does not impose coprimality.
-/
namespace Erdos1206.Descent

def Sq (n : Nat) := ∃ z : Nat, n = z^2

def Point (A B : Nat) := Sq (A*B*(A+B)*(A+16*B))

theorem reduce {m n : Nat} (hm : 0 < m) :
    ∃ g i j, 0 < g ∧ m = g*i ∧ n = g*j ∧ i.Coprime j :=
  let hg := Nat.gcd_pos_of_pos_left n hm
  ⟨_,_,_,hg,(Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm,Nat.coprime_div_gcd_div_gcd hg⟩

/-- A rational square which is an integer has an integer square root. -/
theorem clear_square {m n : Nat} (hm : 0 < m) (h : Sq (m^2*n)) : Sq n := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨g,i,j,hg,hi,hj,co⟩ := reduce (n:=z) hm
  rw [hi,hj,Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc] at hz
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg) hz
  have o := Nat.eq_one_of_dvd_one ((co.pow 2 2).dvd_of_dvd_mul_left
    (by rw [Nat.mul_one,← e]; exact Nat.dvd_mul_right _ _ : i^2 ∣ j^2*1))
  exact ⟨j,by rwa [o,Nat.one_mul] at e⟩

private theorem factor {m n : Nat} (hm : 0 < m) (co : m.Coprime n) (h : Sq (m*n)) :
    Sq m := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨g,i,j,hg,rfl,rfl,c⟩ := reduce (n:=z) hm
  have e : i*n = g*j^2 := Nat.eq_of_mul_eq_mul_left hg (by grind)
  have ig : i ∣ g := (c.pow_right 2).dvd_of_dvd_mul_right
    (by rw [← e]; exact Nat.dvd_mul_right _ _)
  have gn := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_right g i) co
  have gi : g ∣ i := gn.dvd_of_dvd_mul_right (by rw [e]; exact Nat.dvd_mul_right _ _)
  exact ⟨g,by rw [Nat.dvd_antisymm ig gi,Nat.pow_two]⟩

theorem classes {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : Sq (m*n)) :
    ∃ a b, m = Nat.gcd m n * a^2 ∧ n = Nat.gcd m n * b^2 := by
  obtain ⟨g,i,j,hg,rfl,rfl,c⟩ := reduce (n:=n) hm
  have e : Sq (i*j) := clear_square hg (by rwa [show g^2*(i*j) = g*i*(g*j) by grind])
  have ip : 0 < i := Nat.pos_of_mul_pos_left hm
  have jp : 0 < j := Nat.pos_of_mul_pos_left hn
  obtain ⟨a,ha⟩ := factor ip c e
  obtain ⟨b,hb⟩ := factor jp c.symm (by rwa [Nat.mul_comm])
  rw [Nat.gcd_mul_left,show Nat.gcd i j = 1 from c,Nat.mul_one]
  exact ⟨a,b,by rw [ha],by rw [hb]⟩

theorem Point.div {g i j : Nat} (hg : 0 < g) (p : Point (g*i) (g*j)) : Point i j :=
  clear_square (m:=g^2) (Nat.pow_pos hg) (by
    unfold Point at p
    rwa [show (g^2)^2*(i*j*(i+j)*(i+16*j)) =
      g*i*(g*j)*(g*i+g*j)*(g*i+16*(g*j)) by grind])

private theorem gcd_shift {m n : Nat} (co : m.Coprime n) (k : Nat) :
    Nat.gcd m (m+k*n) ∣ k := by
  have f := Nat.gcd_dvd_left m (m+k*n)
  exact (Nat.Coprime.coprime_dvd_left f co).dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_right f).mpr (Nat.gcd_dvd_right _ _))

private theorem num_cases {A B : Nat} (ha : 0 < A) (hb : 0 < B) (co : A.Coprime B)
    (p : Point A B) : Sq A ∨ ∃ a, A = 2*a^2 := by
  have c : A.Coprime (B*(A+B)) := co.mul_right (by
    unfold Nat.Coprime; rw [Nat.add_comm A B,Nat.gcd_add_self_right]; exact co)
  let n := B*(A+B)*(A+16*B)
  have e : Sq (A*n) := by unfold n; rw [← Nat.mul_assoc,← Nat.mul_assoc]; exact p
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hb (by omega)) (by omega)
  obtain ⟨a,_,h,_⟩ := classes ha hn e
  have d : Nat.gcd A n ∣ 16 := by
    refine Nat.dvd_trans (gcd_mul_dvd _ _ _) ?_
    rw [show Nat.gcd A (B*(A+B)) = 1 from c,Nat.one_mul]
    exact gcd_shift co 16
  have opts : ∀ t : Nat, t < 17 → t ∣ 16 → t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 8 ∨ t = 16 := by
    have test : (List.range 17).all (fun t => decide (t ∣ 16 → t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 8 ∨ t = 16)) = true := by decide
    exact fun t ht => of_decide_eq_true (List.all_eq_true.mp test _ (List.mem_range.mpr ht))
  rcases opts _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)) d with e|e|e|e|e <;> rw [e] at h
  · exact .inl ⟨a,by omega⟩
  · exact .inr ⟨a,h⟩
  · exact .inl ⟨2*a,by grind⟩
  · exact .inr ⟨2*a,by grind⟩
  · exact .inl ⟨4*a,by grind⟩

private theorem not_both {a b k : Nat} (co : (k*a^2).Coprime (b^2)) (p : Nat) (hp : 1 < p) :
    ¬ ((p:Int) ∣ (a:Int) ∧ (p:Int) ∣ (b:Int)) := by
  rintro ⟨ha,hb⟩
  have da := Int.natCast_dvd_natCast.mp ha
  have db := Int.natCast_dvd_natCast.mp hb
  rw [Nat.pow_two,Nat.pow_two] at co
  have := Nat.gcd_eq_one_iff.mp co p (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd da _) _)
    (Nat.dvd_mul_right_of_dvd db _)
  omega

theorem coordinates {A B : Nat} (ha : 0 < A) (hb : 0 < B) (co : A.Coprime B)
    (p : Point A B) : ∃ a b, A = a^2 ∧ B = b^2 ∧ Sq ((A+B)*(A+16*B)) := by
  have c : B.Coprime (A*(A+B)*(A+16*B)) := by
    apply Nat.Coprime.mul_right (co.symm.mul_right (by
      unfold Nat.Coprime; rw [Nat.gcd_add_self_right]; exact co.symm))
    exact Nat.Coprime.symm (by unfold Nat.Coprime; rw [Nat.gcd_add_mul_right_left]; exact co)
  obtain ⟨b,hb'⟩ := factor hb c (by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm B A]; exact p)
  rcases num_cases ha hb co p with ⟨a,ha'⟩|⟨a,ha'⟩
  · refine ⟨a,b,ha',hb',clear_square (m:=a*b) ?_ ?_⟩
    · have h : 0 < (a*b)^2 := by rw [Nat.mul_pow,← ha',← hb']; exact Nat.mul_pos ha hb
      exact Nat.pos_of_ne_zero (by intro e; rw [e] at h; contradiction)
    · rw [Nat.mul_pow,← ha',← hb',← Nat.mul_assoc]; exact p
  · have h : Sq (2*(A+B)*(A+16*B)) := by
      apply clear_square (m:=a*b)
      · have : 0 < a*b := Nat.mul_pos (by by_cases ha0 : a = 0 <;> grind)
          (by by_cases hb0 : b = 0 <;> grind)
        exact this
      · rw [show (a*b)^2*(2*(A+B)*(A+16*B)) = A*B*(A+B)*(A+16*B) by grind]
        exact p
    obtain ⟨y,hy⟩ := h
    rw [ha',hb'] at co hy
    exfalso
    apply double_class a b y (not_both co 5 (by decide))
    have := congrArg (fun z : Nat => (z:Int)) hy.symm
    push_cast at this
    exact this

theorem residual {a b : Nat} (ha : 0 < a^2) (co : (a^2).Coprime (b^2))
    (p : Sq ((a^2+b^2)*(a^2+16*b^2))) :
    ∃ c d k : Nat, (k = 1 ∨ k = 5) ∧ k*c^2 = a^2+b^2 ∧ k*d^2 = a^2+16*b^2 := by
  obtain ⟨c,d,hc,hd⟩ := classes (by omega) (by omega) p
  let k := Nat.gcd (a^2+b^2) (a^2+16*b^2)
  have e : k ∣ 15 := by
    have cp : (a^2+b^2).Coprime (b^2) := by
      unfold Nat.Coprime; rw [Nat.gcd_add_self_left]; exact co
    unfold k
    rw [show a^2+16*b^2 = a^2+b^2+15*b^2 by omega]
    exact gcd_shift cp 15
  have bad : ¬ 3 ∣ k := by
    intro h
    have d3 := Nat.dvd_trans h (Nat.gcd_dvd_left _ _)
    have h3 := three_free a b (not_both (k:=1) (by rwa [Nat.one_mul]) 3 (by decide))
    apply h3
    have := Int.natCast_dvd_natCast.mpr d3
    push_cast at this
    exact this
  refine ⟨c,d,k,?_,hc.symm,hd.symm⟩
  have hk : k ≤ 15 := Nat.le_of_dvd (by decide) e
  have chk : (List.range 16).all (fun u =>
    decide (u ∣ 15 → ¬ 3 ∣ u → u = 1 ∨ u = 5)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp chk k (List.mem_range.mpr (by omega))) e bad

end Erdos1206.Descent
