import Erdos1206.NormLinks
import Erdos1206.Labels

/-!
Count primitive directions at a prescribed value of any slot of the
19/13 conic. The residue is an eigenvalue on the primitive vector.
This works even if neither coordinate is invertible modulo the value.
-/
namespace Erdos1206.NormLinks
namespace Fibre

def Root (D : Int) (n : Nat) (r : Int) :=
  0 ≤ r ∧ r < n ∧ (n : Int) ∣ r^2 - D

def Code (A B C : Int) (n : Nat) (r : Int) (i j : Nat) :=
  (n : Int) ∣ (r+B)*i+C*j ∧ (n : Int) ∣ (r-B)*j-A*i

variable {A B C : Int} {n i j u v : Nat}

/-- A residue for every primitive representation, including at the bad
primes of the form. Here B is half the mixed coefficient. -/
theorem encode (hn : 0 < n) (cop : Nat.gcd i j = 1)
    (val : A*i^2+2*B*i*j+C*j^2 = (n : Int)) :
    ∃ r, Root (B^2-A*C) n r ∧ Code A B C n r i j := by
  obtain ⟨s,t,bez⟩ := Labels.bezout i j
  rw [cop,Int.natCast_one] at bez
  let L := t*(A*i+B*j)-s*(B*i+C*j)
  have h₁ : (L+B)*i+C*j = t*n := by
    have e : (L+B)*i+C*j = t*n+(1-(s*i+t*j))*(B*i+C*j) := by
      unfold L; rw [← val]; grind
    rw [e,bez]; grind
  have h₂ : (L-B)*j-A*i = -s*n := by
    have e : (L-B)*j-A*i = -s*n+((s*i+t*j)-1)*(A*i+B*j) := by
      unfold L; rw [← val]; grind
    rw [e,bez]; grind
  have h₃ : L^2-(B^2-A*C) = n*(A*t^2-2*B*s*t+C*s^2) := by
    have e : L^2-(B^2-A*C)*(s*i+t*j)^2 = n*(A*t^2-2*B*s*t+C*s^2) := by
      unfold L; rw [← val]; grind
    simpa [bez] using e
  have pos : 0 < (n : Int) := by omega
  have e : L % n = L - n*(L/n) := by have := Int.emod_add_mul_ediv L n; omega
  refine ⟨L % n,⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos,?_⟩,?_,?_⟩
  · exact ⟨A*t^2-2*B*s*t+C*s^2-(L/n)*(L+L%n),by rw [e]; grind⟩
  · exact ⟨t-(L/n)*i,by rw [e]; grind⟩
  · exact ⟨-s-(L/n)*j,by rw [e]; grind⟩

theorem det_dvd {r : Int} (ac : ∃ s t : Int, s*A+t*C = 2)
    (h : Code A B C n r i j) (k : Code A B C n r u v) :
    (n : Int) ∣ 2*((i:Int)*v-(u:Int)*j) := by
  obtain ⟨s,t,e⟩ := ac
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := k
  have x : A*((i:Int)*v-(u:Int)*j) = n*(d*j-b*v) := by grind
  have y : C*((i:Int)*v-(u:Int)*j) = n*(c*i-a*u) := by grind
  refine ⟨s*(d*j-b*v)+t*(c*i-a*u),?_⟩
  rw [← e,Int.add_mul,Int.mul_assoc s,Int.mul_assoc t,x,y]; grind

theorem det_zero (hn : 0 < n)
    (small : 5*(i^2+j^2) ≤ n) (small' : 5*(u^2+v^2) ≤ n)
    (dv : (n : Int) ∣ 2*((i:Int)*v-(u:Int)*j)) : i*v = u*j := by
  have cross (a b : Nat) : 2*(a*b) ≤ a^2+b^2 := by
    rcases Nat.le_total a b with h|h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      grind
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      grind
  rw [Int.ofNat_dvd_left] at dv
  have bound : (2*((i:Int)*v-(u:Int)*j)).natAbs < n := by
    have h := cross i v
    have k := cross u j
    rw [← Int.natCast_mul,← Int.natCast_mul]
    omega
  rcases Nat.eq_zero_or_pos (2*((i:Int)*v-(u:Int)*j)).natAbs with z|p
  · rw [← Int.natCast_mul,← Int.natCast_mul] at z; omega
  · exact absurd (Nat.le_of_dvd p dv) (Nat.not_le_of_lt bound)

theorem same (h : Nat.gcd i j = 1) (k : Nat.gcd u v = 1) (eq : i*v = u*j) :
    i = u ∧ j = v := by
  have f : i = u := by
    have a := Nat.gcd_mul_left i u v
    have b := Nat.gcd_mul_left u i j
    rw [k,Nat.mul_one,eq,Nat.mul_comm i u] at a
    rw [h,Nat.mul_one] at b
    omega
  have a := Nat.gcd_mul_left j u v
  have b := Nat.gcd_mul_left v i j
  rw [k,Nat.mul_one,Nat.mul_comm j u,← eq,Nat.mul_comm i v,Nat.mul_comm j v] at a
  rw [h,Nat.mul_one] at b
  omega

def represents (Q : Nat → Nat → Nat) (n : Nat) (w : Nat × Nat) :=
  w.1.gcd w.2 = 1 ∧ Q w.1 w.2 = n

theorem count {Q : Nat → Nat → Nat} {M : Nat}
    (coef : ∀ i j : Nat, A*i^2+2*B*i*j+C*j^2 = (Q i j : Int))
    (wide : ∀ i j, 5*(i^2+j^2) ≤ Q i j)
    (ac : ∃ s t : Int, s*A+t*C = 2)
    (hn : 0 < n) (roots : Count (Root (B^2-A*C) n) M) :
    Count (represents Q n) M := by
  rw [← Nat.mul_one M]
  apply Count.index roots (fun r w => Code A B C n r w.1 w.2)
  · rintro ⟨i,j⟩ ⟨h,g⟩
    exact encode hn h ((coef i j).trans (congrArg (fun x : Nat => (x:Int)) g))
  · intro r _
    apply Count.single
    rintro ⟨i,j⟩ ⟨⟨h,g⟩,p⟩ ⟨u,v⟩ ⟨⟨k,l⟩,q⟩
    have e := det_zero hn (Nat.le_trans (wide i j) (Nat.le_of_eq g))
      (Nat.le_trans (wide u v) (Nat.le_of_eq l)) (det_dvd ac p q)
    exact Prod.ext (same h k e).1 (same h k e).2

/-- Both sides of the collision require only the two indicated square
root counts, without multiplicative constants even at ramified primes. -/
theorem slots {M K : Nat} (hn : 0 < n)
    (r : Count (Root 12217 n) M) (s : Count (Root 109369 n) K) :
    Count (represents a n) M ∧ Count (represents b n) M ∧
    Count (represents c n) K ∧ Count (represents d n) K := by
  refine ⟨count (A := 678) (B := 941) (C := 1288) ?_ ?_ ⟨19,-10,by decide⟩ hn r,
    count (A := 8383) (B := 11292) (C := 15209) ?_ ?_ ⟨19380,-10682,by decide⟩ hn r,
    count (A := 6151) (B := 8448) (C := 11585) ?_ ?_ ⟨11892,-6314,by decide⟩ hn s,
    count (A := 7092) (B := 9431) (C := 12526) ?_ ?_ ⟨3785,-2143,by decide⟩ hn s⟩
  all_goals
    intro i j
    simp only [a,b,c,d,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
      Nat.mul_add,Nat.mul_assoc]
    first | omega | grind

end Fibre
end Erdos1206.NormLinks
