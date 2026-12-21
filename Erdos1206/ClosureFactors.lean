import Erdos1206.RootSeeds
import Erdos1206.SharedRanges
import Erdos1206.Representative

/-!
A primitive obstruction to closure splits its modulus between the linear
and quadratic factors of a signed sum of cubes. Fixing the quadratic
part, the two small quotients, and a divisor of their sum of cubes
reduces the count to representations by an Eisenstein norm. The linear
part is then forced. In particular a sufficiently rough scale supported
on primes congruent to two modulo three is always sealed.
-/
namespace Erdos1206.PrefixTree
open Sieve Collisions RowExcess ThinCopies
namespace ClosureFactors

variable {w h p : Nat} {x y : Int}

def lin (x y : Int) := (x+y).natAbs
def quad (x y : Int) := (x^2-x*y+y^2).natAbs

theorem factor (x y : Int) : (x^3+y^3).natAbs = lin x y * quad x y := by
  rw [show x^3+y^3 = (x+y)*(x^2-x*y+y^2) by grind,Int.natAbs_mul]
  rfl

private theorem abs_sq (x : Int) : (↑(x.natAbs^2) : Int) = x^2 := by
  rw [Int.natCast_pow,Int.natAbs_pow_two]

private theorem no_common (hp : Prime p) (big : 5 ≤ p) (dl : p ∣ lin x y)
    (dq : p ∣ quad x y) : p ∣ x.natAbs ∧ p ∣ y.natAbs := by
  have a : (p:Int) ∣ x+y := Int.ofNat_dvd_left.mpr dl
  have b : (p:Int) ∣ x^2-x*y+y^2 := Int.ofNat_dvd_left.mpr dq
  have c : (p:Int) ∣ 3*x^2 := by
    rw [show 3*x^2 = (x^2-x*y+y^2)+(x+y)*(2*x-y) by grind]
    exact Int.dvd_add b (Int.dvd_mul_of_dvd_left a)
  rw [Int.ofNat_dvd_left,Int.natAbs_mul,Int.natAbs_pow,Nat.pow_two] at c
  have d := (hp.split c).resolve_left (by
    intro f
    have := Nat.le_of_dvd (by decide : 0 < (3:Int).natAbs) f
    omega)
  have e := (hp.split d).elim id id
  have f := Int.dvd_sub a (Int.ofNat_dvd_left.mpr e)
  rw [show x+y-x = y by omega] at f
  exact ⟨e,Int.ofNat_dvd_left.mp f⟩

private theorem inert_lin (hp : Prime p) (big : 5 ≤ p) (r : p%3 = 2)
    (dq : p ∣ quad x y) : p ∣ lin x y := by
  have a : p ∣ 3*(x-y).natAbs^2+(x+y).natAbs^2 := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_add,Int.natCast_mul,abs_sq,abs_sq]
    rw [show (↑(3:Nat) : Int)*(x-y)^2+(x+y)^2 = 4*(x^2-x*y+y^2) by push_cast; grind]
    exact Int.dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr dq)
  exact (Inert.anisotropic hp big r a).2

/-- The factor d of w on the norm side cannot contain an inert prime.
The residual factors s and t are divisors of the small cube sum m. -/
structure Code (w m : Nat) (x y : Int) where
  c : Nat
  d : Nat
  s : Nat
  t : Nat
  modulus : c*d = w
  linear : lin x y = c^3*s
  quadratic : quad x y = d^3*t
  product : s*t = m
  split : ∀ p, Prime p → p ∣ d → p%3 ≠ 2

theorem encode {m : Nat} (pw : 0 < w) (large : ∀ p, Prime p → p ∣ w → 5 ≤ p)
    (primitive : ∀ p, Prime p → p ∣ w → p ∣ x.natAbs → p ∣ y.natAbs → False)
    (eq : (x^3+y^3).natAbs = w^3*m) : Nonempty (Code w m x y) := by
  rw [factor] at eq
  have cube : w^3 ∣ lin x y * quad x y := ⟨_,eq⟩
  have div : w ∣ lin x y * quad x y := Nat.dvd_trans
    (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) cube
  obtain ⟨c,d,l,q,cd⟩ := Nat.dvd_mul.mp div
  have cw : c ∣ w := ⟨d,cd.symm⟩
  have dw : d ∣ w := ⟨c,by rw [Nat.mul_comm]; exact cd.symm⟩
  have no (p : Nat) (hp : Prime p) (dp : p ∣ w) (a : p ∣ lin x y) (b : p ∣ quad x y) : False :=
    let r := no_common hp (large p hp dp) a b
    primitive p hp dp r.1 r.2
  have cp : c.Coprime (quad x y) := by
    apply Nat.gcd_eq_one_iff.mpr
    intro k kc kq
    have := Nat.pos_of_dvd_of_pos (Nat.dvd_trans kc cw) pw
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,hp,v⟩ := Representative.factor (show 1 < k by omega)
    exact no p hp (Nat.dvd_trans v (Nat.dvd_trans kc cw))
      (Nat.dvd_trans v (Nat.dvd_trans kc l)) (Nat.dvd_trans v kq)
  have dp : d.Coprime (lin x y) := by
    apply Nat.gcd_eq_one_iff.mpr
    intro k kd kl
    have := Nat.pos_of_dvd_of_pos (Nat.dvd_trans kd dw) pw
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,hp,v⟩ := Representative.factor (show 1 < k by omega)
    exact no p hp (Nat.dvd_trans v (Nat.dvd_trans kd dw))
      (Nat.dvd_trans v kl) (Nat.dvd_trans v (Nat.dvd_trans kd q))
  obtain ⟨s,ls⟩ := (cp.pow_left 3).dvd_of_dvd_mul_right
    (Nat.dvd_trans ((Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mpr cw) cube)
  obtain ⟨t,qt⟩ := (dp.pow_left 3).dvd_of_dvd_mul_left
    (Nat.dvd_trans ((Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mpr dw) cube)
  refine ⟨⟨c,d,s,t,cd,ls,qt,?_,?_⟩⟩
  · apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 3) pw)
    rw [← eq,ls,qt,← cd,Nat.mul_pow]
    ac_rfl
  · intro p hp v r
    have a := Nat.dvd_trans v dw
    have b := Nat.dvd_trans v q
    exact no p hp a (inert_lin hp (large p hp a) r b) b

variable {m : Nat}

/-- A fixed norm-side factor and the residual linear divisor, together
with one representation of the norm, recover the original modulus. -/
theorem Code.unique {w' m' : Nat} (a : Code w m x y) (b : Code w' m' x y)
    (pos : 0 < m) (d : a.d = b.d) (s : a.s = b.s) : w = w' := by
  have ps := Nat.pos_of_mul_pos_right (show 0 < a.s*a.t by rwa [a.product])
  have e := a.linear.symm.trans b.linear
  rw [← s] at e
  have ec := Nat.eq_of_mul_eq_mul_right ps e
  have eq := Nat.le_antisymm ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (Nat.le_of_eq ec))
    ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (Nat.le_of_eq ec.symm))
  rw [← a.modulus,← b.modulus,d,eq]

theorem Code.size (a : Code w m x y) (pos : 0 < m)
    (bx : x.natAbs ≤ h*w) (by' : y.natAbs ≤ h*w) :
    a.d^3 ≤ 3*h^2*w^2 ∧ a.c^3 ≤ 2*h*w := by
  have pt := Nat.pos_of_mul_pos_left (show 0 < a.s*a.t by rwa [a.product])
  have ps := Nat.pos_of_mul_pos_right (show 0 < a.s*a.t by rwa [a.product])
  constructor
  · have l := Nat.le_mul_of_pos_right (a.d^3) pt
    rw [← a.quadratic,quad] at l
    have b := Int.natAbs_add_le (x^2-x*y) (y^2)
    have c := Int.natAbs_sub_le (x^2) (x*y)
    rw [Int.natAbs_pow] at b
    rw [Int.natAbs_pow,Int.natAbs_mul] at c
    have := Nat.pow_le_pow_left bx 2
    have := Nat.pow_le_pow_left by' 2
    have := Nat.mul_le_mul bx by'
    rw [← Nat.pow_two] at this
    rw [Nat.mul_pow] at this
    rw [Nat.mul_pow h w] at *
    rw [Nat.mul_assoc]
    omega
  · have l := Nat.le_mul_of_pos_right (a.c^3) ps
    rw [← a.linear,lin] at l
    have := Int.natAbs_add_le x y
    rw [Nat.mul_assoc]
    omega

/-- Lift the split to the actual six possible placements of the two
multiples of w in a primitive cube row. -/
theorem bad_signed (bad : Bad h w) :
    ∃ u v x y : Int, u.natAbs ≤ h ∧ v.natAbs ≤ h ∧ 0 < (u^3+v^3).natAbs ∧
      x.natAbs ≤ (h+1)*w ∧ y.natAbs ≤ (h+1)*w ∧ (∀ p, Prime p → p ∣ w → p ∣ x.natAbs → p ∣ y.natAbs → False) ∧
        x^3+y^3 = (w:Int)^3*(u^3+v^3) := by
  obtain ⟨_,q,g,pr,lt,i,hi,j,hj,ne,di,dj⟩ := bad
  have place : w ∣ q.a ∧ w ∣ q.b ∨ w ∣ q.a ∧ w ∣ q.c ∨ w ∣ q.a ∧ w ∣ q.d ∨
      w ∣ q.b ∧ w ∣ q.c ∨ w ∣ q.b ∧ w ∣ q.d ∨ w ∣ q.c ∧ w ∣ q.d := by
    simp [support] at hi hj
    grind
  have prim (p : Nat) (hp : Prime p) (dv : ∀ z ∈ support q, p ∣ z) : False := by
    have d : p ∣ Rotation.gcd q := by
      simp only [Rotation.gcd,Nat.dvd_gcd_iff]
      exact ⟨⟨dv _ (by simp [support]),dv _ (by simp [support])⟩,
        dv _ (by simp [support]),dv _ (by simp [support])⟩
    rw [pr] at d
    exact Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one d) hp.1
  have use {a b x y : Int} (da : w ∣ a.natAbs) (db : w ∣ b.natAbs)
      (perm : support q ⊆ [a.natAbs,b.natAbs,x.natAbs,y.natAbs])
      (ba : a.natAbs ≤ q.b) (bb : b.natAbs ≤ q.b) (bx : x.natAbs ≤ q.b)
      (by' : y.natAbs ≤ q.b) (nz : x+y ≠ 0) (e : x^3+y^3 = a^3+b^3) :
      ∃ u v : Int, u.natAbs ≤ h ∧ v.natAbs ≤ h ∧ 0 < (u^3+v^3).natAbs ∧
        x.natAbs ≤ (h+1)*w ∧ y.natAbs ≤ (h+1)*w ∧ (∀ p, Prime p → p ∣ w → p ∣ x.natAbs → p ∣ y.natAbs → False) ∧
        x^3+y^3 = (w:Int)^3*(u^3+v^3) := by
    have pr' : ∀ p, Prime p → p ∣ w → p ∣ x.natAbs → p ∣ y.natAbs → False := by
      intro p hp dw dx dy
      apply prim p hp
      intro z hz
      have := perm hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with rfl|rfl|rfl|rfl
      · exact Nat.dvd_trans dw da
      · exact Nat.dvd_trans dw db
      · exact dx
      · exact dy
    obtain ⟨u,rfl⟩ := Int.ofNat_dvd_left.mpr da
    obtain ⟨v,rfl⟩ := Int.ofNat_dvd_left.mpr db
    have eq : (x^3+y^3).natAbs = w^3*(u^3+v^3).natAbs := by
      rw [e,show ((w:Int)*u)^3+((w:Int)*v)^3 = (w:Int)^3*(u^3+v^3) by grind,
        Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    have pm : 0 < (u^3+v^3).natAbs := by
      apply Nat.pos_of_mul_pos_left (a := w^3)
      rw [← eq,show x^3+y^3 = (x+y)*Eisenstein.norm (x,y) by simp only [Eisenstein.norm]; grind,
        Int.natAbs_mul]
      exact Nat.mul_pos (Int.natAbs_pos.mpr nz) (Int.natAbs_pos.mpr
        (Int.ne_of_gt (SharedRanges.norm_pos (by omega))))
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm] at ba bb
    have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt ba lt)
    have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bb lt)
    exact ⟨u,v,by omega,by omega,pm,by omega,by omega,pr',by rw [e]; grind⟩
  obtain ⟨a,b,c,d,_,eq⟩ := g
  have e := congrArg (fun x : Nat => (x:Int)) eq
  push_cast at e
  have lift {x y : Int} (v : ∃ u v : Int, u.natAbs ≤ h ∧ v.natAbs ≤ h ∧
      0 < (u^3+v^3).natAbs ∧ x.natAbs ≤ (h+1)*w ∧ y.natAbs ≤ (h+1)*w ∧
      (∀ p, Prime p → p ∣ w → p ∣ x.natAbs → p ∣ y.natAbs → False) ∧
        x^3+y^3 = (w:Int)^3*(u^3+v^3)) :
      ∃ u v x y : Int, u.natAbs ≤ h ∧ v.natAbs ≤ h ∧ 0 < (u^3+v^3).natAbs ∧
        x.natAbs ≤ (h+1)*w ∧ y.natAbs ≤ (h+1)*w ∧ (∀ p, Prime p → p ∣ w → p ∣ x.natAbs → p ∣ y.natAbs → False) ∧
        x^3+y^3 = (w:Int)^3*(u^3+v^3) := by
    obtain ⟨u,v,m⟩ := v
    exact ⟨u,v,x,y,m⟩
  rcases place with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · apply lift (use (x := q.c) (y := q.d) (a := q.a) (b := q.b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals (try simp [support,l,r]) <;> first | omega | grind
  · apply lift (use (x := q.d) (y := -(q.b:Int)) (a := q.a) (b := -(q.c:Int)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals (try simp [support,l,r]) <;> first | omega | grind
  · apply lift (use (x := q.c) (y := -(q.b:Int)) (a := q.a) (b := -(q.d:Int)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals (try simp [support,l,r]) <;> first | omega | grind
  · apply lift (use (x := q.d) (y := -(q.a:Int)) (a := q.b) (b := -(q.c:Int)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals (try simp [support,l,r]) <;> first | omega | grind
  · apply lift (use (x := q.c) (y := -(q.a:Int)) (a := q.b) (b := -(q.d:Int)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals (try simp [support,l,r]) <;> first | omega | grind
  · apply lift (use (x := q.a) (y := q.b) (a := q.c) (b := q.d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals (try simp [support,l,r]) <;> first | omega | grind

theorem bad_code (bad : Bad h w) (large : ∀ p, Prime p → p ∣ w → 5 ≤ p) :
    ∃ u v x y : Int, u.natAbs ≤ h ∧ v.natAbs ≤ h ∧ 0 < (u^3+v^3).natAbs ∧
      x.natAbs ≤ (h+1)*w ∧ y.natAbs ≤ (h+1)*w ∧ Nonempty (Code w (u^3+v^3).natAbs x y) := by
  obtain ⟨u,v,x,y,hu,hv,pm,bx,by',pr,eq⟩ := bad_signed bad
  refine ⟨u,v,x,y,hu,hv,pm,bx,by',encode (Nat.lt_trans Nat.zero_lt_one bad.1) large pr ?_⟩
  rw [eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]

theorem rough_bound (a : Code w m x y) (pw : 0 < w) (pm : 0 < m)
    (bx : x.natAbs ≤ h*w) (by' : y.natAbs ≤ h*w)
    (big : 3*h^2 < w) {K : Nat} (rough : ∀ p, Prime p → p ∣ w → K < p) :
    K*a.d < w := by
  have b := (a.size pm bx by').1
  have pos := Nat.pos_of_mul_pos_right (show 0 < a.c*a.d by rwa [a.modulus])
  have ne : a.c ≠ 1 := by
    intro e
    rw [show a.d = w by simpa [e] using a.modulus,Nat.pow_succ w 2,Nat.mul_comm] at b
    exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right b (Nat.pow_pos pw)) big
  obtain ⟨p,hp,v⟩ := Representative.factor (show 1 < a.c by omega)
  have := Nat.lt_of_lt_of_le (rough p hp (Nat.dvd_trans v ⟨a.d,a.modulus.symm⟩))
    (Nat.le_of_dvd pos v)
  have pd := Nat.pos_of_mul_pos_left (show 0 < a.c*a.d by rwa [a.modulus])
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right this pd) a.modulus

theorem inert_free {t : Nat} (all : ∀ p, Prime p → p ∣ t →
    5 ≤ p ∧ p%3 = 2 ∧ 2*(h+1) < p^2) : Density.Free (Bad h) t := by
  intro w bad wt
  have pw := bad.1
  have large := fun p hp dw => all p hp (Nat.dvd_trans (show p ∣ w from dw) wt)
  obtain ⟨u,v,x,y,_,_,pm,bx,by',⟨a⟩⟩ := bad_code bad (fun p hp dw => (large p hp dw).1)
  have pd := Nat.pos_of_mul_pos_left (show 0 < a.c*a.d by rw [a.modulus]; omega)
  have one : a.d = 1 := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,hp,v⟩ := Representative.factor (show 1 < a.d by omega)
    exact a.split p hp v (large p hp (Nat.dvd_trans v ⟨a.c,by rw [Nat.mul_comm,a.modulus]⟩)).2.1
  obtain ⟨p,hp,pw'⟩ := Representative.factor pw
  have low := Nat.lt_of_lt_of_le (large p hp pw').2.2
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0 < w) pw') 2)
  have b := (a.size pm bx by').2
  rw [show a.c = w by simpa [one] using a.modulus,Nat.pow_succ w 2] at b
  exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right b (by omega)) low

theorem inert_sealed {N t : Nat} (pt : 0 < t)
    (all : ∀ p, Prime p → p ∣ t → 5 ≤ p ∧ p%3 = 2 ∧ 2*(N/t+1) < p^2) :
    Sealed N t := by
  intro q g x hx y hy n dx dy
  exact ThinCopies.closed (h := N/t) (by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ N pt)
    (inert_free all) g hx hy n dx dy

end ClosureFactors
end Erdos1206.PrefixTree
