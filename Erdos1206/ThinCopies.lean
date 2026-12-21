import Erdos1206.RowExcess
import Erdos1206.Density
import Erdos1206.Dilation
import Erdos1206.MinimalCover

/-!
For fixed h, take scales t with h*t ≤ N < (h+1)*t. The copies
t*[1,h] in this window are mutually disjoint. We construct linearly
many in which *every* collision touching the copy twice lies entirely
inside it. The external input is a power saving for the number of
primitive rows with prescribed ratios (see R71 (266) and R95 §1).
-/
namespace Erdos1206.ThinCopies
open Density Collisions RowExcess
noncomputable section

/-- A power saving at exponent 3/4 suffices. -/
def Sparse (B : Nat → Prop) :=
  ∃ K : Nat, ∀ U : Nat, 0 < U →
    Count (fun d => B d ∧ U^4 ≤ d ∧ d < (2*U)^4) (K*U^3)

private theorem floor_bound {H : Nat} (N : Nat) (l : List Nat) (lo : ∀ d ∈ l, H ≤ d) :
    H * weight N l ≤ l.length * N := by
  induction l with
  | nil => simp [weight]
  | cons d l ih =>
    have w := Nat.le_trans (Nat.mul_le_mul_right (N/d) (lo d (.head _))) (Nat.mul_div_le N d)
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul] at *
    have := ih (fun z hz => lo z (.tail _ hz))
    omega

theorem budget {B : Nat → Prop} (sp : Sparse B) (pos : ∀ d, B d → 0 < d) :
    ∃ C, Budget B C := by
  obtain ⟨K,count⟩ := sp
  refine ⟨2*K,fun N _ => ?_⟩
  suffices ∀ j U : Nat, 0 < U → N < 2^j*U → ∃ l,
      (∀ d, B d → U^4 ≤ d → d ≤ N → d ∈ l) ∧ U * weight N l ≤ 2*K*N by
    obtain ⟨l,c,w⟩ := this N 1 (by decide) (by rw [Nat.mul_one]; exact Nat.lt_two_pow_self)
    exact ⟨l,fun d b => c d b (by rw [Nat.one_pow]; have := pos d b; omega),by simpa using w⟩
  intro j
  induction j with
  | zero =>
    intro U u n
    rw [Nat.pow_zero,Nat.one_mul] at n
    have := Nat.pow_le_pow_right u (show 1 ≤ 4 by decide)
    rw [Nat.pow_one] at this
    exact ⟨[],fun d _ h l => by omega,by simp [weight]⟩
  | succ j ih =>
    intro U u n
    rw [Nat.pow_succ,Nat.mul_assoc] at n
    obtain ⟨l,c,w⟩ := ih (2*U) (by omega) n
    obtain ⟨s,len,cover⟩ := count U u
    let r := s.filter (fun d => decide (U^4 ≤ d))
    have low := floor_bound (H := U^4) N r (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have len' : r.length ≤ K*U^3 := Nat.le_trans (List.length_filter_le _ _) len
    have bound : U * weight N r ≤ K*N := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 3) u)
      rw [← Nat.mul_assoc,← Nat.pow_succ]
      rw [Nat.mul_left_comm,← Nat.mul_assoc K]
      exact Nat.le_trans low (Nat.mul_le_mul_right N len')
    refine ⟨r++l,?_,?_⟩
    · intro d b h m
      apply List.mem_append.mpr
      by_cases a : (2*U)^4 ≤ d
      · exact Or.inr (c d b a m)
      exact Or.inl (List.mem_filter.mpr ⟨cover d ⟨b,h,by omega⟩,decide_eq_true h⟩)
    · rw [show weight N (r++l) = weight N r + weight N l by simp [weight],Nat.mul_add]
      rw [Nat.mul_assoc, Nat.mul_assoc 2 K N] at w
      rw [Nat.mul_assoc 2 K N]
      omega

private theorem period (T : Nat) : ∃ D, 0 < D ∧ ∀ d, 0 < d → d ≤ T → d ∣ D := by
  induction T with
  | zero => exact ⟨1,by decide,by omega⟩
  | succ T ih =>
    obtain ⟨D,p,h⟩ := ih
    refine ⟨D*(T+1),Nat.mul_pos p (Nat.succ_pos _),fun d a b => ?_⟩
    by_cases e : d = T+1
    · rw [e]; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (h d a (by omega)) (Nat.dvd_mul_right _ _)

/-- A positive fraction of any sufficiently long interval in [1,N]
avoids every modulus. We first translate a free prefix by a period
of the small moduli, then discard large-modulus hits. -/
theorem interval {B : Nat → Prop} {C : Nat} (cost : Budget B C)
    (lo : ∀ d, B d → 1 < d) (R : Nat) (r : 0 < R) :
    ∃ k M : Nat, 0 < k ∧ ∀ N a b : Nat, M ≤ N → b ≤ N → N ≤ R*(b-a) →
      ∃ L : List Nat, L.Nodup ∧ N ≤ k*L.length ∧ ∀ t ∈ L, a < t ∧ t ≤ b ∧ Free B t := by
  classical
  have one : Free B 1 := fun d h m => Nat.not_lt_of_ge (Nat.le_of_dvd Nat.zero_lt_one m) (lo d h)
  obtain ⟨k,p,h⟩ := free_dense cost Nat.zero_lt_one one (fun d hd => by have := lo d hd; omega)
  simp only [Nat.one_mul] at h
  obtain ⟨T,small⟩ := tail cost (4*(R*k))
  obtain ⟨D,pd,per⟩ := period T
  refine ⟨4*(R*k),2*(R*D),Nat.mul_pos (by decide) (Nat.mul_pos r p),?_⟩
  intro N a b n m w
  have pn : 0 < N := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.mul_pos r pd)) n
  have ab : a < b := by
    by_cases b' : b ≤ a
    · rw [Nat.sub_eq_zero_of_le b', Nat.mul_zero] at w; omega
    omega
  let c := D*(a/D+1)
  have ac : a < c := Nat.lt_mul_div_succ a pd
  have ca : c ≤ a+D := by unfold c; rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le a D) _
  have gap : N ≤ 2*(R*(b-c)) := by
    have l := Nat.mul_le_mul_left R (show b-a ≤ b-c+D by omega)
    rw [Nat.mul_add] at l
    omega
  let A := (points (Free B) (b-c)).map (c+·)
  have ad : A.Nodup := by
    unfold A
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (Nat.add_left_cancel eq)) (nodup _ _)
  have good (t) (ht : t ∈ A) : a < t ∧ t ≤ b ∧ ∀ d, B d → d ≤ T → ¬ d ∣ t := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨u1,u2,free⟩ := mem.mp hu
    refine ⟨by omega,by omega,fun d bd dt => ?_⟩
    have dc : d ∣ c := Nat.dvd_trans (per d (by have := lo d bd; omega) dt) (Nat.dvd_mul_right _ _)
    exact fun hd => free d bd ((Nat.dvd_add_iff_right dc).mpr hd)
  obtain ⟨l,hl,hw⟩ := small N pn
  let L := A.filter fun t => decide (Free B t)
  have sub : A ⊆ L ++ multiples N l := by
    intro t ht
    apply List.mem_append.mpr
    by_cases f : Free B t
    · exact Or.inl (List.mem_filter.mpr ⟨ht,decide_eq_true f⟩)
    obtain ⟨d,hb⟩ := Classical.not_forall.mp f
    obtain ⟨bd,dd⟩ := Classical.not_imp.mp hb
    have div := Classical.byContradiction dd
    obtain ⟨at',tb,v⟩ := good t ht
    have dn := Nat.le_trans (Nat.le_of_dvd (by omega : 0 < t) div) (Nat.le_trans tb m)
    have dt : T < d := Nat.lt_of_not_ge fun u => v d bd u div
    exact Or.inr (mem_multiples (by omega) (by omega) (hl d bd dt dn) div)
  refine ⟨L,ad.filter _,?_,?_⟩
  · have size := ad.length_le_of_subset sub
    rw [List.length_append,multiples_length] at size
    have low : b-c ≤ k*A.length := by simpa [A] using h (b-c)
    have ub := Nat.mul_le_mul_left (R*k) size
    rw [Nat.mul_add] at ub
    have lb := Nat.mul_le_mul_left R low
    rw [← Nat.mul_assoc] at lb
    rw [Nat.mul_assoc] at hw ⊢
    omega
  · intro t ht
    obtain ⟨u,v⟩ := List.mem_filter.mp ht
    exact ⟨(good t u).1,(good t u).2.1,of_decide_eq_true v⟩

/-- Primitive rows using a ratio of two distinct bases in [1,h]. -/
def ratio (h : Nat) (q : Quad) :=
  ∃ x ∈ support q, ∃ y ∈ support q, x ≠ y ∧
    ∃ a b, 0 < a ∧ a ≤ h ∧ 0 < b ∧ b ≤ h ∧ x*b = y*a

/-- Only required arithmetic estimate. R71 (266) gives this for
each fixed h by summing over the finitely many ratios and heights. -/
def RatioCount (h : Nat) :=
  ∃ K : Nat, ∀ U : Nat, 0 < U →
    Count (fun q => Good ((h+1)*(2*U)^4) q ∧ Rotation.gcd q = 1 ∧ ratio h q) (K*U^3)

def Bad (h d : Nat) :=
  1 < d ∧ ∃ q, Good q.b q ∧ Rotation.gcd q = 1 ∧ q.b < (h+1)*d ∧
    ∃ x ∈ support q, ∃ y ∈ support q, x ≠ y ∧ d ∣ x ∧ d ∣ y

theorem bad_gt {h d : Nat} (b : Bad h d) : 1 < d := b.1

theorem sparse {h : Nat} (s : RatioCount h) : Sparse (Bad h) := by
  obtain ⟨K,count⟩ := s
  refine ⟨K*(4*h),fun U hu => ?_⟩
  rw [Nat.mul_right_comm K]
  refine (count U hu).index (fun q d => ∃ x ∈ support q, ∃ a, 0 < a ∧ a ≤ h ∧ x = d*a) ?_ ?_
  · rintro d ⟨⟨p,q,g,pr,lt,x,hx,y,hy,ne,dx,dy⟩,_,u⟩
    have size (z) (m : z ∈ support q) (v : d ∣ z) : ∃ a, 0 < a ∧ a ≤ h ∧ z = d*a := by
      obtain ⟨a,rfl⟩ := v
      have t : 0 < d*a ∧ d*a ≤ q.b := by
        simp [support] at m
        unfold Good at g
        omega
      rw [Nat.mul_comm] at lt
      have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt t.2 lt)
      exact ⟨a,Nat.pos_of_mul_pos_left t.1,by omega,rfl⟩
    obtain ⟨a,pa,ha,ex⟩ := size x hx dx
    obtain ⟨b,pb,hb,ey⟩ := size y hy dy
    have top := Nat.le_trans (Nat.le_of_lt lt) (Nat.mul_le_mul_left (h+1) (Nat.le_of_lt u))
    obtain ⟨u,v,w,l,_,e⟩ := g
    refine ⟨q,⟨⟨u,v,w,l,top,e⟩,pr,x,hx,y,hy,ne,a,b,pa,ha,pb,hb,?_⟩,x,hx,a,pa,ha,ex⟩
    rw [ex,ey,Nat.mul_right_comm]
  · intro q _
    have c : Count (fun x => x ∈ support q) 4 := ⟨support q,Nat.le_refl _,fun _ m => m⟩
    refine c.index (fun x d => ∃ a, 0 < a ∧ a ≤ h ∧ x = d*a) (fun d t => t.2) ?_
    intro x _
    refine ⟨(List.range' 1 h).map (fun a => x/a),by simp,?_⟩
    rintro d ⟨_,a,p,u,e⟩
    exact List.mem_map.mpr ⟨a,List.mem_range'_1.mpr ⟨p,by omega⟩,by rw [e,Nat.mul_div_cancel _ p]⟩

private theorem cancel {t g : Nat} (p : 0 < t) (x : Nat) :
    t ∣ g*x ↔ t / Nat.gcd t g ∣ x := by
  have pos := Nat.gcd_pos_of_pos_left g p
  have a := Nat.mul_div_cancel' (Nat.gcd_dvd_left t g)
  have b := Nat.mul_div_cancel' (Nat.gcd_dvd_right t g)
  constructor
  · intro k
    apply (Nat.coprime_div_gcd_div_gcd pos).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left pos
    rw [← Nat.mul_assoc,a,b]
    exact k
  · intro k
    have h := Nat.mul_dvd_mul (Nat.dvd_refl (Nat.gcd t g)) k
    rw [a] at h
    exact Nat.dvd_trans h (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.dvd_refl _))

/-- Dividing a collision by its content g reduces t to d = t/gcd(t,g).
If any entry is not a multiple of t, the new denominator exceeds one. -/
theorem closed {h N t : Nat} (ht : N < (h+1)*t) (f : Free (Bad h) t)
    {q : Quad} (g : Good N q) {x y : Nat} (hx : x ∈ support q) (hy : y ∈ support q)
    (n : x ≠ y) (a : t ∣ x) (b : t ∣ y) : ∀ z ∈ support q, t ∣ z := by
  intro z hz
  apply Classical.byContradiction
  intro no
  have pt := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)
  let m := Rotation.gcd q
  have pm : 0 < m := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ g.1)
  let r := Dilation.divide m q
  have eq : Narrow.dil m r = q := Dilation.restore rfl
  have e : support q = (support r).map (m*·) := by
    exact (congrArg support eq.symm)
  have gr := (Dilation.dilate_iff pm N r).mp (by rw [eq]; exact ⟨g,rfl⟩)
  obtain ⟨⟨i,j,k,o,vb,sum⟩,pr⟩ := gr
  let d := t / Nat.gcd t m
  have shift : Nat.gcd t m*d = t := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have bound : r.b < (h+1)*d := by
    have left := (Nat.le_div_iff_mul_le pm).mp vb
    have le := Nat.le_of_dvd pm (Nat.gcd_dvd_right t m)
    apply Nat.lt_of_mul_lt_mul_left (a := Nat.gcd t m)
    rw [Nat.mul_left_comm,shift,Nat.mul_comm _ r.b]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left _ le) left) ht
  rw [e] at hx hy hz
  obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
  obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hy
  obtain ⟨Z,_,rfl⟩ := List.mem_map.mp hz
  have d1 : d ≠ 1 := fun e => no ((cancel pt Z).mpr (show d ∣ Z by rw [e]; exact Nat.one_dvd _))
  have dp : 0 < d := Nat.pos_of_mul_pos_left (shift.symm ▸ pt : 0 < Nat.gcd t m*d)
  exact f d ⟨by omega,r,⟨i,j,k,o,Nat.le_refl _,sum⟩,pr,bound,X,hX,Y,hY,
    fun eq => n (congrArg (m*·) eq),(cancel pt X).mp a,(cancel pt Y).mp b⟩
    ⟨Nat.gcd t m,by rw [Nat.mul_comm,shift]⟩

def Window (h N t : Nat) := t*h ≤ N ∧ N < (h+1)*t

theorem window_for {h : Nat} {B : Nat → Prop} (p : 0 < h) (s : Sparse B)
    (gt : ∀ d, B d → 1 < d) :
    ∃ k M : Nat, 0 < k ∧ ∀ N, M ≤ N →
      ∃ L : List Nat, L.Nodup ∧ N ≤ k*L.length ∧ ∀ t ∈ L, Window h N t ∧ Free B t := by
  obtain ⟨C,c⟩ := budget s (fun d b => Nat.lt_trans Nat.zero_lt_one (gt d b))
  let R := h*(h+1)
  have pr : 0 < R := Nat.mul_pos p (Nat.succ_pos _)
  obtain ⟨k,M,u,w⟩ := interval c gt (2*R) (by omega)
  refine ⟨k,M+2*R,u,?_⟩
  intro N n
  let a := N/(h+1)
  let b := N/h
  have low : N ≤ 2*R*(b-a) := by
    have l := Nat.mul_le_mul_right h (Nat.mul_div_le N (h+1))
    have v := Nat.mul_le_mul_left (h+1) (Nat.le_of_lt (Nat.lt_mul_div_succ N p))
    have la : R*a ≤ h*N := by unfold R a; rw [Nat.mul_assoc,Nat.mul_comm h, Nat.mul_comm h N]; exact l
    have vb : (h+1)*N ≤ R*(b+1) := by unfold R b; rw [Nat.mul_comm h,Nat.mul_assoc]; exact v
    rw [Nat.succ_mul] at vb
    rw [Nat.mul_succ] at vb
    rw [Nat.mul_assoc,Nat.mul_sub]
    omega
  obtain ⟨L,nd,sz,f⟩ := w N a b (by omega) (Nat.div_le_self _ _) low
  refine ⟨L,nd,sz,fun t m => ?_⟩
  have ⟨at',tb,v⟩ := f t m
  exact ⟨⟨(Nat.le_div_iff_mul_le p).mp tb,by rw [Nat.mul_comm]; exact
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos h)).mp at'⟩,v⟩

theorem window {h : Nat} (p : 0 < h) (s : Sparse (Bad h)) :
    ∃ k M : Nat, 0 < k ∧ ∀ N, M ≤ N →
      ∃ L : List Nat, L.Nodup ∧ N ≤ k*L.length ∧ ∀ t ∈ L, Window h N t ∧ Free (Bad h) t :=
  window_for p s (fun _ b => bad_gt b)

private theorem separate {h N t u x y : Nat} (a : Window h N t) (b : Window h N u)
    (p : 0 < x) (l : x < y) (q : y ≤ h) : t*x < u*y := by
  have r : 0 < u := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) b.2)
  have left := Nat.mul_le_mul_right x a.1
  have mid := Nat.mul_lt_mul_of_pos_right b.2 p
  have xy : (h+1)*x ≤ h*y := by
    have z := Nat.mul_le_mul_left h l
    rw [Nat.succ_mul]
    rw [Nat.mul_succ] at z
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := h)
  calc
    h*(t*x) = t*h*x := by ac_rfl
    _ ≤ N*x := left
    _ < (h+1)*u*x := mid
    _ = u*((h+1)*x) := by ac_rfl
    _ ≤ u*(h*y) := Nat.mul_le_mul_left _ xy
    _ = h*(u*y) := by ac_rfl

theorem disjoint {h N t u x y : Nat} (a : Window h N t) (b : Window h N u)
    (ne : t ≠ u) (p : 0 < x) (q : x ≤ h) (r : 0 < y) (s : y ≤ h) : t*x ≠ u*y := by
  rcases Nat.lt_trichotomy x y with l|e|l
  · exact Nat.ne_of_lt (separate a b p l s)
  · subst y; exact fun eq => ne (Nat.eq_of_mul_eq_mul_right p eq)
  · exact Nat.ne_of_gt (separate b a r l q)

/-- Descend a collision entirely on the multiples of t. -/
theorem descend {h N t : Nat} (w : Window h N t) {q : Quad} (g : Good N q)
    (m : ∀ z ∈ support q, t ∣ z) :
    ∃ r, Good h r ∧ support q = (support r).map (t*·) := by
  obtain ⟨a,ha⟩ := m q.a (by simp [support])
  obtain ⟨b,hb⟩ := m q.b (by simp [support])
  obtain ⟨c,hc⟩ := m q.c (by simp [support])
  obtain ⟨d,hd⟩ := m q.d (by simp [support])
  have ht := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) w.2)
  simp only [Good, ha,hb,hc,hd,Nat.mul_pow,← Nat.mul_add] at g
  obtain ⟨u,v,x,y,z,e⟩ := g
  have bh : b ≤ h := by
    have a := w.2
    rw [Nat.mul_comm] at a
    have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt z a)
    omega
  exact ⟨⟨a,b,c,d⟩,⟨Nat.pos_of_mul_pos_left u,Nat.lt_of_mul_lt_mul_left v,
    Nat.le_of_mul_le_mul_left x ht,Nat.lt_of_mul_lt_mul_left y,bh,
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos ht) e⟩,by simp [support,ha,hb,hc,hd]⟩

def seed (t : Nat) : Quad := ⟨t,12*t,9*t,10*t⟩

private theorem twelve {q : Quad} (g : Good 12 q) : q = seed 1 := by
  let R := List.range' 1 12
  let pairs := R.flatMap (fun x => (R.filter (fun y => x ≤ y)).map (fun y => (x,y)))
  have check : ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 < b.1 →
      a.1^3+a.2^3 = b.1^3+b.2^3 → a.1 = 1 ∧ a.2 = 12 ∧ b.1 = 9 ∧ b.2 = 10 := by
    decide +kernel
  obtain ⟨a,b,c,d⟩ := q
  simp only [Good] at g
  have inR (x) (u : 0 < x) (v : x ≤ 12) : x ∈ R := List.mem_range'_1.mpr ⟨u,by omega⟩
  have ab : (a,b) ∈ pairs := List.mem_flatMap.mpr ⟨a,inR _ (by omega) (by omega),
    List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨inR _ (by omega) (by omega),decide_eq_true (by omega)⟩,rfl⟩⟩
  have cd : (c,d) ∈ pairs := List.mem_flatMap.mpr ⟨c,inR _ (by omega) (by omega),
    List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨inR _ (by omega) (by omega),decide_eq_true (by omega)⟩,rfl⟩⟩
  have := check _ ab _ cd g.2.1 g.2.2.2.2.2
  dsimp only at this
  simp only [seed, Quad.mk.injEq]
  omega

theorem seed_good {N t : Nat} (w : Window 12 N t) : Good N (seed t) := by
  obtain ⟨a,b⟩ := w
  simp only [Good,seed]
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  grind

/-- Thin in the entire prefix, independently of any subsequent sample. -/
theorem seed_thin {N t : Nat} (w : Window 12 N t) (f : Free (Bad 12) t)
    {q : Quad} (g : Good N q) :
    support (seed t) ⊆ support q ∨
      ∀ x ∈ support q, ∀ y ∈ support q, x ∈ support (seed t) → y ∈ support (seed t) → x = y := by
  have eq : support (seed t) = (support (seed 1)).map (t*·) := by simp [support,seed,Nat.mul_comm]
  have div (x) (m : x ∈ support (seed t)) : t ∣ x := by
    rw [eq] at m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact Nat.dvd_mul_right _ _
  by_cases u : support (seed t) ⊆ support q
  · exact Or.inl u
  right
  intro x hx y hy sx sy
  apply Classical.byContradiction
  intro ne
  obtain ⟨r,gr,e⟩ := descend w g (closed w.2 f g hx hy ne (div x sx) (div y sy))
  exact u (by rw [eq,e,twelve gr]; exact List.Subset.refl _)

/-- The positive-density *integral* matching consequence of the
fixed-ratio count. In each row the sharp coefficient 11/3 applies. -/
theorem matching (s : RatioCount 12) :
    ∃ k M : Nat, 0 < k ∧ ∀ N, M ≤ N →
      ∃ L : List Nat, L.Nodup ∧ N ≤ k*L.length ∧
        MinimalCover.Matching (L.map (fun t => support (seed t))) ∧
        ∀ t ∈ L, Good N (seed t) ∧ ∀ q, Good N q →
          support (seed t) ⊆ support q ∨
            ∀ x ∈ support q, ∀ y ∈ support q, x ∈ support (seed t) → y ∈ support (seed t) → x = y := by
  obtain ⟨k,M,p,h⟩ := window (by decide) (sparse s)
  refine ⟨k,M,p,fun N n => ?_⟩
  obtain ⟨L,nd,sz,f⟩ := h N n
  refine ⟨L,nd,sz,?_,fun t m => ⟨seed_good (f t m).1,fun _ g =>
    seed_thin (f t m).1 (f t m).2 g⟩⟩
  have val (t x) (hx : x ∈ support (seed t)) : ∃ i, 0 < i ∧ i ≤ 12 ∧ x = t*i := by
    simp [support,seed] at hx
    rcases hx with e|e|e|e
    · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨12,by omega,by omega,by omega⟩
    · exact ⟨9,by omega,by omega,by omega⟩
    · exact ⟨10,by omega,by omega,by omega⟩
  rw [MinimalCover.Matching,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ nd
  intro t u ht hu ne x hx hy
  obtain ⟨i,a,b,ex⟩ := val t x hx
  obtain ⟨j,c,d,ey⟩ := val u x hy
  exact disjoint (f t ht).1 (f u hu).1 ne a b c d (ex.symm.trans ey)

end
end Erdos1206.ThinCopies
