import Erdos1206.ProgressionRays

/-!
Average over all steps by charging the extra bins of the conic spacing
bound to ordered factorizations of integers ≤ 5W. Here W bounds the
difference of the outer two bases divided by the step. The argument
keeps the common factor between the conic coefficients.
-/

namespace Erdos1206

/-- Count a family of covers with varying capacity. The cover at j fits
in R blocks of b elements, all indexed by allowed pairs (j,r). -/
theorem Count.blocks {α β : Type} {P : α → Prop} {Q : β × Nat → Prop} {a b : Nat}
    (h : Count Q a) (hb : 0 < b) (F : β → α → Prop)
    (hi : ∀ x, P x → ∃ j, F j x)
    (hf : ∀ j, ∃ R, Count (F j) (b*R) ∧ ∀ r, r < R → Q (j,r)) :
    Count P (a*b) := by
  have aux (j : β) : ∃ l : List α, (∀ x, F j x → x ∈ l) ∧
      ∀ i, i < l.length → Q (j,i/b) := by
    obtain ⟨R,⟨l,hl,hm⟩,hr⟩ := hf j
    refine ⟨l,hm,fun i h => hr _ ((Nat.div_lt_iff_lt_mul hb).mpr ?_)⟩
    rw [Nat.mul_comm]
    exact Nat.lt_of_lt_of_le h hl
  let L j := Classical.choose (aux j)
  have spec (j : β) : (∀ x, F j x → x ∈ L j) ∧
      ∀ i, i < (L j).length → Q (j,i/b) := Classical.choose_spec (aux j)
  apply h.index (fun jr x => ∃ k, (0 < k ∧ k ≤ b) ∧ (L jr.1)[k-1+b*jr.2]? = some x)
  · intro x hx
    obtain ⟨j,hj⟩ := hi x hx
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem ((spec j).1 x hj)
    exact ⟨(j,i/b),(spec j).2 _ hi,i%b+1,⟨Nat.succ_pos _,Nat.mod_lt i hb⟩,
      by simp only [Nat.add_sub_cancel,Nat.mod_add_div,List.getElem?_eq_getElem hi,he]⟩
  intro jr _
  conv => rhs; rw [← Nat.mul_one b]
  apply (Count.interval b).index (fun k x => (L jr.1)[k-1+b*jr.2]? = some x)
  · exact fun _ hx => hx.2
  intro k _
  exact Count.single fun _ hx _ hy => Option.some.inj (hx.2.symm.trans hy.2)

namespace ProgressionAverage
open ProgressionRays ProgressionCount Collisions

variable {N W H n J p q C g T : Nat}

-- One of the two factors has size at least √gcd(pq,C) and divides 2g.
private theorem large_factor (hp : 0 < p) (hq : 0 < q) (cop : p.Coprime q)
    (hc : C = 2*g*(p^2+p*q+q^2)) :
    ∃ d u, d ∣ 2*g ∧ 0 < u ∧ (p = d*u ∨ q = d*u) ∧ Nat.gcd (p*q) C ≤ d^2 := by
  have cp : p.Coprime (p^2+p*q+q^2) := by
    rw [show p^2+p*q+q^2 = q^2+p*(p+q) by grind,
      Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_right]
    exact (cop.pow_right 2).gcd_eq_one
  have cq : q.Coprime (p^2+p*q+q^2) := by
    rw [show p^2+p*q+q^2 = p^2+q*(p+q) by grind,
      Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_left_right]
    exact (cop.symm.pow_right 2).gcd_eq_one
  have hdiv := ((cp.mul_left cq).coprime_dvd_left (Nat.gcd_dvd_left (p*q) C)).dvd_of_dvd_mul_right
    (m := 2*g) (by rw [← hc]; exact Nat.gcd_dvd_right _ _)
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (p*q) C)
  rw [← he] at hdiv ⊢
  rcases Nat.le_total b a with h | h
  · obtain ⟨u,hu⟩ := ha
    exact ⟨a,u,Nat.dvd_trans (Nat.dvd_mul_right _ _) hdiv,
      Nat.pos_of_mul_pos_left (hu ▸ hp),Or.inl hu,by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ h⟩
  · obtain ⟨u,hu⟩ := hb
    exact ⟨b,u,Nat.dvd_trans (Nat.dvd_mul_left _ _) hdiv,
      Nat.pos_of_mul_pos_left (hu ▸ hq),Or.inr hu,by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ h⟩

private abbrev Slot := (Nat × Nat) × Nat

-- Subsequent bins use the large factor d of p or q. The bound n*u*r ≤ 5W
-- pays for all three positive indices by two divisor counts.
private def Extra (W : Nat) (i : Slot) :=
  ∃ u g d, 0 < i.1.1 ∧ 0 < u ∧ 0 < i.2 ∧ i.1.1*u*i.2 ≤ 5*W ∧
    g ∣ 2*i.1.1^2 ∧ d ∣ 2*g ∧ (i.1.2 = g*(d*u) ∨ i.1.2+2*i.1.1^2 = g*(d*u))

private theorem extra_count (ht : FewDivisors (4*(5*W)^2) T) :
    Count (Extra W) (5*W*(T*(T*(T*(T*2))))) := by
  apply (Count.interval (5*W)).index (fun v i => ∃ u g d, 0 < i.1.1 ∧ 0 < u ∧
    i.1.1*u*i.2 = v ∧ g ∣ 2*i.1.1^2 ∧ d ∣ 2*g ∧
    (i.1.2 = g*(d*u) ∨ i.1.2+2*i.1.1^2 = g*(d*u)))
  · rintro i ⟨u,g,d,hn,hu,hr,hv,hg,hd,he⟩
    exact ⟨_,⟨Nat.mul_pos (Nat.mul_pos hn hu) hr,hv⟩,u,g,d,hn,hu,rfl,hg,hd,he⟩
  intro v hv
  have hvb : v ≤ 4*(5*W)^2 := by
    have := Nat.le_mul_of_pos_right (5*W) (show 0 < 5*W by omega)
    rw [Nat.pow_two]
    omega
  have tv := ht v hv.1 hvb
  apply tv.index (fun n i => i.1.1 = n)
  · rintro i ⟨_,u,g,d,_,_,he,_⟩
    exact ⟨_,⟨u*i.2,by rw [← Nat.mul_assoc,he]⟩,rfl⟩
  intro n hn
  have np := Nat.pos_of_dvd_of_pos hn hv.1
  have ns := Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_dvd hv.1 hn) hv.2) 2
  apply tv.index (fun u i => ∃ g d, n*u*i.2 = v ∧ g ∣ 2*n^2 ∧ d ∣ 2*g ∧
    (i.1.2 = g*(d*u) ∨ i.1.2+2*n^2 = g*(d*u)))
  · rintro i ⟨⟨_,u,g,d,_,_,he,hg,hd,hj⟩,rfl⟩
    exact ⟨u,⟨i.1.1*i.2,by rw [← Nat.mul_assoc,Nat.mul_comm u,he]⟩,g,d,he,hg,hd,hj⟩
  intro u hu
  have up := Nat.pos_of_dvd_of_pos hu hv.1
  have h2 := Nat.mul_pos (by decide : 0 < 2) (Nat.pow_pos (n := 2) np)
  apply (ht _ h2 (by omega)).index (fun g i => ∃ d, n*u*i.2 = v ∧ d ∣ 2*g ∧
    (i.1.2 = g*(d*u) ∨ i.1.2+2*n^2 = g*(d*u)))
  · rintro i ⟨_,g,d,he,hg,hd,hj⟩
    exact ⟨g,hg,d,he,hd,hj⟩
  intro g hg
  have := Nat.le_of_dvd h2 hg
  apply (ht _ (Nat.mul_pos (by decide : 0 < 2) (Nat.pos_of_dvd_of_pos hg h2)) (by omega)).index
    (fun d i => n*u*i.2 = v ∧ (i.1.2 = g*(d*u) ∨ i.1.2+2*n^2 = g*(d*u)))
  · rintro i ⟨_,d,he,hd,hj⟩
    exact ⟨d,hd,he,hj⟩
  intro d _
  refine ⟨[((n,g*(d*u)),v/(n*u)),((n,g*(d*u)-2*n^2),v/(n*u))],by simp,?_⟩
  rintro ⟨⟨j,k⟩,r⟩ ⟨⟨⟨⟨_,hj⟩,_⟩,_⟩,he,hk⟩
  have hr : r = v/(n*u) := by rw [← he,Nat.mul_div_cancel_left _ (Nat.mul_pos np up)]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  simp only at hj hk
  rcases hk with h|h
  · exact Or.inl ⟨⟨hj,h⟩,hr⟩
  · exact Or.inr ⟨⟨hj,by omega⟩,hr⟩

def budget (H W : Nat) := (26*H^4)^3 + 4*(5*W)^2

theorem covers (ht : FewDivisors (budget H W) T)
    (hn' : n ≤ H) (hj : 0 < J) (hj' : J ≤ H^2)
    (hg : 0 < g) (hq : g*q = J) (hp : g*p = J+2*n^2)
    (hc : g*C = 8*n^4+12*J*n^2+6*J^2) :
    Count (fun i => i ∣ (p*q)^3) T ∧ Count (fun i => i ∣ C^3) T := by
  have pq : 0 < q := Nat.pos_of_mul_pos_left (show 0 < g*q by omega)
  have pp : 0 < p := Nat.pos_of_mul_pos_left (show 0 < g*p by omega)
  have pc : 0 < C := Nat.pos_of_mul_pos_left (show 0 < g*C by
    rw [hc]; exact Nat.add_pos_right _ (Nat.mul_pos (by decide) (Nat.pow_pos hj)))
  have hb (a : Nat) (ha : a ≤ 26*H^4) : a^3 ≤ budget H W :=
    Nat.le_trans (Nat.pow_le_pow_left ha 3) (Nat.le_add_right _ _)
  have hn2 := Nat.pow_le_pow_left hn' 2
  have hp' : p ≤ 3*H^2 := by have := Nat.le_mul_of_pos_left p hg; omega
  have hq' : q ≤ H^2 := by have := Nat.le_mul_of_pos_left q hg; omega
  refine ⟨ht _ (Nat.pow_pos (Nat.mul_pos pp pq)) (hb _ ?_),
    ht _ (Nat.pow_pos pc) (hb _ ?_)⟩
  · have := Nat.mul_le_mul hp' hq'
    grind
  · have := Nat.le_mul_of_pos_left C hg
    have := Nat.pow_le_pow_left hn' 4
    have := Nat.mul_le_mul hj' hn2
    have := Nat.pow_le_pow_left hj' 2
    grind

private theorem conic_slots (N : Nat) (ht : FewDivisors (budget H W) T)
    (hn : 0 < n) (hn' : n ≤ H) (hj : 0 < J) (hj' : J ≤ H^2) :
    ∃ R, Count (On N W n J) (T^4*R) ∧
      ∀ r, r < R → r = 0 ∨ Extra W ((n,J),r) := by
  let g := Nat.gcd (J+2*n^2) J
  let p := (J+2*n^2)/g
  let q := J/g
  let C := 2*g*(p^2+p*q+q^2)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hj
  have hp : g*p = J+2*n^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hq : g*q = J := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : p.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  have gp : g ∣ 2*n^2 := (Nat.dvd_add_iff_right (show g ∣ J from Nat.gcd_dvd_right _ _)).mpr
    (Nat.gcd_dvd_left _ _)
  have pp := Nat.pos_of_mul_pos_left (show 0 < g*p by omega)
  have pq := Nat.pos_of_mul_pos_left (show 0 < g*q by omega)
  have hc : g*C = 8*n^4+12*J*n^2+6*J^2 := by
    rw [show g*C = 2*((g*p)^2+(g*p)*(g*q)+(g*q)^2) by unfold C; grind,hp,hq]
    grind
  obtain ⟨t1,t2⟩ := covers ht hn' hj hj' hg hq hp hc
  obtain ⟨d,u,hd,hu,he,hb⟩ := large_factor (C := C) pp pq cop rfl
  have dp : d*u ≤ p := by
    have : q ≤ p := Nat.le_of_mul_le_mul_left (by omega : g*q ≤ g*p) hg
    omega
  let R := 5*W/(n*u)+1
  have hL : 3*p*n^2 ≤ C := by
    have := Nat.mul_le_mul_right p (show 2*n^2 ≤ g*p by omega)
    unfold C
    grind
  have hR : 4*(6*Nat.gcd (p*q) C)*W^2 ≤ (R*n*p)^2 := by
    have h1 : 5*W ≤ n*u*R := Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos hn hu))
    have h2 := Nat.mul_le_mul_left d h1
    have h3 := Nat.mul_le_mul_left (R*n) dp
    have h4 := Nat.pow_le_pow_left (show d*(5*W) ≤ R*n*p by grind) 2
    have h5 := Nat.mul_le_mul_right (W^2) hb
    grind
  refine ⟨R,joint hn hj hg hq hp hc cop t1 t2 hn hL (Nat.succ_pos _) hR,?_⟩
  intro r hr
  by_cases hz : r = 0
  · exact Or.inl hz
  have hm := Nat.mul_le_mul_left (n*u) (show r ≤ 5*W/(n*u) from Nat.le_of_lt_succ hr)
  refine Or.inr ⟨u,g,d,hn,hu,Nat.pos_of_ne_zero hz,Nat.le_trans hm (Nat.mul_div_le _ _),gp,hd,?_⟩
  exact he.symm.imp (fun e => hq.symm.trans (congrArg (g*·) e))
    (fun e => hp.symm.trans (congrArg (g*·) e))

/-- The first bin only needs to be charged on the admissible labels.
All remaining bins together are controlled independently of the test. -/
theorem count_by_labels {A : Nat} {P : Nat × Nat → Prop}
    (ht : FewDivisors (budget H W) T) (hT : 0 < T) (test : Count P A) :
    Count (fun i => ∃ n J, (0 < n ∧ n ≤ H) ∧ (0 < J ∧ J ≤ H^2) ∧
        P (n,J) ∧ On N W n J i)
      (A*T^4 + 10*W*T^8) := by
  have ht' : FewDivisors (4*(5*W)^2) T :=
    fun a ha hb => ht a ha (Nat.le_trans hb (Nat.le_add_left _ _))
  have start : Count (fun i : Slot => P i.1 ∧ i.2 = 0) A :=
    test.pull Prod.fst (fun _ hx => hx.1)
      (fun _ h _ k e => Prod.ext e (h.2.trans k.2.symm))
  rw [show A*T^4 + 10*W*T^8 =
      (A + 5*W*(T*(T*(T*(T*2)))))*T^4 by grind]
  apply (start.union (extra_count ht')).blocks (Nat.pow_pos hT)
    (fun nj i => (0 < nj.1 ∧ nj.1 ≤ H) ∧ (0 < nj.2 ∧ nj.2 ≤ H^2) ∧
      P nj ∧ On N W nj.1 nj.2 i)
  · rintro i ⟨n,j,h⟩
    exact ⟨(n,j),h⟩
  rintro ⟨n,j⟩
  by_cases h : (0 < n ∧ n ≤ H) ∧ (0 < j ∧ j ≤ H^2) ∧ P (n,j)
  · obtain ⟨R,hr,hb⟩ := conic_slots N ht h.1.1 h.1.2 h.2.1.1 h.2.1.2
    exact ⟨R,hr.mono (fun _ hx => hx.2.2.2),fun r hh =>
      (hb r hh).imp_left fun a => ⟨h.2.2,a⟩⟩
  · exact ⟨0,Count.empty fun _ hx => h ⟨hx.1,hx.2.1,hx.2.2.1⟩,fun _ hr => by omega⟩

/-- Joint finite bound over all steps with label bounds H,H² and
normalized outer difference at most W. -/
theorem count (ht : FewDivisors (budget H W) T) (hT : 0 < T) :
    Count (fun i => ∃ n J, (0 < n ∧ n ≤ H) ∧ (0 < J ∧ J ≤ H^2) ∧ On N W n J i)
      (H^3*T^4 + 10*W*T^8) := by
  have test : Count (fun i : Nat × Nat => (0 < i.1 ∧ i.1 ≤ H) ∧ (0 < i.2 ∧ i.2 ≤ H^2)) (H^3) := by
    rw [show H^3 = H*H^2 by grind]
    apply (Count.interval H).index (fun n i => i.1 = n)
    · exact fun i h => ⟨_,h.1,rfl⟩
    intro n _
    exact (Count.interval (H^2)).pull Prod.snd (fun _ h => h.1.2)
      (fun _ h _ k e => Prod.ext (h.2.trans k.2.symm) e)
  apply (count_by_labels (N := N) ht hT test).mono
  rintro i ⟨n,J,hn,hj,h⟩
  exact ⟨n,J,hn,hj,⟨hn,hj⟩,h⟩

/-- The gcd of the two sums bounds one factor of n. The other
divides 3J, by the balance equation. -/
theorem split_label {i : Entry} (h : On N W n J i) (hn : 0 < n) :
    ∃ a b, 0 < a ∧ a ≤ Nat.gcd (i.2.a+i.2.b) (i.2.c+i.2.d) ∧ b ∣ 3*J ∧ n = a*b := by
  have hd : n ∣ (i.2.a+i.2.b)*(3*J) :=
    ⟨4*n^2*i.1^2+3*(coord i).y^2,by rw [← h.balance hn]; grind⟩
  obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
  have hg := h.good
  unfold Good at hg
  have dz : a ∣ i.2.c+i.2.d := by
    rw [h.label.gap,← he]
    exact Nat.dvd_add ha (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  exact ⟨a,b,Nat.pos_of_mul_pos_right (show 0 < a*b by omega),
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd ha dz),hb,he.symm⟩

/-- Restricting the gcd of the two sums to G and J to B replaces the
H³ first-bin term by at most B G T. -/
theorem count_gcd {G B : Nat} (ht : FewDivisors (budget H W) T) (hT : 0 < T) :
    Count (fun i : Entry => Nat.gcd (i.2.a+i.2.b) (i.2.c+i.2.d) ≤ G ∧
      ∃ n J, (0 < n ∧ n ≤ H) ∧ (0 < J ∧ J ≤ H^2) ∧ J ≤ B ∧ On N W n J i)
      (B*G*T^5 + 10*W*T^8) := by
  let P (i : Nat × Nat) := (0 < i.2 ∧ i.2 ≤ B ∧ i.2 ≤ H^2) ∧
    ∃ a b, (0 < a ∧ a ≤ G) ∧ b ∣ 3*i.2 ∧ i.1 = a*b
  have test : Count P (B*(G*T)) := by
    apply (Count.interval B).index (fun j i => i.2 = j ∧ j ≤ H^2)
    · exact fun i h => ⟨_,⟨h.1.1,h.1.2.1⟩,rfl,h.1.2.2⟩
    intro j hj
    by_cases h : j ≤ H^2
    case neg => exact Count.empty fun _ hx => h hx.2.2
    have hh : 3*j ≤ budget H W := by
      have hp : 0 < H := by
        by_cases e : H = 0
        · subst H; simp at h; omega
        omega
      have h1 := Nat.pow_le_pow_right hp (show 2 ≤ 4 by decide)
      have h2 := Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 26) (Nat.pow_pos (n := 4) hp))
        (show 1 ≤ 3 by decide)
      rw [Nat.pow_one] at h2
      unfold budget
      omega
    obtain ⟨l,hl,hm⟩ := ht _ (Nat.mul_pos (by decide) hj.1) hh
    apply (Count.interval G).index (fun a i => ∃ b, b ∣ 3*j ∧ i.1 = a*b)
    · rintro i ⟨⟨_,a,b,ha,hb,he⟩,rfl,_⟩
      exact ⟨a,ha,b,hb,he⟩
    intro a _
    exact ⟨l.map (fun b => (a*b,j)),by simpa,fun i hi => by
      obtain ⟨b,hb,he⟩ := hi.2
      exact List.mem_map.mpr ⟨b,hm b hb,Prod.ext he.symm hi.1.2.1.symm⟩⟩
  rw [show B*G*T^5 = B*(G*T)*T^4 by grind]
  apply (count_by_labels (N := N) ht hT test).mono
  rintro i ⟨hg,n,J,hn,hj,hb,h⟩
  obtain ⟨a,b,ha,hle,hd,he⟩ := split_label h hn.1
  exact ⟨n,J,hn,hj,⟨⟨hj.1,hb,hj.2⟩,a,b,⟨ha,Nat.le_trans hle hg⟩,hd,he⟩,h⟩

end ProgressionAverage
end Erdos1206
