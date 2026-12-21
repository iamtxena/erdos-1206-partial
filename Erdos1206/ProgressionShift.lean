import Erdos1206.ProgressionMaximal
import Erdos1206.ShiftDecomp

/-!
For a rational centre j/b use the integral distance |bJ - j n²|.
At n ≤ K encode q, and otherwise encode |2bq - j(p-q)|. This
keeps V of order √(NK) when the distance is at most K², uniformly
in both coefficients. The zero distance case has a separate bound.
-/

namespace Erdos1206.ProgressionShift
open ProgressionRays ProgressionCount ProgressionAverage ProgressionHeight Collisions
open ProgressionMaximal

variable {N W K R V T n J p q g j b δ : Nat}

def Dist (j b n J δ : Nat) := b*J = j*n^2+δ ∨ b*J+δ = j*n^2

private def Read (j b h a q : Nat) := q = a ∨ 2*b*q = j*h+a ∨ 2*b*q+a = j*h

private theorem readable (j : Nat) (hb : 0 < b) : Readable (Read j b) 3 := by
  intro h a
  refine ⟨[a,(j*h+a)/(2*b),(j*h-a)/(2*b)],by simp,?_⟩
  have pos := Nat.mul_pos (by decide : 0 < 2) hb
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases hq with e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl (by rw [← e,Nat.mul_div_cancel_left _ pos]))
  · exact Or.inr (Or.inr (by rw [← e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ pos]))

/-- The factor 2 accounts for the two possible signs, even when b > 1. -/
theorem labels (j : Nat) (hb : 0 < b) (ht : FewDivisors R T) :
    Count (fun i : Nat × Nat => ∃ δ, ProgressionTail.Bounded R (i.1,δ) ∧
        Dist j b i.1 i.2 δ) (R*(T*T)*2) := by
  apply (ProgressionTail.labels ht).index (fun z i => i.1 = z.1 ∧ Dist j b z.1 i.2 z.2)
  · rintro i ⟨δ,hd,hs⟩
    exact ⟨(i.1,δ),hd,rfl,hs⟩
  intro z _
  refine ⟨[(z.1,(j*z.1^2+z.2)/b),(z.1,(j*z.1^2-z.2)/b)],by simp,?_⟩
  rintro i ⟨_,hi,e|e⟩
  · rw [← e,Nat.mul_div_cancel_left _ hb]
    exact List.mem_cons.mpr (Or.inl (Prod.ext hi rfl))
  · rw [← e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hb]
    exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Prod.ext hi rfl)))

/-- The short code for large n. No dependence on the size of j or b. -/
theorem distance_code (hg : 0 < g) (hq : g*q = J)
    (hp : g*p = J+2*n^2) (hd : Dist j b n J δ) (hd' : 0 < δ) :
    ∃ a, 0 < a ∧ (2*b*q = j*(p-q)+a ∨ 2*b*q+a = j*(p-q)) ∧
      g*a = 2*δ ∧ n^2*a ≤ δ*p := by
  have hh : g*(p-q) = 2*n^2 := by rw [Nat.mul_sub,hq,hp]; omega
  have h1 : g*(2*b*q) = 2*(b*J) := by rw [← hq]; grind
  have h2 : g*(j*(p-q)) = 2*(j*n^2) := by rw [Nat.mul_left_comm,hh]; grind
  suffices ∃ a, (2*b*q = j*(p-q)+a ∨ 2*b*q+a = j*(p-q)) ∧ g*a = 2*δ by
    obtain ⟨a,hs,ha⟩ := this
    refine ⟨a,Nat.pos_of_mul_pos_left (show 0 < g*a by omega),hs,ha,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) hg)
    have := Nat.mul_le_mul_right δ (show 2*n^2 ≤ g*p by omega)
    rw [show 2*g*(n^2*a) = 2*n^2*(g*a) by grind,ha]
    grind
  rcases hd with he|he
  · have le := Nat.le_of_mul_le_mul_left
      (show g*(j*(p-q)) ≤ g*(2*b*q) by omega) hg
    refine ⟨2*b*q-j*(p-q),Or.inl (by omega),?_⟩
    rw [Nat.mul_sub]; omega
  · have le := Nat.le_of_mul_le_mul_left
      (show g*(2*b*q) ≤ g*(j*(p-q)) by omega) hg
    refine ⟨j*(p-q)-2*b*q,Or.inr (by omega),?_⟩
    rw [Nat.mul_sub]; omega

theorem coded (hn : 0 < n) (hj : 0 < J) (hd : Dist j b n J δ)
    (hd' : 0 < δ) (hk : δ ≤ K^2) : Coded (Read j b) N K n J := by
  left
  intro g p q hg hq hp
  rcases Nat.le_total n K with small|large
  · have le : q ≤ p := Nat.le_of_mul_le_mul_left (by omega : g*q ≤ g*p) hg
    exact ⟨q,Nat.pos_of_mul_pos_left (show 0 < g*q by omega),Or.inl rfl,
      Nat.mul_le_mul small (Nat.pow_le_pow_left le 2)⟩
  obtain ⟨a,ha,hr,_,he⟩ := distance_code hg hq hp hd hd'
  have lo : n*a ≤ K*p := by
    apply Nat.le_of_mul_le_mul_left _ hn
    have := Nat.mul_le_mul_right p (Nat.le_trans hk
      (show K^2 ≤ n*K by rw [Nat.pow_two]; exact Nat.mul_le_mul_right K large))
    grind
  have ap : a ≤ p := Nat.le_of_mul_le_mul_left
    (Nat.le_trans lo (Nat.mul_le_mul_right _ large)) hn
  refine ⟨a,ha,Or.inr hr,?_⟩
  have := Nat.mul_le_mul lo ap
  grind

/-- All reduced steps with nonzero distance. If R ≤ K², the first
bins cost 2RT⁶ and the other bins cost 3VT⁸. -/
theorem nonzero (j : Nat) (hb : 0 < b) (hN : 0 < N)
    (ht : FewDivisors (limit N) T) (hT : 0 < T)
    (hr : R ≤ K^2) (hr' : R ≤ limit N) (hv : 1536*N*K ≤ V^2) (hv' : V ≤ limit N) :
    Count (fun i : Entry => 0 < i.1 ∧ Good N i.2 ∧ Reduced i.1 i.2 ∧
      ∃ n J δ, 0 < n ∧ 0 < J ∧ 0 < δ ∧ Dist j b n J δ ∧ Nat.lcm n δ ≤ R ∧
        Label i.1 n J i.2) (2*R*T^6 + 3*V*T^8) := by
  have ls := labels (R := R) (T := T) j hb (fun a ha h => ht a ha (Nat.le_trans h hr'))
  rw [show 2*R*T^6 + 3*V*T^8 = R*(T*T)*2*T^4 + V*3*T^8 by grind]
  apply (coded_count hN ht hT hv hv' ls (readable j hb)).mono
  rintro i ⟨hm,hw,red,n,J,δ,hn,hj,hδ,hd,hl,h⟩
  have le := Nat.le_of_dvd (Nat.lcm_pos hn hδ) (Nat.dvd_lcm_right n δ)
  exact ⟨n,J,hn,hj,⟨δ,⟨hn,hδ,hl⟩,hd⟩,coded hn hj hd hδ (by omega),on_of_label hm hw red h⟩

/-- On the exact centre use q and K = R. -/
theorem zero (j : Nat) (hb : 0 < b) (hN : 0 < N)
    (ht : FewDivisors (limit N) T) (hT : 0 < T)
    (hv : 1536*N*R ≤ V^2) (hv' : V ≤ limit N) :
    Count (fun i : Entry => 0 < i.1 ∧ Good N i.2 ∧ Reduced i.1 i.2 ∧
      ∃ n J, 0 < n ∧ 0 < J ∧ n ≤ R ∧ b*J = j*n^2 ∧ Label i.1 n J i.2)
      (R*T^4 + V*T^8) := by
  have ls : Count (fun z : Nat × Nat => (0 < z.1 ∧ z.1 ≤ R) ∧ b*z.2 = j*z.1^2) R := by
    apply (Count.interval R).pull Prod.fst (fun _ h => h.1)
    intro x h y k e
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_left hb (by rw [h.2,k.2,e]))
  apply (ProgressionHeight.count hN ht hT hv hv' ls).mono
  rintro i ⟨hm,hw,red,n,J,hn,hj,le,he,h⟩
  exact ⟨n,J,hn,hj,⟨⟨hn,le⟩,he⟩,Or.inl (Nat.mul_le_mul le
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2)),on_of_label hm hw red h⟩

/-- At the full step, bJ = jn² implies n divides b. In particular
the zero distance rows for integral shifts all have n = 1. -/
theorem zero_full {m : Nat} {w : Quad} (h : On N W n J (m,w))
    (hs : m = step w) (hn : 0 < n) (he : b*J = j*n^2) : n ∣ b := by
  let d := Nat.gcd n J
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have nd : d*(n/d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have jd : d*(J/d) = J := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have co := coprime h hs hn nd.symm jd.symm (Nat.coprime_div_gcd_div_gcd dp)
  apply co.dvd_of_dvd_mul_right (n := J/d)
  refine ⟨j*(n/d),Nat.eq_of_mul_eq_mul_left dp ?_⟩
  rw [Nat.mul_left_comm d b,jd,he,Nat.mul_left_comm d n,Nat.mul_left_comm d j,nd]
  grind

end Erdos1206.ProgressionShift
