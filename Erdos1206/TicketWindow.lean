import Erdos1206.PrimitiveBudget

/-! Exact length of the interval of ambient bounds N where a specified
ticket is affordable and the quotient is h. The carry from the last
partial interval matters when averaging a single height. -/
namespace Erdos1206.PrefixTree.PrimeEscape
open PrimeCoupling
variable {r w b h N M : Nat}

theorem outside_mono (ok : r ∈ outside M) (le : M ≤ N) : r ∈ outside N := by
  obtain ⟨L,v,t,p⟩ := certified_iff.mpr ok
  exact certified_iff.mp ⟨L,v,t,Nat.le_trans p le⟩

def windowList (h r w b : Nat) :=
  List.range' (r * max (h*w) b) ((r*w)*(h+1) - r * max (h*w) b)

theorem window_length (h r w b : Nat) :
    (windowList h r w b).length = r * ((h+1)*w - max (h*w) b) := by
  rw [windowList,List.length_range',Nat.mul_sub,show r*((h+1)*w) = r*w*(h+1) by ac_rfl]

theorem mem_window (pr : 0 < r) (pw : 0 < w) :
    N ∈ windowList h r w b ↔ N/(r*w) = h ∧ r*b ≤ N := by
  have pos := Nat.mul_pos pr pw
  have eq : N/(r*w) = h ↔ r*(h*w) ≤ N ∧ N < (r*w)*(h+1) := by
    rw [show r*(h*w) = h*(r*w) by ac_rfl,Nat.mul_comm (r*w) (h+1),
      ← Nat.le_div_iff_mul_le pos,← Nat.div_lt_iff_lt_mul pos]
    omega
  rw [eq,windowList,List.mem_range']
  simp only [Nat.one_mul]
  rcases Nat.le_total (h*w) b with le|le
  · rw [Nat.max_eq_right le]
    have := Nat.mul_le_mul_left r le
    exact ⟨by rintro ⟨i,hi,e⟩; omega, fun _ => ⟨N-r*b,by omega⟩⟩
  rw [Nat.max_eq_left le]
  have := Nat.mul_le_mul_left r le
  exact ⟨by rintro ⟨i,hi,e⟩; omega, fun _ => ⟨N-r*(h*w),by omega⟩⟩

/-- Each represented N contributes its own outside multiplier r*w.
The remaining membership test is needed at just the lower endpoint. -/
theorem window_outside (pr : 0 < r) (ticket : Ticket w b) (ph : 0 < h)
    (start : r ∈ outside (r*(h*w))) (mem : N ∈ windowList h r w b) :
    N/(r*w) = h ∧ r*w ∈ outside N := by
  have pw := Nat.lt_trans Nat.zero_lt_one ticket.1
  obtain ⟨eq,le⟩ := (mem_window pr pw).mp mem
  have low : (r*w)*h ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos pr pw)).mp (Nat.le_of_eq eq.symm)
  have bound := Nat.le_trans (Nat.le_mul_of_pos_right _ ph) low
  rw [show r*w*h = r*(h*w) by ac_rfl] at low
  exact ⟨eq,(peel ticket le ⟨Nat.mul_pos pr pw,bound⟩).mpr (outside_mono start low)⟩

/-- Conversely the first affordable ticket forces membership of the
window at its least cost. -/
theorem outside_window {d : Nat} (hd : 1 < d) (ok : d ∈ outside N)
    (eq : N/d = h) (cost : Nat → Nat)
    (least : ∀ a z, Ticket a z → cost a ≤ z) :
    ∃ r w, d = r*w ∧ 1 < w ∧ r ∈ outside N ∧ N ∈ windowList h r w (cost w) := by
  obtain ⟨r,w,b,rfl,ticket,le,sub⟩ :=
    (outside_step hd (mem_outside.mp ok).2.1).mp ok
  have pr := (mem_outside.mp sub).1
  exact ⟨r,w,rfl,ticket.1,sub,(mem_window pr (Nat.lt_trans Nat.zero_lt_one ticket.1)).mpr
    ⟨eq,Nat.le_trans (Nat.mul_le_mul_left _ (least w b ticket)) le⟩⟩

end Erdos1206.PrefixTree.PrimeEscape
