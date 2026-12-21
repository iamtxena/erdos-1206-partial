import Erdos1206.Triples

/-! Greedy scales for the dilations of the 3367 sextuple.

A scale is `s * r` with `s` in a fixed finite list of `{2,3,5,11,17}`-smooth
numbers and `r` coprime to `5610 = 2*3*5*11*17`. The list is the greedy
choice in increasing order (`scripts/greedy_scales.py 10 6 4 3 2`, 256 entries). Its density
`prod (1-1/p) * sum 1/s ≈ 0.59047` exceeds the
`187/324 ≈ 0.57716` of `Triples.Allowed`; the untruncated greedy set
has density ≈ 0.59340 (`scripts/scale_lattice.py`). The density
statements are on paper; this file proves the disjointness. -/
namespace Erdos1206
namespace Greedy

def smooth : List Nat := [1, 2, 3, 4, 6, 12, 25, 36, 40, 50, 72, 75, 81, 100, 108, 121, 150, 176, 187, 216, 240, 242, 243, 255, 352, 440, 480, 484, 500, 605, 640, 704, 720, 765, 900, 1000, 1122, 1152, 1210, 1215, 1350, 1375, 1536, 2000, 2112, 2244, 2295, 2304, 2420, 2430, 2700, 2750, 3000, 3267, 3375, 3456, 3888, 4608, 4675, 4860, 5440, 5500, 5610, 6171, 6336, 6400, 6534, 6885, 7040, 7776, 8712, 8800, 9600, 9801, 12000, 13365, 14025, 14400, 15125, 16200, 16320, 16456, 17600, 18000, 19125, 19602, 21384, 21780, 23040, 24200, 24300, 26730, 26928, 27225, 28160, 29920, 30250, 30375, 30976, 33048, 36000, 40392, 41472, 42240, 42768, 43560, 48600, 53856, 54450, 57600, 60500, 60750, 63360, 74800, 75735, 77760, 81675, 88000, 95040, 97200, 99000, 114048, 117612, 124416, 140250, 142560, 148500, 151470, 155520, 168300, 172125, 185856, 192000, 195840, 216000, 222156, 228096, 246840, 261360, 272000, 287232, 296208, 324000, 329120, 334125, 352000, 387200, 392040, 420750, 440640, 490050, 499851, 518400, 528000, 528768, 534600, 557568, 580800, 588060, 633600, 646272, 648000, 658240, 660960, 673200, 771375, 784080, 789888, 841500, 918000, 1009800, 1036800, 1057536, 1088000, 1254528, 1267200, 1296000, 1368576, 1470150, 1548800, 1555200, 1579776, 1645600, 1672704, 1782000, 1817640, 1944000, 2057000, 2065500, 2178000, 2272050, 2585088, 2992000, 3110400, 3267000, 3590400, 3635280, 3949440, 4114000, 4165425, 4900500, 5816448, 6336000, 7180800, 7350750, 7744000, 7755264, 8262000, 8363520, 8886240, 9792000, 10098000, 10575360, 11360250, 12496275, 13219200, 14217984, 15054336, 15681600, 18817920, 19008000, 19602000, 19747200, 19994040, 22720500, 23522400, 24684000, 26658720, 29376000, 34214400, 36352800, 39494400, 42768000, 47044800, 52272000, 62481375, 78988800, 85307904, 88128000, 98736000, 116328960, 121176000, 145411200, 171072000, 209088000, 222156000, 264384000, 470448000, 666468000, 1279618560, 1332936000, 1599523200, 1881792000, 3199046400, 6398092800, 15995232000]

def coeff : List Nat := [2,15,9,16,33,34]

def Allowed (t : Nat) := 0 < t ∧ ∃ s ∈ smooth, ∃ r, t = s*r ∧ Nat.Coprime r 5610

def divCheck : Bool := coeff.all fun a => smooth.all fun s => (5610^20) % (a*s) == 0

def injCheck : Bool :=
  coeff.all fun a => coeff.all fun b => a == b ||
    smooth.all fun s => (a*s) % b != 0 || !(smooth.contains (a*s/b))

set_option maxRecDepth 100000 in
theorem divCheck_ok : divCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem injCheck_ok : injCheck = true := by decide +kernel

theorem smooth_dvd {a s : Nat} (ha : a ∈ coeff) (hs : s ∈ smooth) : a*s ∣ 5610^20 := by
  have h := divCheck_ok
  simp only [divCheck,List.all_eq_true,beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero (h a ha s hs)

theorem inj {a b s s' : Nat} (ha : a ∈ coeff) (hb : b ∈ coeff) (hs : s ∈ smooth)
    (hs' : s' ∈ smooth) (e : a*s = b*s') : a = b := by
  have h := injCheck_ok
  simp only [injCheck,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  rcases h a ha b hb with h|h
  · exact h
  · have pos : ∀ x ∈ coeff, 0 < x := by decide
    have hpos := pos b hb
    have m : (a*s) % b = 0 := by rw [e]; exact Nat.mul_mod_right b s'
    have q : a*s/b = s' := by rw [e]; exact Nat.mul_div_cancel_left s' hpos
    have := h s hs
    simp only [m,q,bne_self_eq_false] at this
    have : smooth.any (fun x => s' == x) = true :=
      List.any_eq_true.mpr ⟨s',hs',beq_self_eq_true _⟩
    simp_all

private theorem cancel {x y r r' : Nat} (hx : Nat.Coprime r' x) (hy : Nat.Coprime r y)
    (e : x*r = y*r') : x = y := by
  apply Nat.dvd_antisymm
  · exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hx) ⟨r,e.symm⟩
  · exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hy) ⟨r',e⟩

theorem unique {t u n : Nat} (ht : Allowed t) (hu : Allowed u)
    (hx : n ∈ triple3367 t) (hy : n ∈ triple3367 u) : t = u := by
  change n ∈ coeff.map (fun x => x*t) at hx
  change n ∈ coeff.map (fun x => x*u) at hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hy
  obtain ⟨tpos,s,hs,r,rfl,hr⟩ := ht
  obtain ⟨_,s',hs',r',rfl,hr'⟩ := hu
  have cx : Nat.Coprime r' (a*s) :=
    Nat.Coprime.coprime_dvd_right (smooth_dvd ha hs) (Nat.Coprime.pow_right 20 hr')
  have cy : Nat.Coprime r (b*s') :=
    Nat.Coprime.coprime_dvd_right (smooth_dvd hb hs') (Nat.Coprime.pow_right 20 hr)
  have e : (a*s)*r = (b*s')*r' := by rw [Nat.mul_assoc,Nat.mul_assoc]; exact he.symm
  have xy := cancel cx cy e
  have hab := inj ha hb hs hs' xy
  subst hab
  have pos : ∀ x ∈ coeff, 0 < x := by decide
  exact Nat.eq_of_mul_eq_mul_left (pos a ha) he.symm

/-- The greedy scales give pairwise disjoint sextuples. -/
theorem disjoint {T : List Nat} (hd : T.Nodup) (h : ∀ t ∈ T, Allowed t) :
    (T.flatMap triple3367).Nodup := by
  induction T with
  | nil => simp
  | cons t T ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have ht := h t (.head _)
    have hT : ∀ u ∈ T, Allowed u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih hd hT,?_⟩
    · have hp := ht.1
      simp [triple3367]
      omega
    · rintro x hx _ hy rfl
      obtain ⟨u,hu,hy⟩ := List.mem_flatMap.mp hy
      exact hn (unique ht (hT u hu) hx hy ▸ hu)

/-- The two constructions both allow 25, since the valuation 2 at 5 is even. -/
theorem allowed_25 : Allowed 25 := ⟨by decide,25,by decide,1,by decide,by decide⟩

theorem allowed_36 : Allowed 36 := ⟨by decide,36,by decide,1,by decide,by decide⟩

/-- Neither construction contains the other. The two witnesses conflict
at the common endpoint 576 = 16 * 36 = 9 * 64. -/
theorem incomparable : (Allowed 36 ∧ ¬ Triples.Allowed 36) ∧
    (Triples.Allowed 64 ∧ ¬ Allowed 64) := by
  refine ⟨⟨allowed_36,Triples.rejects_36⟩,Triples.allowed_64,?_⟩
  intro h
  have he := unique (n := 576) allowed_36 h (by decide) (by decide)
  omega

end Greedy
end Erdos1206
