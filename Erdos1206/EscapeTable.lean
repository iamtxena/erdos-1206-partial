import Erdos1206.PrimeEscape

/-!
Certified escape heights.  `Cert p q` is a decidable certificate that the
prime `p` meets a genuine cube row `q` of height `q.b` in exactly two of its
four entries, so `p` fails closure already at height `q.b < p^2`.  The table
`certs` carries 142 machine-checked certificates (all primes with an escape
height at most 120p, found by `scripts/r137_escapes.cpp`), and `esc` is the
resulting cost function fed to `budget`.  `budget_mul_le_iff` shows that the
accumulated budget test is exactly the family of per-prime suffix tests.
-/
namespace Erdos1206.PrefixTree.PrimeEscape
open Sieve Collisions RowExcess PrimeCoupling
variable {N p b : Nat} {c c' : Nat → Nat}

theorem prime_of_trial (h1 : 1 < p) (h : ∀ d, 1 < d → d*d ≤ p → ¬ d ∣ p) : Prime p := by
  refine ⟨h1,fun d hd => ?_⟩
  by_cases d1 : d = 1
  · exact Or.inl d1
  by_cases dp : d = p
  · exact Or.inr dp
  exfalso
  have pos : 0 < p := by omega
  have d0 : 0 < d := Nat.pos_of_dvd_of_pos hd pos
  obtain ⟨e,he⟩ := hd
  have e0 : 0 < e := by
    cases e with
    | zero => simp at he; omega
    | succ k => omega
  have e1 : e ≠ 1 := by rintro rfl; omega
  rcases Nat.lt_or_ge (d*d) (p+1) with small|big
  · exact h d (by omega) (by omega) ⟨e,he⟩
  · refine h e (by omega) ?_ ⟨d,by rw [he, Nat.mul_comm]⟩
    have lt : e < d := by
      by_cases hc : e < d
      · exact hc
      · exfalso
        have : d*d ≤ d*e := Nat.mul_le_mul (Nat.le_refl d) (by omega)
        omega
    have : e*e ≤ d*e := Nat.mul_le_mul_right e (by omega)
    omega

theorem prime_of_small {K : Nat} (h1 : 1 < p) (hK : p < K*K)
    (h : ∀ d, d < K → 1 < d → d*d ≤ p → ¬ d ∣ p) : Prime p := by
  refine prime_of_trial h1 fun d hd sq => h d ?_ hd sq
  by_cases hc : d < K
  · exact hc
  · exfalso
    have : K*K ≤ d*d := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- A decidable escape certificate: a genuine cube row of height `q.b`
meeting the multiples of `p` twice but not everywhere. -/
def Cert (p : Nat) (q : Quad) : Prop :=
  Good q.b q ∧ ∃ x ∈ support q, ∃ y ∈ support q, x ≠ y ∧ p ∣ x ∧ p ∣ y ∧
    ∃ z ∈ support q, ¬ p ∣ z

instance (p : Nat) (q : Quad) : Decidable (Cert p q) := by unfold Cert Good; infer_instance

theorem valid_of_cert {q : Quad} (h : Cert p q) : Valid p q.b := by
  obtain ⟨g,x,hx,y,hy,ne,dx,dy,z,hz,nz⟩ := h
  exact Or.inr fun s => nz (s q g x hx y hy ne dx dy z hz)


private theorem max_cases (a b : Nat) : max a b = a ∨ max a b = b := by
  rcases Nat.le_total a b with h|h
  · exact Or.inr (Nat.max_eq_right h)
  · exact Or.inl (Nat.max_eq_left h)

theorem budget_mono {L : List Nat} (h : ∀ q ∈ L, c q ≤ c' q) :
    budget c L ≤ budget c' L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons q L ih =>
    refine Nat.max_le.mpr ⟨Nat.le_trans (h q (.head _)) (Nat.le_max_left _ _),
      Nat.le_trans (Nat.mul_le_mul_left q (ih fun r hr => h r (.tail _ hr)))
        (Nat.le_max_right _ _)⟩

theorem prod_le_budget {L : List Nat} : L.prod ≤ budget c L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons q L ih =>
    rw [List.prod_cons]
    exact Nat.le_trans (Nat.mul_le_mul_left q ih) (Nat.le_max_right _ _)

/-- The accumulated budget test is **exactly** the family of per-prime
suffix tests. -/
theorem budget_mul_le_iff {L : List Nat} {m : Nat} :
    m * budget c L ≤ N ↔
      m * L.prod ≤ N ∧ ∀ pre p suf, L = pre ++ p :: suf → m * pre.prod * c p ≤ N := by
  induction L generalizing m with
  | nil =>
    simp only [budget, List.prod_nil]
    exact ⟨fun h => ⟨h, by rintro pre p suf e; simp at e⟩, fun h => h.1⟩
  | cons q L ih =>
    constructor
    · intro h
      have h1 : m * c q ≤ N :=
        Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_max_left _ _)) h
      have h2 : m * q * budget c L ≤ N := by
        rw [Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left m (Nat.le_max_right _ _)) h
      obtain ⟨p1,p2⟩ := ih.mp h2
      refine ⟨by rw [List.prod_cons, ← Nat.mul_assoc]; exact p1, ?_⟩
      rintro pre p suf e
      match pre, e with
      | [], e =>
        have hq : p = q := by simpa using (congrArg (fun l => l.headD 0) e).symm
        simpa [hq] using h1
      | r :: pre, e =>
        have hr : r = q := by simpa using (congrArg (fun l => l.headD 0) e).symm
        have ht : L = pre ++ p :: suf := by simpa using congrArg List.tail e
        have hp := p2 pre p suf ht
        rw [List.prod_cons, hr]
        calc m * (q * pre.prod) * c p = m * q * pre.prod * c p := by
              rw [Nat.mul_assoc m q pre.prod]
          _ ≤ N := hp
    · rintro ⟨hp, hs⟩
      have h1 : m * c q ≤ N := by simpa using hs [] q L rfl
      have h2 : m * (q * budget c L) ≤ N := by
        rw [← Nat.mul_assoc]
        refine ih.mpr ⟨by rw [List.prod_cons] at hp; rw [← Nat.mul_assoc] at hp; exact hp, ?_⟩
        rintro pre p suf e
        have hq := hs (q :: pre) p suf (by rw [List.cons_append, e])
        rw [List.prod_cons, ← Nat.mul_assoc m q pre.prod] at hq
        exact hq
      rcases max_cases (c q) (q * budget c L) with e|e <;> rw [budget, e]
      · exact h1
      · exact h2

theorem budget_le_iff {L : List Nat} :
    budget c L ≤ N ↔ L.prod ≤ N ∧ ∀ pre p suf, L = pre ++ p :: suf → pre.prod * c p ≤ N := by
  have h := budget_mul_le_iff (c := c) (L := L) (N := N) (m := 1)
  simpa using h


/-- Machine-checked escape heights: every prime whose witnessed row has
height at most `120 p`.  Produced by `scripts/r137_escapes.cpp`. -/
def certs : List (Nat × Quad) := [
  (13, ⟨17,39,26,36⟩),
  (19, ⟨17,76,38,73⟩),
  (31, ⟨62,109,90,93⟩),
  (37, ⟨74,394,291,333⟩),
  (43, ⟨86,344,197,323⟩),
  (61, ⟨183,1265,366,1256⟩),
  (67, ⟨251,469,378,402⟩),
  (73, ⟨216,730,487,657⟩),
  (79, ⟨237,2266,1501,2022⟩),
  (97, ⟨485,1164,792,1061⟩),
  (103, ⟨206,613,309,594⟩),
  (109, ⟨646,2071,1567,1744⟩),
  (127, ⟨1140,7941,2413,7874⟩),
  (139, ⟨467,3892,2576,3475⟩),
  (151, ⟨2174,7701,4530,7205⟩),
  (157, ⟨628,3095,1727,2914⟩),
  (163, ⟨1141,2772,2014,2445⟩),
  (181, ⟨543,4197,3221,3439⟩),
  (193, ⟨2509,4898,3237,4632⟩),
  (199, ⟨4929,6965,5373,6713⟩),
  (211, ⟨844,4772,2321,4591⟩),
  (223, ⟨73,3366,892,3345⟩),
  (229, ⟨3664,5417,4122,5169⟩),
  (271, ⟨4878,11607,6754,11111⟩),
  (277, ⟨5925,13019,6648,12848⟩),
  (283, ⟨3869,9469,7075,8207⟩),
  (307, ⟨12747,14429,12894,14312⟩),
  (313, ⟨11812,18154,13459,17317⟩),
  (331, ⟨662,3961,2969,3310⟩),
  (337, ⟨5392,12806,7363,12293⟩),
  (349, ⟨2792,38476,16993,37343⟩),
  (367, ⟨4404,11104,6973,10371⟩),
  (373, ⟨251,24245,12350,23126⟩),
  (397, ⟨1190,14257,11116,11513⟩),
  (409, ⟨51,29857,22495,24789⟩),
  (421, ⟨6736,14618,11719,12209⟩),
  (433, ⟨1732,41248,26413,37267⟩),
  (439, ⟨11853,32352,25462,26693⟩),
  (457, ⟨6497,21479,12710,20108⟩),
  (463, ⟨5039,33336,9260,33135⟩),
  (487, ⟨4870,24105,17532,20593⟩),
  (499, ⟨1497,59880,23665,58622⟩),
  (523, ⟨159,35961,11506,35564⟩),
  (541, ⟨541,30867,4411,30837⟩),
  (547, ⟨1641,27897,21293,22933⟩),
  (571, ⟨26837,53556,33389,51390⟩),
  (577, ⟨9613,27323,15579,25965⟩),
  (601, ⟨1800,13823,3606,13751⟩),
  (607, ⟨46831,62521,49774,60712⟩),
  (613, ⟨18390,27215,18903,26972⟩),
  (619, ⟨1857,8910,2476,8873⟩),
  (631, ⟨18299,58594,22675,58052⟩),
  (673, ⟨2019,28767,20863,24515⟩),
  (709, ⟨3977,66646,20561,65992⟩),
  (733, ⟨2199,24922,18127,21204⟩),
  (751, ⟨41305,73598,58590,64473⟩),
  (769, ⟨48235,89204,64228,82283⟩),
  (787, ⟨12592,26758,19351,24049⟩),
  (811, ⟨3244,27574,12709,26659⟩),
  (823, ⟨41973,73839,43717,73247⟩),
  (853, ⟨7677,38411,8279,38385⟩),
  (859, ⟨9969,85900,23193,85378⟩),
  (877, ⟨50866,98033,68041,91208⟩),
  (883, ⟨35012,53863,44943,47682⟩),
  (991, ⟨14041,59669,32703,56487⟩),
  (1009, ⟨1009,37333,13987,36667⟩),
  (1033, ⟨47518,64046,48259,63629⟩),
  (1063, ⟨29764,77295,57402,66871⟩),
  (1069, ⟨10690,118482,90609,97279⟩),
  (1093, ⟨17642,103197,74324,88533⟩),
  (1129, ⟨19193,46289,31877,41957⟩),
  (1153, ⟨14277,109982,51885,106076⟩),
  (1201, ⟨13211,50442,27539,47880⟩),
  (1213, ⟨20621,97651,77632,77864⟩),
  (1249, ⟨22482,89928,38323,88037⟩),
  (1291, ⟨52931,85893,54668,85206⟩),
  (1321, ⟨7926,33480,21529,30383⟩),
  (1327, ⟨23886,113865,86782,94217⟩),
  (1381, ⟨40049,90271,65882,80098⟩),
  (1459, ⟨31124,157572,121097,129399⟩),
  (1471, ⟨70608,142199,90807,135332⟩),
  (1567, ⟨14022,56412,29773,53819⟩),
  (1597, ⟨8513,110193,52701,106037⟩),
  (1627, ⟨57276,131787,92882,118771⟩),
  (1663, ⟨18293,155235,119736,126626⟩),
  (1699, ⟨90047,168201,135974,143820⟩),
  (1789, ⟨25046,59220,26027,59037⟩),
  (1801, ⟨41399,55831,46801,52229⟩),
  (1861, ⟨44280,178058,132131,150741⟩),
  (1867, ⟨98951,144666,115754,134727⟩),
  (1993, ⟨83706,235337,159440,212289⟩),
  (1999, ⟨47976,189253,91954,182829⟩),
  (2017, ⟨18153,62551,41328,56476⟩),
  (2029, ⟨2029,58733,46567,46667⟩),
  (2053, ⟨22583,199141,122039,182629⟩),
  (2143, ⟨64290,226351,175726,186015⟩),
  (2161, ⟨17288,67320,48149,58347⟩),
  (2239, ⟨26868,132101,90630,116477⟩),
  (2617, ⟨56899,107297,81127,96029⟩),
  (2659, ⟨85088,164858,123623,147473⟩),
  (2731, ⟨60082,174784,112141,160651⟩),
  (2857, ⟨40697,245702,91424,241793⟩),
  (2971, ⟨130724,184202,157301,166211⟩),
  (3001, ⟨18006,131760,52469,129043⟩),
  (3019, ⟨32003,179550,99627,169064⟩),
  (3109, ⟨142633,344987,270483,289137⟩),
  (3229, ⟨16145,140743,66780,135618⟩),
  (3343, ⟨80009,290841,110319,287531⟩),
  (3469, ⟨10407,242830,107407,235620⟩),
  (3571, ⟨60707,128521,89275,117809⟩),
  (3847, ⟨295415,453946,342383,429424⟩),
  (3943, ⟨81774,212922,138005,196363⟩),
  (4297, ⟨38592,298981,206256,262117⟩),
  (4561, ⟨108109,269099,191562,239400⟩),
  (4597, ⟨22985,519517,38593,519461⟩),
  (4729, ⟨28374,461287,166447,453984⟩),
  (5059, ⟨80944,265247,144343,252950⟩),
  (5113, ⟨15336,373249,184068,357697⟩),
  (5167, ⟨25835,222139,129175,206639⟩),
  (5281, ⟨31686,227520,121463,215569⟩),
  (5683, ⟨22732,288683,203563,250052⟩),
  (5779, ⟨335182,508552,420967,455617⟩),
  (5857, ⟨127459,556415,370709,497845⟩),
  (6079, ⟨91185,559268,236393,545670⟩),
  (6163, ⟨6163,511289,338965,455831⟩),
  (6379, ⟨89306,310590,210507,277397⟩),
  (7459, ⟨82049,683296,462458,604297⟩),
  (7591, ⟨646469,766691,676172,743918⟩),
  (7963, ⟨349147,541484,461854,468467⟩),
  (9091, ⟨605321,992970,654552,972737⟩),
  (9109, ⟨77867,910900,573867,827820⟩),
  (9157, ⟨191268,956089,640990,851601⟩),
  (9187, ⟨253369,979471,753334,808456⟩),
  (9721, ⟨145440,962379,602702,877411⟩),
  (9739, ⟨203490,1046557,613557,973900⟩),
  (9907, ⟨733118,1149212,938519,1027601⟩),
  (12049, ⟨253029,1136520,315197,1132606⟩),
  (12451, ⟨186390,1473119,859119,1369610⟩),
  (12781, ⟨153180,1380348,472897,1362239⟩),
  (14923, ⟨892097,1223686,925226,1205137⟩),
  (16831, ⟨452250,1952396,757395,1922021⟩),
  (22447, ⟨516281,1975249,965221,1907909⟩)]

set_option maxRecDepth 20000 in
theorem certs_cert : ∀ e ∈ certs, Cert e.1 e.2 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem certs_trial :
    ∀ e ∈ certs, 1 < e.1 ∧ e.1 < 400*400 ∧
      ∀ d, d < 400 → 1 < d → d*d ≤ e.1 → ¬ d ∣ e.1 := by decide +kernel

theorem certs_prime : ∀ e ∈ certs, Prime e.1 := fun e he =>
  prime_of_small (certs_trial e he).1 (certs_trial e he).2.1 (certs_trial e he).2.2

set_option maxRecDepth 20000 in
private theorem certs_small : ∀ e ∈ certs, e.2.b < e.1*e.1 := by decide +kernel

/-- The cost table: a certified escape height when one is known, `p^2` otherwise. -/
def lookup : List (Nat × Quad) → Nat → Nat
  | [], p => p*p
  | e :: L, p => if e.1 = p then e.2.b else lookup L p

def esc (p : Nat) : Nat := lookup certs p

theorem lookup_valid {L : List (Nat × Quad)} (hc : ∀ e ∈ L, Cert e.1 e.2) (p : Nat) :
    Valid p (lookup L p) := by
  induction L with
  | nil => exact Or.inl (Nat.le_refl _)
  | cons e L ih =>
    by_cases h : e.1 = p
    · rw [lookup, ite_eq_left h]
      have v := valid_of_cert (hc e (.head _))
      rw [h] at v
      exact v
    · rw [lookup, ite_eq_right h]
      exact ih fun f hf => hc f (.tail _ hf)

theorem lookup_le {L : List (Nat × Quad)} (hc : ∀ e ∈ L, e.2.b < e.1*e.1) (p : Nat) :
    lookup L p ≤ p*p := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons e L ih =>
    by_cases h : e.1 = p
    · rw [lookup, ite_eq_left h]
      have := hc e (.head _)
      rw [h] at this
      omega
    · rw [lookup, ite_eq_right h]
      exact ih fun f hf => hc f (.tail _ hf)

/-- Every prime is valid at its tabulated cost. -/
theorem esc_valid (p : Nat) : Valid p (esc p) := lookup_valid certs_cert p

theorem esc_le (p : Nat) : esc p ≤ p*p := lookup_le certs_small p

/-- The certified budget never exceeds the plain roughness budget, and it is
strictly smaller already at `13`. -/
theorem budget_esc_le {L : List Nat} : budget esc L ≤ budget (fun p => p*p) L :=
  budget_mono fun q _ => esc_le q

theorem esc_thirteen : esc 13 = 39 := by decide

/-- Lean form of the test counted by `scripts/r137_count.cpp`: a product of
primes whose accumulated certified budget fits in `N` has **no** child
divisor, so the whole R53 ledger weight at that multiplier is charged. -/
theorem outside_escape {L : List Nat} (pr : ∀ p ∈ L, Prime p)
    (ran : 0 < L.prod ∧ L.prod ≤ N) (le : budget esc L ≤ N) : L.prod ∈ outside N :=
  outside_of_budget (fun p hp => ⟨pr p hp, esc_valid p⟩) ran le

/-- The accumulated budget is only *sufficient* for an arbitrary ordering,
and its strength does depend on the order: for `d = 6` the decreasing list
gives the exact threshold `12`, the increasing one the weaker `18`. -/
theorem budget_order :
    budget (fun p => p*p) [3,2] = 12 ∧ budget (fun p => p*p) [2,3] = 18 := by decide

/-- Concrete strictness: `13` itself is already excluded from height `39`
on, while roughness alone excludes it only from `169` on. -/
theorem thirteen_outside (h : 39 ≤ N) : (13:Nat) ∈ outside N := by
  have b : budget esc [13] = 39 := by decide
  have p : ([13] : List Nat).prod = 13 := by decide
  have := outside_escape (L := [13]) (N := N)
    (fun q hq => by
      have : q = 13 := by simpa using hq
      subst this
      exact certs_prime (13, ⟨17,39,26,36⟩) (.head _))
    (by rw [p]; omega) (by rw [b]; omega)
  rwa [p] at this

end Erdos1206.PrefixTree.PrimeEscape
