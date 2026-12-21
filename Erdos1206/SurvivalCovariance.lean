import Std

/-! A lower bound on covariance for monotone events in a finite
product. Each coordinate has a list of possible credits. Repetitions
represent rational probabilities. The formula uses two independent
copies, so no division or nonempty hypothesis is needed. -/
namespace Erdos1206.PrefixTree.SurvivalCovariance

variable {α β : Type}

private def total : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::l, f => f a + total l f

private theorem plus (L : List α) (f g : α → Rat) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp [total,Rat.zero_add]
  | cons a l ih => simp only [total,ih]; grind

private theorem mono {L : List α} {f g : α → Rat}
    (h : ∀ i ∈ L, f i ≤ g i) : total L f ≤ total L g := by
  induction L with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have := ih (fun i hi => h i (.tail _ hi))
    have := h a (.head _)
    simp only [total]
    grind

private theorem flip (L : List α) (M : List β) (f : α → β → Rat) :
    total L (fun x => total M (f x)) = total M (fun y => total L fun x => f x y) := by
  induction L with
  | nil =>
    simp only [total]
    symm
    induction M <;> simp_all [total,Rat.zero_add]
  | cons a l ih => simp only [total,plus,ih]

private theorem blocks (L : List α) (G : α → List β) (f : β → Rat) :
    total (L.flatMap G) f = total L (fun a => total (G a) f) := by
  have app (X Y : List β) : total (X++Y) f = total X f + total Y f := by
    induction X <;> simp_all [total,Rat.add_assoc,Rat.zero_add]
  induction L <;> simp_all [total]

private theorem mapped (L : List α) (G : α → β) (f : β → Rat) :
    total (L.map G) f = total L (fun x => f (G x)) := by
  induction L <;> simp_all [total]

def pair (L : List α) (f : α → α → Rat) :=
  total L (fun x => total L (f x))

private theorem pair_plus (L : List α) (f g : α → α → Rat) :
    pair L (fun x y => f x y + g x y) = pair L f + pair L g := by
  simp only [pair,plus]

private theorem pair_mono {L : List α} {f g : α → α → Rat}
    (h : ∀ x y, f x y ≤ g x y) : pair L f ≤ pair L g :=
  mono fun x _ => mono fun y _ => h x y

private theorem symm_sum (L : List α) (f : α → α → Rat)
    (h : ∀ a ∈ L, ∀ b ∈ L, 0 ≤ f a b + f b a) : 0 ≤ pair L f := by
  have zero : pair L (fun _ _ => 0) = 0 := by
    have z : total L (fun _ => 0) = 0 := by induction L <;> simp_all [total,Rat.zero_add]
    simp only [pair,z]
  have ge : pair L (fun _ _ => 0) ≤ pair L (fun a b => f a b + f b a) :=
    mono fun a ha => mono fun b hb => h a ha b hb
  rw [zero,pair_plus] at ge
  have e : pair L f = pair L (fun a b => f b a) := flip L L f
  rw [← e] at ge
  grind

def samples : List (List Rat) → List (List Rat)
  | [] => [[]]
  | L::Ls => L.flatMap (fun x => (samples Ls).map (x::·))

def Increasing (f : List Rat → Bool) :=
  ∀ (u v : List Rat) (a b : Rat), a ≤ b → f (u ++ a::v) = true → f (u ++ b::v) = true

def Spaced (t : Rat) (L : List Rat) :=
  ∀ a ∈ L, ∀ b ∈ L, a < b → a+t ≤ b

private def bit (u : Bool) : Rat := if u then 1 else 0
private def fee (t : Rat) (u v : Bool) : Rat := if u = v then 0 else t

/-- Subtract t for each pair on which the event changes. -/
def balance (t : Rat) (f : List Rat → Bool) (x y : List Rat) :=
  (x.sum-y.sum) * (bit (f x)-bit (f y)) - fee t (f x) (f y)

private theorem edge {a b t : Rat} {L : List Rat} (sp : Spaced t L)
    (ha : a ∈ L) (hb : b ∈ L) {f : List Rat → Bool} (inc : Increasing f) (p : List Rat) :
    fee t (f (a::p)) (f (b::p)) ≤ (a-b)*(bit (f (a::p))-bit (f (b::p))) := by
  have h : a ≤ b → f (a::p) = true → f (b::p) = true := inc [] p a b
  have j : b ≤ a → f (b::p) = true → f (a::p) = true := inc [] p b a
  have := sp a ha b hb
  have := sp b hb a ha
  cases h1 : f (a::p) <;> cases h2 : f (b::p) <;>
    simp [bit,fee] <;> grind

private theorem square (t : Rat) (ht : 0 ≤ t) (u v w z : Bool) :
    fee t u z + fee t w v ≤ fee t u w + fee t v z + fee t u v + fee t w z := by
  cases u <;> cases v <;> cases w <;> cases z <;> simp [fee] <;> grind

private theorem corners {a b t : Rat} {L : List Rat} (sp : Spaced t L)
    (ha : a ∈ L) (hb : b ∈ L) {f : List Rat → Bool} (inc : Increasing f)
    (ht : 0 ≤ t) (p q : List Rat) :
    balance t (fun x => f (a::x)) p q + balance t (fun x => f (b::x)) p q ≤
      balance t f (a::p) (b::q) + balance t f (b::p) (a::q) := by
  have := square t ht (f (a::p)) (f (a::q)) (f (b::p)) (f (b::q))
  have := edge sp ha hb inc p
  have := edge sp ha hb inc q
  simp only [balance,List.sum_cons]
  grind

/-- Twice the unnormalized covariance of the sum of the credits with
the event is at least t times the number of ordered pairs separated
by the event. In probability notation, Cov(B,I) ≥ t Pr(I)(1-Pr(I)). -/
theorem covariance {t : Rat} (ht : 0 ≤ t) (Ls : List (List Rat))
    (dist : ∀ L ∈ Ls, Spaced t L) {f : List Rat → Bool} (inc : Increasing f) :
    0 ≤ pair (samples Ls) (balance t f) := by
  induction Ls generalizing f with
  | nil => simp [pair,samples,total,balance,fee]; grind
  | cons L Ls ih =>
    let S := samples Ls
    let C := fun a b => pair S (fun p q => balance t f (a::p) (b::q))
    have h : pair (samples (L::Ls)) (balance t f) = pair L C := by
      simp only [pair,samples,blocks,mapped,C,S]
      congr 1
      funext a
      exact flip (samples Ls) L (fun p b => total (samples Ls) (fun q => balance t f (a::p) (b::q)))
    rw [h]
    apply symm_sum
    intro a ha b hb
    have sub (x : Rat) : 0 ≤ pair S (balance t fun p => f (x::p)) := by
      apply ih (fun M hm => dist M (.tail _ hm))
      exact fun u v i j => inc (x::u) v i j
    have step := pair_mono (L := S)
      (corners (dist L (.head _)) ha hb inc ht)
    rw [pair_plus,pair_plus] at step
    unfold C
    have := sub a
    have := sub b
    grind

end Erdos1206.PrefixTree.SurvivalCovariance
