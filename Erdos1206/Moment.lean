import Erdos1206.Collisions

/-!
Second moments with repeated edges (equivalently, integral weights).
A coefficient of one on a single endpoint moment corresponds to a
uniform endpoint distribution. A set of omitted vertices must cover
every edge, so four nearly uniform marginals force a loss close to 1/4.
-/
namespace Erdos1206.Moment
open Collisions

def deg (E : List Quad) (f : Quad → Nat) (v : Nat) :=
  (E.filter fun q => f q == v).length

def squares (V : List Nat) (E : List Quad) (f : Quad → Nat) :=
  (V.map (fun v => (deg E f v)^2)).sum

def total (V : List Nat) (E : List Quad) :=
  squares V E Quad.a + squares V E Quad.b + squares V E Quad.c + squares V E Quad.d

def Hits (M : List Nat) (q : Quad) := q.a ∈ M ∨ q.b ∈ M ∨ q.c ∈ M ∨ q.d ∈ M

private theorem cauchy (l : List Nat) :
    l.sum^2 ≤ l.length * (l.map (· ^ 2)).sum := by
  have aux (a b : Nat) :
      2*a*b*l.sum ≤ a^2*l.length + b^2*(l.map (· ^ 2)).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have h : 2*a*b*x ≤ a^2+b^2*x^2 := by
        rcases Nat.le_total a (b*x) with h|h
        · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
          rw [show 2*a*b*x = 2*a*(b*x) by grind,← Nat.mul_pow,e]
          grind
        · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
          rw [e]
          grind
      simp only [List.sum_cons,List.length_cons,List.map_cons]
      grind
  by_cases h : 0 < l.length
  · have := aux l.sum l.length
    apply Nat.le_of_mul_le_mul_left _ h
    grind
  · have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hl]

private def row (M : List Nat) (E : List Quad) (f : Quad → Nat) :=
  M.map (deg E f)

private theorem add_row (M : List Nat) (E : List Quad) (q : Quad) (f : Quad → Nat) :
    (row M E f).sum + (if f q ∈ M then 1 else 0) ≤ (row M (q::E) f).sum := by
  induction M with
  | nil => simp [row]
  | cons v M ih =>
    have step (s : List Quad) : row (v::M) s f = deg s f v :: row M s f := rfl
    rw [step,step,List.sum_cons,List.sum_cons]
    by_cases h : f q = v
    · have eq : deg (q::E) f v = deg E f v + 1 := by simp [deg,h]
      rw [eq,ite_eq_left (List.mem_cons.mpr (Or.inl h))]
      split at ih <;> omega
    · have eq : deg (q::E) f v = deg E f v := by simp [deg,h]
      simp only [eq,List.mem_cons,h,false_or]
      omega

private def rows (M : List Nat) (E : List Quad) :=
  row M E Quad.a ++ row M E Quad.b ++ row M E Quad.c ++ row M E Quad.d

private theorem many (M : List Nat) (E : List Quad) (hits : ∀ q ∈ E, Hits M q) :
    E.length ≤ (rows M E).sum := by
  unfold rows
  induction E with
  | nil => simp
  | cons q E ih =>
    have h := ih (fun x hx => hits x (List.mem_cons_of_mem _ hx))
    have step : 1 ≤ (if q.a ∈ M then 1 else 0) + (if q.b ∈ M then 1 else 0) +
        (if q.c ∈ M then 1 else 0) + (if q.d ∈ M then 1 else 0) := by
      rcases hits q (.head _) with he|he|he|he <;> rw [ite_eq_left he] <;> omega
    have := add_row M E q Quad.a
    have := add_row M E q Quad.b
    have := add_row M E q Quad.c
    have := add_row M E q Quad.d
    simp only [List.length_cons,List.sum_append] at h ⊢
    omega

private theorem larger (V : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    ((V.filter p).map f).sum ≤ (V.map f).sum := by
  induction V with
  | nil => simp
  | cons v V ih =>
    cases h : p v <;> simp [h] <;> omega

/-- Finite incidence bound with the sharp factor four, also for
lists of edges with multiplicities. -/
theorem cover (V : List Nat) (E : List Quad) (p : Nat → Bool)
    (hits : ∀ q ∈ E, Hits (V.filter p) q) :
    E.length^2 ≤ 4*(V.filter p).length * total V E := by
  let M := V.filter p
  have len : (rows M E).length = 4*M.length := by simp [rows,row]; omega
  have he : ((rows M E).map (· ^ 2)).sum = total M E := by
    simp [rows,row,total,squares,List.map_map,Function.comp_def,Nat.add_assoc]
  have h := Nat.le_trans (Nat.pow_le_pow_left (many M E hits) 2) (cauchy (rows M E))
  rw [len,he] at h
  have mono (f : Quad → Nat) : squares M E f ≤ squares V E f :=
    larger V p (fun v => (deg E f v)^2)
  exact Nat.le_trans h (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (mono _) (mono _)) (mono _)) (mono _)))


private theorem partition (V : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    ((V.filter p).map f).sum + ((V.filter fun v => !(p v)).map f).sum = (V.map f).sum := by
  induction V with
  | nil => simp
  | cons a V ih =>
    cases h : p a <;> simp [h] <;> omega

private theorem full (V : List Nat) (E : List Quad) (f : Quad → Nat)
    (hv : V.Nodup) (he : ∀ q ∈ E, f q ∈ V) :
    (row V E f).sum = E.length := by
  have step (q : Quad) (l : List Quad) :
      (row V (q::l) f).sum = (row V l f).sum + (if f q ∈ V then 1 else 0) := by
    clear he
    induction V with
    | nil => simp [row]
    | cons v V ih =>
      have eq (s : List Quad) : row (v::V) s f = deg s f v :: row V s f := rfl
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hv
      rw [eq,eq,List.sum_cons,List.sum_cons,ih hd]
      by_cases h : f q = v
      · have e : deg (q::l) f v = deg l f v + 1 := by simp [deg,h]
        rw [e]
        simp [h,hn]; omega
      · have e : deg (q::l) f v = deg l f v := by simp [deg,h]
        simp only [e,List.mem_cons,h,false_or]; omega
  induction E with
  | nil =>
    clear he step hv
    induction V with
    | nil => rfl
    | cons v V ih => simp [row,deg] at ih ⊢; exact ih
  | cons q E ih =>
    rw [step,ite_eq_left (he q (.head _)),ih (fun x hx => he x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem estimate (V : List Nat) (E : List Quad) :
    (rows V E).sum^2 ≤ 4*V.length*total V E := by
  have len : (rows V E).length = 4*V.length := by simp [rows,row]; omega
  have he : ((rows V E).map (· ^ 2)).sum = total V E := by
    simp [rows,row,total,squares,List.map_map,Function.comp_def,Nat.add_assoc]
  rw [← len,← he]
  exact cauchy _

private theorem sharpen {e m n i j s t : Nat} (h : e ≤ i) (hij : i+j = 4*e)
    (hm : 3*m ≤ n) (hi : i^2 ≤ 4*m*s) (hj : j^2 ≤ 4*n*t) :
    e^2*(n+9*m) ≤ 4*m*n*(s+t) := by
  have aux : e^2*(n+9*m) ≤ n*i^2+m*j^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hm
    have he : j+d = 3*e := by omega
    have ha : j^2 + 6*e*d = 9*e^2 + d^2 := by
      have := congrArg (· ^ 2) he
      grind
    have eq : (3*m+u)*(e+d)^2+m*j^2 =
        e^2*(3*m+u+9*m) + (2*u*e*d + (4*m+u)*d^2) := by grind
    rw [eq]
    exact Nat.le_add_right _ _
  refine Nat.le_trans aux (Nat.le_trans
    (Nat.add_le_add (Nat.mul_le_mul_left n hi) (Nat.mul_le_mul_left m hj)) ?_)
  grind

/-- Sharp form when the omitted set is at most one quarter of V.
At equality in the uniform endpoint bound V * total ≤ 4 * E²
this forces (V - 4 * omitted)² = 0 for nonempty E. -/
theorem sharp (V : List Nat) (E : List Quad) (p : Nat → Bool)
    (hv : V.Nodup) (he : ∀ q ∈ E, q.a ∈ V ∧ q.b ∈ V ∧ q.c ∈ V ∧ q.d ∈ V)
    (hits : ∀ q ∈ E, Hits (V.filter p) q)
    (small : 4*(V.filter p).length ≤ V.length) :
    E.length^2*(V.length+8*(V.filter p).length) ≤
      4*(V.filter p).length*(V.length-(V.filter p).length)*total V E := by
  let M := V.filter p
  let U := V.filter fun x => !(p x)
  have size : M.length + U.length = V.length := by
    unfold M U
    clear hv he hits small
    induction V with
    | nil => rfl
    | cons a V ih => cases h : p a <;> simp [h] <;> omega
  have f (g : Quad → Nat) (h : ∀ q ∈ E, g q ∈ V) :
      (row M E g).sum + (row U E g).sum = E.length :=
    (partition V p (deg E g)).trans (full V E g hv h)
  have mass : (rows M E).sum+(rows U E).sum = 4*E.length := by
    have := f Quad.a (fun q h => (he q h).1)
    have := f Quad.b (fun q h => (he q h).2.1)
    have := f Quad.c (fun q h => (he q h).2.2.1)
    have := f Quad.d (fun q h => (he q h).2.2.2)
    simp only [rows,List.sum_append]
    omega
  have add : total M E+total U E = total V E := by
    have z (g : Quad → Nat) : squares M E g + squares U E g = squares V E g :=
      partition V p (fun v => (deg E g v)^2)
    have := z Quad.a
    have := z Quad.b
    have := z Quad.c
    have := z Quad.d
    unfold total
    omega
  change 4*M.length ≤ V.length at small
  have key := sharpen (many M E hits) mass (show 3*M.length ≤ U.length by omega)
    (estimate M E) (estimate U E)
  rw [add,show U.length+9*M.length = V.length+8*M.length by omega,
      show U.length = V.length-M.length by omega] at key
  exact key


/-- Relative error δ in the sum of endpoint squares gives an
explicit density loss. B * (V - 4m)₊² ≤ C * V² for δ = C/(4B). -/
theorem deviation (V : List Nat) (E : List Quad) (p : Nat → Bool)
    (hv : V.Nodup) (he : ∀ q ∈ E, q.a ∈ V ∧ q.b ∈ V ∧ q.c ∈ V ∧ q.d ∈ V)
    (hits : ∀ q ∈ E, Hits (V.filter p) q) (pos : 0 < E.length)
    {B C : Nat} (flat : B*V.length*total V E ≤ (4*B+C)*E.length^2) :
    B*(V.length-4*(V.filter p).length)^2 ≤ C*V.length^2 := by
  by_cases small : 4*(V.filter p).length ≤ V.length
  · have key := sharp V E p hv he hits small
    generalize (V.filter p).length = m at key small ⊢
    generalize V.length = v at key small flat ⊢
    generalize total V E = s at key flat
    generalize E.length = e at key pos flat
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le small
    rw [Nat.add_sub_cancel_left]
    rw [show 4*m+k-m = 3*m+k by omega] at key
    have low := Nat.mul_le_mul_left (B*(4*m+k)) key
    have high := Nat.mul_le_mul_left (4*m*(3*m+k)) flat
    have aux := Nat.mul_le_mul_left (C*e^2) (show 4*m*(3*m+k) ≤ (4*m+k)^2 by grind)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) pos)
    clear key flat
    grind
  · rw [Nat.sub_eq_zero_of_le (by omega : V.length ≤ 4*(V.filter p).length)]
    simp

end Erdos1206.Moment
