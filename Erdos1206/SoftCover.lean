import Erdos1206.Moment

/-!
A finite weighted cover estimate. Scores w/K lie in [0,1] and E can
carry integer multiplicities. Only the unrestricted endpoint moments
are needed, even though each edge is tested at all four endpoints.
-/
namespace Erdos1206.Moment
open Collisions

def test (E : List Quad) (w : Nat → Nat) :=
  (E.map fun q => w q.a * w q.b * w q.c * w q.d).sum

def missed (A : List Nat) (w : Nat → Nat) (v : Nat) :=
  if v ∈ A then 0 else w v

def mass (E : List Quad) (f : Quad → Nat) (g : Nat → Nat) :=
  (E.map fun q => g (f q)).sum

def incidence (E : List Quad) (g : Nat → Nat) :=
  mass E Quad.a g + mass E Quad.b g + mass E Quad.c g + mass E Quad.d g

private theorem score {a b c d K : Nat} (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) :
    a*b*c*d ≤ K^3*d := by
  apply Nat.mul_le_mul_right
  rw [show K^3 = K*K*K by grind]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

theorem test_le (A V : List Nat) (E : List Quad) {K : Nat}
    (w : Nat → Nat) (hw : ∀ v, w v ≤ K)
    (hits : ∀ q ∈ E, Hits (V.filter (fun v => v ∉ A)) q) :
    test E w ≤ K^3 * incidence E (missed A w) := by
  let g := missed A w
  induction E with
  | nil => simp [test,incidence,mass]
  | cons q E ih =>
    have step : w q.a * w q.b * w q.c * w q.d ≤
        K^3 * (g q.a+g q.b+g q.c+g q.d) := by
      have hh := hits q (.head _)
      simp only [Hits,List.mem_filter,decide_eq_true_eq] at hh
      rcases hh with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
      · have e : g q.a = w q.a := ite_eq_right h
        have := score (d := w q.a) (hw q.b) (hw q.c) (hw q.d)
        rw [e]; grind
      · have e : g q.b = w q.b := ite_eq_right h
        have := score (d := w q.b) (hw q.a) (hw q.c) (hw q.d)
        rw [e]; grind
      · have e : g q.c = w q.c := ite_eq_right h
        have := score (d := w q.c) (hw q.a) (hw q.b) (hw q.d)
        rw [e]; grind
      · have e : g q.d = w q.d := ite_eq_right h
        have := score (d := w q.d) (hw q.a) (hw q.b) (hw q.c)
        rw [e]; grind
    have H := Nat.add_le_add step (ih fun r hr => hits r (List.mem_cons_of_mem _ hr))
    simp only [test,incidence,mass,List.map_cons,List.sum_cons,g] at H ⊢
    grind

private theorem double_count (V : List Nat) (E : List Quad) (f : Quad → Nat) (g : Nat → Nat)
    (hv : V.Nodup) (he : ∀ q ∈ E, f q ∈ V) :
    (V.map (fun v => g v * deg E f v)).sum = mass E f g := by
  have step (q : Quad) (L : List Quad) :
      (V.map (fun v => g v * deg (q::L) f v)).sum =
      (V.map (fun v => g v * deg L f v)).sum + (if f q ∈ V then g (f q) else 0) := by
    clear he
    induction V with
    | nil => simp
    | cons v V ih =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hv
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih hd]
      by_cases h : f q = v
      · have e : deg (q::L) f v = deg L f v + 1 := by simp [deg,h]
        rw [e]; simp [h,hn,Nat.mul_add]; omega
      · have e : deg (q::L) f v = deg L f v := by simp [deg,h]
        simp only [e,List.mem_cons,h,false_or]; omega
  induction E with
  | nil =>
    clear step hv he
    induction V with
    | nil => rfl
    | cons v V ih => simp [deg,mass] at ih ⊢; exact ih
  | cons q E ih =>
    rw [step,ite_eq_left (he q (.head _)),ih (fun r hr => he r (List.mem_cons_of_mem _ hr))]
    simp [mass,Nat.add_comm]

private theorem elementary {w K : Nat} (hw : w ≤ K) (x y d u v : Nat) :
    2*x*y*v*(w*d) + 2*y^2*v*u*d ≤
    2*x*y*u*w + x^2*K^2 + y^2*(v^2*d^2+u^2) := by
  have sq := Int.sq_nonneg ((x : Int)*w - y*((v : Int)*d-u))
  have hh : (x : Int)^2 * w^2 ≤ (x : Int)^2 * K^2 := by
    exact_mod_cast Nat.mul_le_mul_left (x^2) (Nat.pow_le_pow_left hw 2)
  have he : 2*(x : Int)*y*v*(w*(d : Int)) + 2*(y : Int)^2*v*u*d ≤
      2*(x : Int)*y*u*w + (x : Int)^2*K^2 + (y : Int)^2*((v : Int)^2*d^2+(u : Int)^2) := by
    grind
  exact_mod_cast he

private theorem summed {K : Nat} (V : List Nat) (g D : Nat → Nat)
    (hg : ∀ i, g i ≤ K) (x y u v : Nat) :
    2*x*y*v*(V.map (fun i => g i * D i)).sum + 2*y^2*v*u*(V.map D).sum ≤
    2*x*y*u*(V.map g).sum + x^2*K^2*V.length +
    y^2*(v^2*(V.map (fun i => (D i)^2)).sum+u^2*V.length) := by
  induction V with
  | nil => simp
  | cons a V ih =>
    have := Nat.add_le_add (elementary (hg a) x y (D a) u v) ih
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    grind

private theorem optimize {v u S G K M B C : Nat}
    (hh : ∀ x y : Nat, 2*x*y*v*S + 8*y^2*v*u^2 ≤
      8*x*y*u*G + 4*x^2*K^2*v + y^2*(v^2*M+4*u^2*v))
    (flat : B*v*M ≤ (4*B+C)*u^2) :
    B*(v*S-4*u*G)^2 ≤ 4*C*K^2*v^2*u^2 := by
  by_cases hv : 0 < 4*K^2*v
  · rcases Nat.le_total (v*S) (4*u*G) with h|h
    · simp [Nat.sub_eq_zero_of_le h]
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
    rw [hz,Nat.add_sub_cancel_left]
    have h1 := Nat.mul_le_mul_left B (hh z (4*K^2*v))
    have h2 := Nat.mul_le_mul_left ((4*K^2*v)^2*v) flat
    apply Nat.le_of_mul_le_mul_left _ hv
    rw [show 2*z*(4*K^2*v)*v*S = 2*z*(4*K^2*v)*(4*u*G+z) by rw [← hz]; grind] at h1
    clear hh hz h flat
    grind
  · by_cases hv' : v = 0
    · simp [hv']
    have hk : K = 0 := by
      apply Classical.byContradiction
      intro h
      exact hv (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega))
    subst K
    have h1 := hh (v^2*M+4*u^2*v+1) 1
    have h : v*S ≤ 4*u*G := by
      apply Classical.byContradiction
      intro h
      have h2 := Nat.mul_le_mul_left (2*(v^2*M+4*u^2*v+1)) (show 4*u*G+1 ≤ v*S by omega)
      grind
    simp [Nat.sub_eq_zero_of_le h]

/-- Every bounded score has small incidence excess if the unrestricted
second moments are close to minimal. -/
theorem incidence_bound {K B C : Nat} (V : List Nat) (E : List Quad)
    (g : Nat → Nat) (hg : ∀ v, g v ≤ K) (hv : V.Nodup)
    (he : ∀ q ∈ E, q.a ∈ V ∧ q.b ∈ V ∧ q.c ∈ V ∧ q.d ∈ V)
    (flat : B*V.length*total V E ≤ (4*B+C)*E.length^2) :
    B*(V.length*incidence E g-4*E.length*(V.map g).sum)^2 ≤
      4*C*K^2*V.length^2*E.length^2 := by
  apply optimize _ flat
  intro x y
  have step (f : Quad → Nat) (hf : ∀ q ∈ E, f q ∈ V) :
      2*x*y*V.length*mass E f g + 2*y^2*V.length*E.length^2 ≤
      2*x*y*E.length*(V.map g).sum + x^2*K^2*V.length +
      y^2*(V.length^2*squares V E f+E.length^2*V.length) := by
    have ss := summed V g (deg E f) hg x y E.length V.length
    have ones := double_count V E f (fun _ => 1) hv hf
    have e : mass E f (fun _ => 1) = E.length := by
      clear ss ones he hf flat
      induction E <;> simp [mass] at * <;> omega
    rw [e] at ones
    simp only [Nat.one_mul] at ones
    rw [double_count V E f g hv hf,ones] at ss
    unfold squares
    grind
  have a := step Quad.a (fun q h => (he q h).1)
  have b := step Quad.b (fun q h => (he q h).2.1)
  have c := step Quad.c (fun q h => (he q h).2.2.1)
  have d := step Quad.d (fun q h => (he q h).2.2.2)
  unfold incidence total
  grind

end Erdos1206.Moment
