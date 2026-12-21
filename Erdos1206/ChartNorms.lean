import Erdos1206.ChartProducts

/-!
Round 30 (Claude). Chart identities behind Astra_15 (55), (61) and (63)
in the normalized six variables of `ChartProducts.Eqn` (`a,b,c` are the
three `g`, `u,v,w` the three `u = H/g`). On chart `a` write
`P = u+bc = 2p`, `Q = u-bc = 2q`, `X = bv+cw = 2x`, `Y = bv-cw = ±2y`.
All identities are over `Int`, hold for every solution of the normalized
surface equation, and use no primality or coprimality.

* `Eqn.norm_plus`, `Eqn.norm_minus`, `Eqn.norms_F`:
  `4pF = 3x²+q²g²`, `4qF = 3y²+p²g²` (used in the proof of (61)).
* `Eqn.conic`: the chart conic `3qx² = 3py² + Cz²`, `C = p³-q³`.
* `Eqn.rotation_norm`: `B² + 3(Cz)² = pq A²` for either sign (§1).
* `orient_plus`, `orient_minus`: `A = 6 g_j M_l` in both orientations
  (first line of (63)).
* `Eqn.orient_product`: `(px+qy)(px-qy) = 4CF/3` (remark after (64)).
-/
namespace Erdos1206.ChartProducts

variable {a b c u v w : Nat}

theorem Eqn.int (h : Eqn a b c u v w) :
    3*((a:Int)^2*u^2+(b:Int)^2*v^2+(c:Int)^2*w^2)+((a:Int)*b*c)^2 = 6*u*v*w := by
  unfold Eqn at h
  exact_mod_cast h

/-- The truncated Lean `F` agrees with the integer `3vw - a²u`. -/
theorem Eqn.F_cast (h : Eqn a b c u v w) (hu : 0 < u) :
    (F a u v w : Int) = 3*(v:Int)*w - (a:Int)^2*u := by
  have h1 := h.restore hu
  have : ((F a u v w + a^2*u : Nat) : Int) = ((3*v*w : Nat) : Int) := by rw [h1]
  rw [Int.natCast_add] at this
  have e2 : ((a^2*u : Nat) : Int) = (a:Int)^2*u := by norm_cast
  have e3 : ((3*v*w : Nat) : Int) = 3*(v:Int)*w := by norm_cast
  rw [e2,e3] at this
  omega

/-- `4 p F = 3 x² + q² g²` on chart `a` (scaled by 16). -/
theorem Eqn.norm_plus (h : Eqn a b c u v w) :
    2*((u:Int)+b*c)*(3*(v:Int)*w-(a:Int)^2*u) =
      3*((b:Int)*v+(c:Int)*w)^2+((u:Int)-b*c)^2*(a:Int)^2 := by
  have hE := h.int
  grind

/-- `4 q F = 3 y² + p² g²` on chart `a` (scaled by 16). -/
theorem Eqn.norm_minus (h : Eqn a b c u v w) :
    2*((u:Int)-b*c)*(3*(v:Int)*w-(a:Int)^2*u) =
      3*((b:Int)*v-(c:Int)*w)^2+((u:Int)+b*c)^2*(a:Int)^2 := by
  have hE := h.int
  grind

theorem Eqn.norms_F (h : Eqn a b c u v w) (hu : 0 < u) :
    2*((u:Int)+b*c)*(F a u v w) = 3*((b:Int)*v+(c:Int)*w)^2+((u:Int)-b*c)^2*(a:Int)^2 ∧
    2*((u:Int)-b*c)*(F a u v w) = 3*((b:Int)*v-(c:Int)*w)^2+((u:Int)+b*c)^2*(a:Int)^2 := by
  rw [h.F_cast hu]
  exact ⟨h.norm_plus, h.norm_minus⟩

/-- Chart conic `3 q x² = 3 p y² + (p³-q³) z²` (scaled by 8). -/
theorem Eqn.conic (h : Eqn a b c u v w) :
    3*((u:Int)-b*c)*((b:Int)*v+(c:Int)*w)^2 =
      3*((u:Int)+b*c)*((b:Int)*v-(c:Int)*w)^2
        + (((u:Int)+b*c)^3-((u:Int)-b*c)^3)*(a:Int)^2 := by
  have hE := h.int
  grind

/-- Norm of the inverse rotation for a sign `ε = ±1`. With `A' = PX+εQY`,
`B' = Q²X+εP²Y`, `C' = (P³-Q³)a` this is `3B'² + C'² = 3PQ A'²`, i.e.
`B² + 3(Cz)² = pq A²` after `A = 3A'/4`, `B = 3B'/8`, `Cz = C'/8`. -/
theorem Eqn.rotation_norm (h : Eqn a b c u v w) (ε : Int) (hε : ε^2 = 1) :
    3*(((u:Int)-b*c)^2*((b:Int)*v+c*w)+ε*((u:Int)+b*c)^2*((b:Int)*v-c*w))^2
      + ((((u:Int)+b*c)^3-((u:Int)-b*c)^3)*a)^2
      = 3*((u:Int)+b*c)*((u:Int)-b*c)
          *(((u:Int)+b*c)*((b:Int)*v+c*w)+ε*((u:Int)-b*c)*((b:Int)*v-c*w))^2 := by
  have hE := h.int
  grind

/-- Orientation `+`: `PX + QY = 2b·(4 M_c)`, i.e. `A = 6 g_b M_c`. -/
theorem orient_plus :
    ((u:Int)+b*c)*((b:Int)*v+c*w)+((u:Int)-b*c)*((b:Int)*v-c*w)
      = 2*b*(M c w u v : Nat) := by
  unfold M
  have : ((u*v + c^2*w : Nat) : Int) = (u:Int)*v + (c:Int)^2*w := by norm_cast
  rw [this]
  grind

/-- Orientation `-`: `PX - QY = 2c·(4 M_b)`, i.e. `A = 6 g_c M_b`. -/
theorem orient_minus :
    ((u:Int)+b*c)*((b:Int)*v+c*w)-((u:Int)-b*c)*((b:Int)*v-c*w)
      = 2*c*(M b v w u : Nat) := by
  unfold M
  have : ((w*u + b^2*v : Nat) : Int) = (w:Int)*u + (b:Int)^2*v := by norm_cast
  rw [this]
  grind

/-- `(px+qy)(px-qy) = 4CF/3` (scaled): `3(PX+QY)(PX-QY) = 4bc·D·F` with the
Lean (four-times) `D` and `F`. -/
theorem Eqn.orient_product (h : Eqn a b c u v w) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    3*((((u:Int)+b*c)*((b:Int)*v+c*w)+((u:Int)-b*c)*((b:Int)*v-c*w))
      *(((u:Int)+b*c)*((b:Int)*v+c*w)-((u:Int)-b*c)*((b:Int)*v-c*w)))
      = 4*(b:Int)*c*((D b c u * F a u v w : Nat) : Int) := by
  rw [orient_plus, orient_minus, (h.products hu hv hw).2]
  push_cast
  grind

end Erdos1206.ChartProducts
