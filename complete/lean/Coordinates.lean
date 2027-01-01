import Boundary
import Dominance

/-! Coordinates after the real similarity that takes the complex point
to (i,0) and orients the line from center 3 to center 2 to the right.
This file derives the component equations (4), (5), including the altitude.
-/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 900000

def dist2 (d y H : ℝ) : ℂ :=
  (Complex.I-(d:ℂ))^2 + (y:ℂ)^2 + (H:ℂ)

lemma dist2_eq (d y H : ℝ) :
    dist2 d y H = conj (zeta d (H+y^2-1)) := by
  apply Complex.ext <;> simp [dist2,zeta,pow_two] <;> ring

structure Normalized where
  d : ℝ
  e : ℝ
  x : ℝ
  y : ℝ
  l : ℝ
  H : ℝ
  r : ℝ
  s₁ : ℂ
  s₂ : ℂ
  s₃ : ℂ
  K : ℂ
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ
  hr : 0 < r
  sep : 0 < e + x
  altitude : l ≠ 0
  soft : 0 < H
  one : s₁^3 = -(r : ℂ)
  bound : s₁.arg = π/3
  sec₂ : inSector s₂
  sec₃ : inSector s₃
  total : s₁^3 + s₂^3 + s₃^3 = 1
  hor : s₁^3 * d + s₂^3 * e - s₃^3 * x = Complex.I
  vert : s₁^3 * ((y:ℂ)+l) + s₂^3 * y + s₃^3 * y = 0
  nz : K ≠ 0
  m₁ : 0 < b₁
  m₂ : 0 < b₂
  m₃ : 0 < b₃
  eq₁ : s₁^2 * dist2 d (y+l) H = (b₁ : ℂ)*K
  eq₂ : s₂^2 * dist2 e y H = (b₂ : ℂ)*K
  eq₃ : s₃^2 * dist2 (-x) y H = (b₃ : ℂ)*K

namespace Normalized
variable (p : Normalized)

lemma altitudeEq : p.y = p.r*p.l := by
  have hh : (p.y:ℂ) = (p.r:ℂ)*p.l := by
    linear_combination p.vert - (p.y:ℂ)*p.total - (p.l:ℂ)*p.one
  exact_mod_cast hh

lemma two : (p.s₂^3)*((p.e:ℂ)+p.x) =
    (p.r:ℂ)*p.d+(1+p.r:ℂ)*p.x+Complex.I := by
  linear_combination p.hor + (p.x:ℂ)*p.total - ((p.x:ℂ)+p.d)*p.one

lemma three : (p.s₃^3)*((p.e:ℂ)+p.x) =
    (1+p.r:ℂ)*p.e-(p.r:ℂ)*p.d-Complex.I := by
  linear_combination -p.hor + (p.e:ℂ)*p.total + ((p.d:ℂ)-p.e)*p.one

def lift : Lift where
  r := p.r
  d := p.d
  e := p.e
  x := p.x
  t := p.H+p.y^2-1
  T := p.H+(p.y+p.l)^2-1
  s₁ := p.s₁
  s₂ := p.s₂
  s₃ := p.s₃
  K := p.K
  b₁ := p.b₁
  b₂ := p.b₂
  b₃ := p.b₃
  hr := p.hr
  sep := p.sep
  gap := by
    rw [p.altitudeEq]
    have hz : 0 < p.l^2 := sq_pos_of_ne_zero p.altitude
    linarith only [hz,mul_pos p.hr hz]
  one := p.one
  bound := p.bound
  sec₂ := p.sec₂
  sec₃ := p.sec₃
  im₂ := by
    apply (eq_div_iff p.sep.ne').2
    simpa using congrArg Complex.im p.two
  im₃ := by
    rw [← neg_div]
    apply (eq_div_iff p.sep.ne').2
    simpa using congrArg Complex.im p.three
  re₂ := by
    apply (eq_div_iff p.sep.ne').2
    simpa using congrArg Complex.re p.two
  re₃ := by
    apply (eq_div_iff p.sep.ne').2
    simpa using congrArg Complex.re p.three
  nz := p.nz
  m₁ := p.m₁
  m₂ := p.m₂
  m₃ := p.m₃
  eq₁ := by rw [← dist2_eq]; exact p.eq₁
  eq₂ := by rw [← dist2_eq]; exact p.eq₂
  eq₃ := by rw [← dist2_eq]; exact p.eq₃

lemma height : p.lift.frame.ell2 = p.l^2 := by
  change ((p.H+(p.y+p.l)^2-1)-(p.H+p.y^2-1))/(1+2*p.r) = p.l^2
  apply (div_eq_iff (show 1+2*p.r ≠ 0 by linarith [p.hr])).2
  rw [p.altitudeEq]; ring

lemma radius : p.lift.frame.H = p.H := by
  unfold Frame.H
  rw [p.height]
  change 1+(p.H+p.y^2-1)-p.r^2*p.l^2 = p.H
  rw [p.altitudeEq]; ring

def ratio := (power32 p.b₁+power32 p.b₃)/power32 p.b₂

theorem boundary :
    (p.d+p.x)^2 + p.l^2 < (p.e+p.x)^2 ∧
    (p.e-p.d)^2 + p.l^2 < (p.e+p.x)^2 ∧
    p.ratio < 1/8 ∧ p.ratio * (p.e+p.x)^2 < (5/4)*p.H := by
  have h := p.lift.normalizedBoundary
  rw [p.height,p.radius] at h
  exact h

/-- For a later squared radius h' ≥ H, scale lengths by its square root
and divide masses by the mass of center 2. D bounds the distances to
center 2, as follows from the convex-hull property. -/
theorem unique_later {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h' D : ℝ} (later : p.H ≤ h') (diam : D^2*h' = (p.e+p.x)^2)
    {a b u v : E} (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D)
    (eu : equilibrium a b (power32 p.b₁/power32 p.b₂)
      (power32 p.b₃/power32 p.b₂) u)
    (ev : equilibrium a b (power32 p.b₁/power32 p.b₂)
      (power32 p.b₃/power32 p.b₂) v) : u = v := by
  have hp := power_pos p.m₂
  have hm := div_pos (power_pos p.m₁) hp
  have hn := div_pos (power_pos p.m₃) hp
  have huq := p.boundary.2.2
  apply dominant hm.le hn.le _ _ hu hv eu ev
  · rw [← add_div]; exact huq.1
  · rw [← add_div]
    apply lt_of_mul_lt_mul_right _ (p.soft.trans_le later).le
    rw [mul_assoc,diam]
    exact huq.2.trans_le (mul_le_mul_of_nonneg_left later (by norm_num))

#print axioms boundary
#print axioms unique_later
end Normalized
end Plummer
