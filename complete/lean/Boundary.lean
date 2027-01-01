import Lift

/-! Absolute values identify the ratio computed by the boundary proof
with the ratio of the actual masses. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1200000

lemma complex_mass {s Z K : ℂ} {b : ℝ} (hb : 0 < b) (hk : K ≠ 0)
    (eqn : s^2 * conj Z = (b : ℂ)*K) :
    Complex.abs (s^3) * power32 (Complex.abs Z) = power32 b * power32 (Complex.abs K) := by
  obtain ⟨hs,hz⟩ := aux_neq hb hk eqn
  have eq := congrArg Complex.abs eqn
  rw [map_mul, Complex.abs_pow, Complex.abs_conj, map_mul, Complex.abs_of_nonneg hb.le] at eq
  have hp := mul_pos (Complex.abs.pos (pow_ne_zero 3 hs)) (power_pos (Complex.abs.pos hz))
  have hq := mul_pos (power_pos hb) (power_pos (Complex.abs.pos hk))
  have he : (Complex.abs (s^3) * power32 (Complex.abs Z))^2 =
      (power32 b * power32 (Complex.abs K))^2 := by
    rw [mul_pow,mul_pow,power_sq (Complex.abs.pos hz),power_sq hb,power_sq (Complex.abs.pos hk),
      Complex.abs_pow]
    calc
      _ = (Complex.abs s ^2 * Complex.abs Z)^3 := by ring
      _ = _ := by rw [eq,mul_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  · linarith only [h,hp,hq]

namespace Lift
variable (p : Lift)
def ratio := (power32 p.b₁ + power32 p.b₃) / power32 p.b₂

lemma norm₁ : Complex.abs (p.s₁^3) = p.r := by
  rw [p.one,map_neg_eq_map,Complex.abs_of_nonneg p.hr.le]

lemma norm₂ : Complex.abs (p.s₂^3) * (p.frame.D * sin p.a) = 1 := by
  have h : p.frame.D = p.e+p.x := rfl
  unfold a
  rw [h,Complex.sin_arg,p.im₂]
  have h0 := Complex.abs.pos (pow_ne_zero 3 p.nz₂.1)
  rw [Complex.abs_pow] at h0
  have h1 := p.sep
  field_simp
  ring

lemma norm₃ : Complex.abs (p.s₃^3) * (p.frame.D * sin p.b) = 1 := by
  have h : p.frame.D = p.e+p.x := rfl
  unfold b
  rw [h,sin_neg,Complex.sin_arg,p.im₃]
  have h0 := Complex.abs.pos (pow_ne_zero 3 p.nz₃.1)
  rw [Complex.abs_pow] at h0
  have h1 := p.sep
  field_simp
  ring

lemma identify : p.frame.rho = p.ratio := by
  have h1 : p.r * power32 p.frame.n₁ = power32 p.b₁ * power32 (Complex.abs p.K) := by
    rw [← p.norm₁]
    exact complex_mass p.m₁ p.nz p.eq₁
  have h2 : Complex.abs (p.s₂^3) * power32 p.frame.n₂ =
      power32 p.b₂ * power32 (Complex.abs p.K) := complex_mass p.m₂ p.nz p.eq₂
  have h3 : Complex.abs (p.s₃^3) * power32 p.frame.n₃ =
      power32 p.b₃ * power32 (Complex.abs p.K) := complex_mass p.m₃ p.nz p.eq₃
  have hn : 0 < sin p.b := p.frame.sinb
  have hx := power_pos p.frame.ray₂.pos
  have hy := power_pos p.m₂
  have hk := power_pos (Complex.abs.pos p.nz)
  have hd : p.frame.D * (power32 p.frame.n₃ * Complex.abs (p.s₃^3)) =
      power32 p.frame.n₃ / sin p.b := by
    apply (eq_div_iff hn.ne').2
    linear_combination power32 p.frame.n₃ * p.norm₃
  unfold Frame.rho ratio
  change sin p.a * (p.r*p.frame.D*power32 p.frame.n₁ + power32 p.frame.n₃/sin p.b) /
    power32 p.frame.n₂ = _
  rw [← hd]
  apply (div_eq_div_iff hx.ne' hy.ne').2
  apply mul_right_cancel₀ hk.ne'
  calc
    _ = (p.r * power32 p.frame.n₁ + Complex.abs (p.s₃^3) * power32 p.frame.n₃) *
        (p.frame.D * sin p.a) * (power32 p.b₂ * power32 (Complex.abs p.K)) := by ring
    _ = _ := by
      rw [h1,h3,← h2]
      linear_combination (power32 p.b₁ + power32 p.b₃) * power32 (Complex.abs p.K) *
        power32 p.frame.n₂ * p.norm₂

/-- The inequalities use the actual mass ratio and the largest squared side. -/
theorem normalizedBoundary :
    (p.d+p.x)^2 + p.frame.ell2 < (p.e+p.x)^2 ∧
    (p.e-p.d)^2 + p.frame.ell2 < (p.e+p.x)^2 ∧
    p.ratio < 1/8 ∧ p.ratio * (p.e+p.x)^2 < (5/4)*p.frame.H := by
  rw [← p.identify]; exact p.frame.boundary

#print axioms normalizedBoundary
end Lift
end Plummer
