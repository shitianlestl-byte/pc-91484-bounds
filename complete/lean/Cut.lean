import Intrinsic

/-! Analysis of a point on a closed-sector face. A real barycentric
triple is impossible. Conjugation chooses the upper cut, and a swap
then gives a positive imaginary part at the second index. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1200000

lemma edge_arg {z : ℂ} (nz : z ≠ 0) (hz : inSector z) (he : ‖z‖ = 2*z.re) :
    z.arg = π/3 ∨ z.arg = -(π/3) := by
  have h : |z.arg| = π/3 := by
    have hu := abs_le.mpr hz
    apply hu.eq_or_lt.resolve_right
    intro h
    have hc := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg z.arg)
      (show π/3 ≤ π by linarith [pi_pos]) h
    rw [cos_abs,cos_pi_div_three,Complex.cos_arg nz] at hc
    rw [Complex.norm_eq_abs] at he
    linarith only [he,(lt_div_iff (Complex.abs.pos nz)).mp hc]
  exact (abs_eq (show 0 ≤ π/3 by positivity)).mp h

lemma edge_cube {z : ℂ} (nz : z ≠ 0) (ha : z.arg = π/3) :
    ∃ r : ℝ, 0 < r ∧ z^3=-(r:ℂ) := by
  have hr := Complex.abs_mul_cos_arg z
  have hi := Complex.abs_mul_sin_arg z
  rw [ha,cos_pi_div_three] at hr
  rw [ha,sin_pi_div_three] at hi
  refine ⟨Complex.abs z ^3,pow_pos (Complex.abs.pos nz) _,?_⟩
  apply Complex.ext <;> simp only [pow_succ, pow_zero,one_mul,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,← hr,← hi]
  · linear_combination -(3/8:ℝ)*(Complex.abs z)^3*sqrt3sq
  · linear_combination -(1/8:ℝ)*(Complex.abs z)^3*√3*sqrt3sq

lemma same_cut {s z K : ℂ} {m n a b r : ℝ}
    (hs : inSector s) (hz : inSector z) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hn : 0 < n) (h : s^3 = -(r:ℂ))
    (e : s^2*(a:ℂ) = (m:ℂ)*K) (f : z^2*(b:ℂ) = (n:ℂ)*K) : (z^3).re < 0 := by
  let l := n*a/(m*b)
  have lp : 0 < l := by dsimp [l]; positivity
  have he : z^2 = (l:ℂ)*s^2 := by
    dsimp [l]
    push_cast
    rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hm.ne') (Complex.ofReal_ne_zero.mpr hb.ne'))]
    linear_combination (m:ℂ)*f-(n:ℂ)*e
  rw [same_ray lp.le hz hs he,mul_pow,h,← Complex.ofReal_pow,← Complex.ofReal_neg,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_neg_of_pos_of_neg (pow_pos (sqrt_pos_of_pos lp) _) (neg_neg_of_pos hr)

namespace Root
variable {d : Triangle} (q : Root d)
lemma offset {r : ℝ} (hr : 0 < r) (h : q.s^3=-(r:ℂ)) : (q.t^3).im ≠ 0 := by
  intro ht
  have hs : (q.s^3).im = 0 := by rw [h]; simp
  have hu : (q.u^3).im = 0 := by
    have hh := congrArg Complex.im q.sum
    simpa only [Complex.add_im,hs,ht,zero_add,Complex.one_im] using hh
  obtain ⟨a,ha,e⟩ := point_real d.bp d.hp d.cycle.area ht hu
  obtain ⟨b,hb,f⟩ := point_real d.cp d.hp d.cycle.cycle.area hu hs
  obtain ⟨c,hc,g⟩ := point_real d.ap d.hp d.area hs ht
  have e₁ := q.e₁
  have e₂ := q.e₂
  have e₃ := q.e₃
  dsimp only [Triangle.cycle] at e f
  rw [e] at e₁
  rw [f] at e₂
  rw [g] at e₃
  have ht' := same_cut q.ss q.st hr ha hb d.mp d.np h e₁ e₂
  have hu' := same_cut q.ss q.su hr ha hc d.mp d.op h e₁ e₃
  have he := congrArg Complex.re q.sum
  rw [Complex.add_re,Complex.add_re,h,Complex.neg_re,Complex.ofReal_re,Complex.one_re] at he
  linarith

lemma imag_sum {r : ℝ} (h : q.s^3=-(r:ℂ)) : (q.u^3).im = -(q.t^3).im := by
  have he := congrArg Complex.im q.sum
  rw [Complex.add_im,Complex.add_im,h,Complex.neg_im,Complex.ofReal_im,Complex.one_im] at he
  linarith only [he]

end Root
end Plummer.Triangle
