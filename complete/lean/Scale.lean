import Frame

/-! From the phase constraints to the bounds on the diameter and scale. -/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 700000

lemma inv3sq : (1/√(3:ℝ))^2 = 1/3 := by rw [div_pow,one_pow,sqrt3sq]

lemma square_lower {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    x^2 < y^2 := by nlinarith

lemma triple_bound {j : ℝ} (hj : 0 < j) (hj' : j < 1) :
    j^2*(1-j)/(√3*(3+j)) < (1:ℝ)/30 := by
  have h : j^2*(1-j) ≤ 4/27 := by
    nlinarith only [mul_nonneg (sq_nonneg (3*j-2)) (show 0 ≤ 3*j+1 by linarith)]
  have sq : (5:ℝ)/3 < √3 := by nlinarith [sqrt3sq,sqrt3pos]
  apply (div_lt_iff (show 0 < √3*(3+j) by positivity)).2
  nlinarith only [h,sq,mul_pos hj sqrt3pos]

lemma ratio_bound {w : ℝ} (hw : π/3 < w) (hww : w < π/2) :
    (ct w)^2 / ct (w-π/3) < (1:ℝ)/30 := by
  have sw := sin_pos_of_pos_of_lt_pi (show 0 < w by linarith [pi_pos])
    (by linarith [pi_pos])
  have cw := ct_pos (show 0 < w by linarith [pi_pos]) hww
  have cw' := ct_anti (by linarith [pi_pos] : 0 < π/3) (show w < π by linarith [pi_pos]) hw
  rw [ct_third] at cw'
  have ct1 : √3 * ct w < 1 := by
    rw [mul_comm]; exact (lt_div_iff sqrt3pos).mp cw'
  have h := triple_bound (mul_pos sqrt3pos cw) ct1
  have f : cos (w-π/3) = (ct w + √3)*sin w/2 := by
    rw [cos_sub,cos_pi_div_three,sin_pi_div_three,← ct_mul sw]; ring
  have g : sin (w-π/3) = (1-√3*ct w)*sin w/2 := by
    rw [sin_sub,cos_pi_div_three,sin_pi_div_three,← ct_mul sw]; ring
  have he : √3*(3+√3 * ct w) = 3*(ct w + √3) := by
    linear_combination ct w * sqrt3sq
  have eq : ct w ^2 / ct (w-π/3) =
      (√3 * ct w)^2 * (1-√3 * ct w) / (√3*(3+√3 * ct w)) := by
    rw [show ct (w-π/3) = cos (w-π/3)/sin (w-π/3) from rfl,f,g,he,mul_pow,sqrt3sq]
    field_simp
    ring
  exact eq.trans_lt h

namespace Frame
variable (p : Frame)

lemma cotWsmall : ct p.w < 1/√3 := by
  rw [← ct_third]
  exact ct_anti (by linarith [pi_pos]) (by linarith [p.wRange.2,pi_pos]) p.whi

lemma Tthird : p.T < 1/3 := by
  have h := square_lower p.cw.le p.cotWsmall
  rw [inv3sq] at h
  exact p.Tmax.trans_lt h

lemma e2 : p.t < p.e^2 := by
  by_contra! he
  have hb := ct_anti p.hb (by linarith [p.vRange.2,pi_pos]) p.bv
  have hbe : p.e < ct p.b := by nlinarith only [he,p.vbound,hb,p.epos,p.cv]
  have hde : p.d < p.e := by
    by_contra! hd
    nlinarith only [p.hB,hbe,p.hr,hd]
  have h := p.ray₂.order_thick p.ray₁ p.dpos hde he p.gap
  linarith [p.wlow,pi_pos]

lemma ewide : √3 * ct p.u < p.e := by
  have hcu := ct_anti p.upos (by linarith [pi_pos]) p.usmall
  rw [ct_six] at hcu
  have first : ct p.u < p.e := by
    by_contra! h
    nlinarith only [p.epos,h,p.ec,p.e2]
  have hs : √(3:ℝ) < 7/4 := by nlinarith [sqrt3sq]
  have h2 : 3 < ct p.u ^ 2 := by nlinarith only [sqrt3pos,sqrt3sq,hcu]
  have h3 : 7/4 * ct p.u < p.e := by
    by_contra! h
    have aux := mul_nonneg (show 0 ≤ 7/4 * ct p.u-p.e by linarith)
      (show 0 ≤ p.e - ct p.u/4 by linarith [p.cu])
    nlinarith only [aux,p.ec,h2,p.gap,p.Tthird]
  exact (mul_lt_mul_of_pos_right hs p.cu).trans h3

lemma DlargeE : 3 < p.e := by
  have hcu := ct_anti p.upos (by linarith [pi_pos]) p.usmall
  rw [ct_six] at hcu
  nlinarith only [sqrt3sq, mul_lt_mul_of_pos_left hcu sqrt3pos,p.ewide]
lemma Dlarge : 3 < p.D := by unfold D; linarith [p.DlargeE,p.xpos]
lemma dshort : p.d < 4/3 := by
  have h : (1:ℝ)/√3 < 2/3 := by nlinarith [inv3sq]
  linarith [p.dsmall,p.cotWsmall]
lemma bBig : p.e < ct p.b := by
  have h : p.d < p.e := by linarith [p.DlargeE,p.dshort]
  nlinarith only [p.hB,mul_lt_mul_of_pos_left h p.hr]
lemma bu : p.b < p.u := by
  apply angle_order p.bpi p.upos
  have h : 1 < √(3:ℝ) := by nlinarith [sqrt3sq,sqrt3pos]
  nlinarith only [p.bBig,p.ewide,mul_lt_mul_of_pos_right h p.cu]
lemma vsmall : p.v < π/3 := by linarith [p.bu,p.wv,p.wlow,p.upos]
lemma va : p.v < p.a := by linarith [p.uv,p.bu,p.upos,p.vpos]
lemma xcot : p.x < ct p.v :=
  p.xA.trans (ct_anti p.vpos p.api p.va)
lemma xct : p.x * ct p.v < ct p.w ^2 := by
  nlinarith only [p.tmax,p.xc,mul_lt_mul_of_pos_left p.xcot p.xpos]
lemma xsmall : p.x < √3 * ct p.w ^2 := by
  have h := ct_anti p.vpos (by linarith [pi_pos]) p.vsmall
  rw [ct_third] at h
  have hx : p.x/√3 < ct p.w ^2 := by
    have hh := (mul_lt_mul_of_pos_left h p.xpos).trans p.xct
    simpa using hh
  rw [mul_comm]; exact (div_lt_iff sqrt3pos).mp hx
lemma xover : p.x < p.e/30 := by
  have lo : 0 < p.w-π/3 := by linarith [p.whi]
  have up : p.w-π/3 < π/2 := by linarith [p.wRange.2,pi_pos]
  have q := (div_lt_iff (ct_pos lo up)).mp (ratio_bound p.whi p.wRange.2)
  have h := ct_anti p.upos (show p.w-π/3 < π by linarith [pi_pos])
    (show p.u < p.w-π/3 by linarith [p.wlow])
  linarith only [p.xsmall,p.ewide,mul_lt_mul_of_pos_left q sqrt3pos,
    mul_lt_mul_of_pos_left h sqrt3pos]

end Frame
end Plummer
