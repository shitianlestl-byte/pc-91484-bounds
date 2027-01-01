import Scale

/-! Trigonometric inequalities bounding the common radius and the two
lighter contributions. All constants are exact. -/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1200000

def phi (w : ℝ) := π - 3*w/2

lemma tripleSin (w : ℝ) :
    sin (phi w) = (1+2*cos w)*sin (w/2) := by
  rw [phi,sin_pi_sub,show 3*w/2=3*(w/2) by ring, sin_three_mul]
  have h : cos w = 1 - 2*sin (w/2)^2 := by
    have hz := cos_two_mul' (w/2)
    rw [show 2*(w/2)=w by ring,cos_sq'] at hz
    linarith
  rw [h]; ring

lemma tripleCos (w : ℝ) :
    cos (phi w) = (1-2*cos w)*cos (w/2) := by
  rw [phi,cos_pi_sub,show 3*w/2=3*(w/2) by ring, cos_three_mul]
  have h := cos_two_mul (w/2)
  rw [show 2*(w/2)=w by ring] at h
  rw [h]; ring

lemma nine_id (w : ℝ) :
    sin (phi w)*sin w - 9*cos (phi w)*cos w = cos (w/2)*(1-4*cos w)^2 := by
  rw [tripleSin,tripleCos]
  have h := cos_two_mul' (w/2)
  rw [show 2*(w/2)=w by ring,cos_sq'] at h
  have s := sin_two_mul (w/2)
  rw [show 2*(w/2)=w by ring] at s
  rw [s,h]; ring

lemma first_id (w : ℝ) :
    3*sin w^4 - 64*cos (phi w)^2*cos w =
      (1+cos w)*(1-5*cos w)^2*(3-5*cos w) := by
  rw [tripleCos, mul_pow,cos_sq (w/2),show 2*(w/2)=w by ring,
    show sin w^4=(sin w^2)^2 by ring,sin_sq]
  ring

namespace Frame
variable (p : Frame)
lemma cosa : 0 < cos p.a :=
  cos_pos_of_mem_Ioo ⟨by linarith [p.ha,pi_pos],p.asmall⟩
lemma cosb : 0 < cos p.b :=
  cos_pos_of_mem_Ioo ⟨by linarith [p.hb,pi_pos],p.bsmall⟩
lemma cosw : 0 < cos p.w :=
  cos_pos_of_mem_Ioo ⟨by linarith [p.wpos,pi_pos],p.wRange.2⟩
lemma sina : 0 < sin p.a := sin_pos_of_pos_of_lt_pi p.ha p.api
lemma sinb : 0 < sin p.b := sin_pos_of_pos_of_lt_pi p.hb p.bpi
lemma sinw : 0 < sin p.w :=
  sin_pos_of_pos_of_lt_pi p.wpos (by linarith [p.wRange.2,pi_pos])
lemma sinv : 0 < sin p.v :=
  sin_pos_of_pos_of_lt_pi p.vpos (by linarith [p.vRange.2,pi_pos])
lemma phi0 : 0 < phi p.w := by unfold phi; linarith [p.wRange.2,pi_pos]
lemma phia : phi p.w < p.a := by unfold phi; linarith [p.wu,p.upos]
lemma nine : ct p.a * ct p.w < 1/9 := by
  have hs := mul_pos (sin_pos_of_pos_of_lt_pi p.phi0 (p.phia.trans p.api)) p.sinw
  have hc := cos_pos_of_mem_Ioo (show p.w/2 ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [p.wpos,pi_pos],by linarith [p.wRange.2,pi_pos]⟩)
  have h := mul_nonneg hc.le (sq_nonneg (1-4*cos p.w))
  apply (mul_lt_mul_of_pos_right (ct_anti p.phi0 p.api p.phia) p.cw).trans_le
  unfold ct
  rw [div_mul_div_comm]
  exact (div_le_iff₀ hs).2 (by linarith only [nine_id p.w,h])

lemma cosNine : cos p.a * ct p.w < 1/9 := by
  have h : cos p.a ≤ ct p.a := by
    exact (le_div_iff₀ p.sina).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left (sin_le_one p.a) p.cosa.le])
  exact (mul_le_mul_of_nonneg_right h p.cw.le).trans_lt p.nine

lemma ellpos : 0 < p.ell2 := div_pos (sub_pos.mpr p.gap) (by linarith [p.hr])
lemma eform : (1+2*p.r)*p.ell2=p.T-p.t := mul_div_cancel₀ _ (by linarith [p.hr])
lemma ellshort : p.ell2 < p.T := by
  nlinarith only [p.eform,p.thick,mul_pos p.hr p.ellpos]
lemma radius : 8/9 < p.H := by
  have h : 2*p.r*p.ell2 < 2*p.d*ct p.w := by
    nlinarith only [p.eform,p.dc,p.thick,p.ellpos,sq_nonneg p.d]
  have hd : p.r*p.d < ct p.a := by
    linarith only [p.hA,mul_pos (show 0<1+p.r by linarith [p.hr]) p.xpos]
  unfold H
  nlinarith only [p.thick,mul_lt_mul_of_pos_left h p.hr,
    mul_lt_mul_of_pos_right hd p.cw,p.nine]

lemma cosbmin : 8/9 < cos p.b := by
  have h : 3*sin p.b < cos p.b := (lt_div_iff p.sinb).mp (p.DlargeE.trans p.bBig)
  nlinarith only [square_lower (by linarith [p.sinb]) h,sin_sq_add_cos_sq p.b,p.cosb]
lemma vmin : 1/2 < sin p.v := by
  rw [← sin_pi_div_six]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) p.vRange.2.le p.vlow
lemma vcmin : 1/2 < cos p.v := by
  rw [← cos_pi_div_three]
  exact cos_lt_cos_of_nonneg_of_le_pi p.vpos.le (by linarith [pi_pos]) p.vsmall

lemma Wupper : cos p.w < 1/2 := by
  rw [← cos_pi_div_three]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [p.wRange.2,pi_pos]) p.whi

lemma cosfirst : 16 * cos p.a^2 * cos p.w < (3/4) * sin p.w^4 := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi p.phi0.le p.api.le p.phia
  have h := mul_lt_mul_of_pos_right (square_lower p.cosa.le hc) p.cosw
  have hz : 0 ≤ (1+cos p.w)*(1-5*cos p.w)^2*(3-5*cos p.w) :=
    mul_nonneg (mul_nonneg (by linarith [p.cosw]) (sq_nonneg _)) (by linarith [p.Wupper])
  linarith only [hz,first_id p.w,h]

lemma cosecond : 8 * (cos p.a * ct p.w)^2 < sin p.v^2 * cos p.v * cos p.b^2 := by
  have hn := square_lower (mul_pos p.cosa p.cw).le p.cosNine
  have hh := square_lower (by norm_num) p.vmin
  have hb := square_lower (by norm_num) p.cosbmin
  have t := mul_lt_mul_of_pos_right hh (show 0 < cos p.v by linarith [p.vcmin])
  have z := mul_lt_mul_of_pos_right hb (show 0 < sin p.v^2*cos p.v from
    mul_pos (sq_pos_of_pos p.sinv) (by linarith [p.vcmin]))
  linarith only [hn,t,z,p.vcmin]

lemma closeSide : (p.d+p.x)^2+p.ell2 < 9 := by
  have hx : p.x < 1 := by
    have h : √(3:ℝ) < 2 := by nlinarith [sqrt3sq]
    nlinarith only [p.xsmall,p.Tthird,
      mul_lt_mul_of_pos_left (show ct p.w^2 < 1/3 by
        have hi := square_lower p.cw.le p.cotWsmall
        rw [inv3sq] at hi; exact hi) sqrt3pos,h]
  have hb : p.d+p.x < 7/3 := by linarith [p.dshort]
  linarith only [square_lower (add_pos p.dpos p.xpos).le hb,p.ellshort,p.Tthird]
lemma farSide : (p.e-p.d)^2+p.ell2 < p.e^2 := by
  have hh : ct p.w < p.e := by nlinarith only [p.cotWsmall,inv3sq,p.DlargeE]
  nlinarith only [p.ellshort,p.dc,mul_lt_mul_of_pos_left hh p.dpos]

end Frame
end Plummer
