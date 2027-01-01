import Estimates

/-! Normalized angular data imply the dominant-mass conditions of Lemma 1. -/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 900000

def power32 (x : ℝ) : ℝ := x * √x

lemma power_pos {x : ℝ} (hx : 0 < x) : 0 < power32 x :=
  mul_pos hx (Real.sqrt_pos_of_pos hx)
lemma power_sq {x : ℝ} (hx : 0 < x) : power32 x ^ 2 = x^3 := by
  rw [power32,mul_pow,Real.sq_sqrt hx.le]; ring

lemma cmp_sq {x y : ℝ} (hp : 0 < y) (h : x^2 < y^2) : x < y := by
  by_contra! hn; nlinarith

lemma cmp_cube {x y : ℝ} (hx : 0 < x) (hy : x < y) : x^3 < y^3 := by
  exact pow_lt_pow_left hy hx.le (by decide)

namespace Frame
variable (p : Frame)
lemma first : cos p.a * power32 p.n₁ < p.d := by
  have h : 8*p.d*cos p.a^2 < sin p.w^3 := by
    have hd := (lt_div_iff p.sinw).mp (show p.d < (2*cos p.w)/sin p.w by
      simpa [ct, mul_div_assoc] using p.dsmall)
    have hmul := mul_lt_mul_of_pos_right hd (sq_pos_of_pos p.cosa)
    apply lt_of_mul_lt_mul_right _ p.sinw.le
    nlinarith only [hmul,p.cosfirst,pow_pos p.sinw 4]
  apply cmp_sq p.dpos
  rw [mul_pow,power_sq p.ray₁.pos]
  apply lt_of_mul_lt_mul_right _ (pow_nonneg p.sinw.le 3)
  calc
    _ = cos p.a^2 * (p.n₁ * sin p.w)^3 := by ring
    _ = 8*p.d*cos p.a^2 * p.d^2 := by rw [p.ray₁.im]; ring
    _ < _ := by linarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos p.dpos)]

lemma third : cos p.a * power32 p.n₃ < p.x * cos p.b := by
  have vc : 0 < cos p.v := by linarith [p.vcmin]
  have h : 8*p.x*cos p.a^2 < sin p.v^3*cos p.b^2 := by
    have h1 := (div_lt_iff p.sinv).mp (show p.x*cos p.v / sin p.v < ct p.w^2 by
      simpa [ct,mul_div_assoc] using p.xct)
    have hmul := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos p.cosa)
    apply lt_of_mul_lt_mul_right _ vc.le
    linarith only [hmul,mul_lt_mul_of_pos_right p.cosecond p.sinv]
  apply cmp_sq (mul_pos p.xpos p.cosb)
  rw [mul_pow,power_sq p.ray₃.pos]
  apply lt_of_mul_lt_mul_right _ (pow_nonneg p.sinv.le 3)
  calc
    _ = cos p.a^2 * (p.n₃ * sin p.v)^3 := by ring
    _ = 8*p.x*cos p.a^2 * p.x^2 := by rw [p.ray₃.im]; ring
    _ < _ := by linarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos p.xpos)]

lemma second : p.e^3 < power32 p.n₂ := by
  have hn : p.e^2 < p.n₂ := by
    have hh := mul_le_mul_of_nonneg_left (cos_le_one p.u) p.ray₂.pos.le
    linarith only [hh,p.ray₂.re,p.thick]
  apply cmp_sq (power_pos p.ray₂.pos)
  rw [power_sq p.ray₂.pos]
  calc
    _ = (p.e^2)^3 := by ring
    _ < _ := cmp_cube (sq_pos_of_pos p.epos) hn

lemma thirdScaled : cos p.a * (power32 p.n₃ / sin p.b) <
    p.x * ((1+p.r)*p.D) := by
  have hb : ct p.b < (1+p.r)*p.D := by
    unfold D
    nlinarith only [p.hB,p.xpos,mul_pos p.hr p.xpos,mul_pos p.hr p.dpos]
  rw [← mul_div_assoc]
  apply (div_lt_iff p.sinb).mpr
  have hh : cos p.b < (1+p.r)*p.D*sin p.b := (div_lt_iff p.sinb).mp hb
  linarith only [p.third,mul_lt_mul_of_pos_left hh p.xpos]

/-- Ratio (m₁ + m₃)/m₂ obtained from the three moduli and (4). -/
def rho := sin p.a * (p.r * p.D * power32 p.n₁ + power32 p.n₃ / sin p.b)
    / power32 p.n₂

lemma scaled : p.rho * power32 p.n₂ < p.D := by
  unfold rho
  rw [div_mul_cancel₀ _ (power_pos p.ray₂.pos).ne']
  have hD : 0 < p.D := p.sep
  have main : cos p.a * (p.r*p.D*power32 p.n₁ + power32 p.n₃ / sin p.b) <
      ct p.a * p.D := by
    rw [p.hA]
    linarith only [mul_lt_mul_of_pos_left p.first (mul_pos p.hr hD),p.thirdScaled]
  apply lt_of_mul_lt_mul_left _ p.cosa.le
  calc
    _ = sin p.a * (cos p.a * (p.r*p.D*power32 p.n₁ + power32 p.n₃ / sin p.b)) := by ring
    _ < sin p.a * (ct p.a * p.D) := mul_lt_mul_of_pos_left main p.sina
    _ = cos p.a * p.D := by rw [← mul_assoc,mul_comm (sin p.a),ct_mul p.sina]

lemma rhoPos : 0 < p.rho :=
  div_pos (mul_pos p.sina (add_pos
    (mul_pos (mul_pos p.hr p.sep) (power_pos p.ray₁.pos))
    (div_pos (power_pos p.ray₃.pos) p.sinb))) (power_pos p.ray₂.pos)

lemma budget : p.rho*p.D^2 < 10/9 := by
  have hs := (mul_lt_mul_of_pos_left p.second p.rhoPos).trans p.scaled
  have hd : p.D < (31/30)*p.e := by unfold D; linarith only [p.xover]
  have h3 := cmp_cube (show 0 < p.D from p.sep) hd
  apply lt_of_mul_lt_mul_right _ (pow_nonneg p.epos.le 3)
  linarith only [mul_lt_mul_of_pos_right hs (sq_pos_of_pos (show 0 < p.D from p.sep)),
    h3,pow_pos p.epos 3]

/-- In normalized coordinates e+x is the diameter, both required
mass bounds hold, and the triangle is not equilateral. -/
theorem boundary :
    (p.d+p.x)^2 + p.ell2 < p.D^2 ∧ (p.e-p.d)^2 + p.ell2 < p.D^2 ∧
    p.rho < 1/8 ∧ p.rho * p.D^2 < (5/4)*p.H := by
  have hd : 9 < p.D^2 := by nlinarith only [p.Dlarge]
  have hde : p.e < p.D := by unfold D; linarith [p.xpos]
  refine ⟨p.closeSide.trans hd, p.farSide.trans (square_lower p.epos.le hde), ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_left hd p.rhoPos,p.budget]
  · linarith only [p.budget,p.radius]

#print axioms boundary
end Frame
end Plummer
