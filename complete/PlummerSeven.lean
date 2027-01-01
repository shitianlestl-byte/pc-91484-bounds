import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The sharp bound of seven for three Plummer spheres

Tianle Shi, Independent researcher. OpenAI Codex, under the contributor's direction.
Physics Commons PC-91484. Lean 4.12.0, mathlib v4.12.0. Apache-2.0.

This file combines the modules in dependency order. The final statement
three_plummer_spheres is at the end and writes out both force equations.
The proof uses affine perturbations and local inversion for the count.
It needs no external computations, root tables or conjectural hypotheses.
-/

-- Angles.lean
/-!
Normalized boundary calculation for PC-91484.
All angles are in radians. The letter v is the negative of the third
principal argument. Every trigonometric quantity below is a real number.
-/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 600000

def ct (x : ℝ) : ℝ := cos x / sin x

lemma ct_mul {x : ℝ} (hx : 0 < sin x) : ct x * sin x = cos x :=
  div_mul_cancel₀ _ hx.ne'

lemma ct_anti {x y : ℝ} (hx : 0 < x) (hy : y < π) (hlt : x < y) :
    ct y < ct x := by
  have a := sin_pos_of_pos_of_lt_pi hx (hlt.trans hy)
  have b := sin_pos_of_pos_of_lt_pi (hx.trans hlt) hy
  have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (show y-x < π by linarith)
  rw [sin_sub] at h
  exact (div_lt_div_iff b a).mpr (by linarith)

lemma angle_order {x y : ℝ} (hx : x < π) (hy : 0 < y) (hlt : ct x > ct y) :
    x < y := by
  by_contra! h
  rcases h.eq_or_lt with h | h
  · subst y; exact (lt_irrefl _) hlt
  · exact not_le_of_gt (ct_anti hy hx h) hlt.le

lemma ct_half : ct (π/2) = 0 := by simp [ct]
lemma sqrt3pos : 0 < √(3:ℝ) := by positivity
lemma sqrt3sq : (√(3:ℝ))^2 = 3 := sq_sqrt (by norm_num)
lemma ct_six : ct (π/6) = √3 := by
  unfold ct
  rw [cos_pi_div_six, sin_pi_div_six]
  ring
lemma ct_third : ct (π/3) = 1/√3 := by
  unfold ct
  rw [cos_pi_div_three, sin_pi_div_three]
  ring
lemma ct_pos {x : ℝ} (hx : 0 < x) (hy : x < π/2) : 0 < ct x := by
  rw [← ct_half]
  exact ct_anti hx (by linarith [pi_pos]) hy

/-- Positive radial coordinate, principal-angle convention, and two components. -/
structure Ray (q s t R : ℝ) : Prop where
  pos : 0 < R
  lo : -π ≤ q
  hi : q ≤ π
  re : R * cos q = s^2 + t
  im : R * sin q = 2*s

lemma Ray.reflect {q s t R : ℝ} (p : Ray q s t R) : Ray (-q) (-s) t R := by
  refine ⟨p.pos, by linarith [p.hi], by linarith [p.lo], ?_, ?_⟩
  · rw [cos_neg, neg_sq, p.re]
  · rw [sin_neg]; linarith [p.im]

lemma Ray.upper {q s t R : ℝ} (p : Ray q s t R) (h : 0 < s) :
    0 < q ∧ q < π := by
  have hsin : 0 < sin q := pos_of_mul_pos_right (by linarith [p.im] : 0 < R*sin q) p.pos.le
  constructor
  · by_contra! hq
    rcases hq.eq_or_lt with hq | hq
    · rw [hq,sin_zero] at hsin; linarith
    rcases p.lo.eq_or_lt with hh | hh
    · rw [← hh, sin_neg, sin_pi] at hsin; linarith
    exact not_le_of_gt (sin_neg_of_neg_of_neg_pi_lt hq hh) hsin.le
  · rcases p.hi.eq_or_lt with hh | hh
    · rw [hh, sin_pi] at hsin; linarith
    exact hh

lemma Ray.acute {q s t R : ℝ} (p : Ray q s t R) (h : 0 < t) :
    -(π/2) < q ∧ q < π/2 := by
  have hc : 0 < cos q :=
    pos_of_mul_pos_right (by nlinarith [p.re, sq_nonneg s] : 0 < R*cos q) p.pos.le
  constructor
  · by_contra! hq
    have z := cos_nonpos_of_pi_div_two_le_of_le (show π/2 ≤ -q by linarith)
      (by linarith [p.lo,pi_pos])
    rw [cos_neg] at z; linarith
  · by_contra! hq
    exact not_lt_of_ge (cos_nonpos_of_pi_div_two_le_of_le hq (by linarith [p.hi,pi_pos])) hc

lemma Ray.abscissa {q s t R : ℝ} (p : Ray q s t R) (h : 0 < q) (hh : q < π) :
    0 < s := by
  have hs := mul_pos p.pos (sin_pos_of_pos_of_lt_pi h hh)
  linarith [p.im]

lemma Ray.formula {q s t R : ℝ} (p : Ray q s t R) (h : 0 < s) :
    t = 2*s * ct q - s^2 := by
  have hsin := sin_pos_of_pos_of_lt_pi (p.upper h).1 (p.upper h).2
  calc
    t = R*cos q - s^2 := by linarith [p.re]
    _ = 2*s * ct q - s^2 := by
      rw [← p.im, ← ct_mul hsin]; ring

lemma Ray.thin {q s t R : ℝ} (p : Ray q s t R) (h : 0 < s) (ht : t ≤ 0) :
    ct q < s := by
  nlinarith [p.formula h, sq_pos_of_pos h]

lemma Ray.order_thin {q Q s S t T R W : ℝ}
    (p : Ray q s t R) (b : Ray Q S T W) (h : 0 < s) (h' : s < S)
    (ht : t ≤ 0) (hT : t < T) : Q < q := by
  have HS := h.trans h'
  apply angle_order (b.upper HS).2 (p.upper h).1
  by_contra! hyp
  have h1 : S * ct Q ≤ S * ct q := mul_le_mul_of_nonneg_left hyp HS.le
  have h2 := mul_lt_mul_of_pos_left (p.thin h ht) (sub_pos.mpr h')
  nlinarith only [p.formula h, b.formula HS, hT, h1,h2, sq_nonneg (S-s)]

lemma Ray.order_thick {q Q s S t T R W : ℝ}
    (p : Ray q s t R) (b : Ray Q S T W) (h : 0 < S) (h' : S < s)
    (ht : s^2 ≤ t) (hT : t < T) : Q < q := by
  have hs := h.trans h'
  apply angle_order (b.upper h).2 (p.upper hs).1
  by_contra! hyp
  have h1 := mul_le_mul_of_nonneg_left hyp h.le
  have h2 : s ≤ ct q := by nlinarith only [p.formula hs, ht,hs]
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h'.le)
  nlinarith only [p.formula hs, b.formula h, hT,h1,h3,sq_nonneg (S-s)]

end Plummer
end

-- Frame.lean
/-!
A boundary point after translating the real part, putting the imaginary
part on the first axis, and scaling it to length one.
Here x = -f, T and t are as in the paper, and n₁,n₂,n₃ are the moduli
of the three complex squared distances. The formula for H follows by
eliminating the square of the altitude.
-/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 600000

structure Frame where
  r : ℝ
  d : ℝ
  e : ℝ
  x : ℝ
  t : ℝ
  T : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  n₁ : ℝ
  n₂ : ℝ
  n₃ : ℝ
  hr : 0 < r
  sep : 0 < e + x
  gap : t < T
  ha : 0 < a
  hb : 0 < b
  hab : a + b < π
  hA : ct a = r*d + (1+r)*x
  hB : ct b = (1+r)*e - r*d
  ray₁ : Ray w d T n₁
  ray₂ : Ray u e t n₂
  ray₃ : Ray v x t n₃
  huv : u+v = 2*(a+b)/3 ∨ u+v = 2*(a+b)/3-2*π
  hwu : w-u = 2*(π-a)/3 ∨ w-u = 2*(π-a)/3-2*π

namespace Frame
variable (p : Frame)
def D := p.e + p.x
def ell2 := (p.T-p.t)/(1+2*p.r)
def H := 1+p.t-p.r^2*p.ell2

lemma api : p.a < π := by linarith [p.hab,p.hb]
lemma bpi : p.b < π := by linarith [p.hab,p.ha]

lemma orientation : -p.e*p.x < p.t := by
  have h : 0 < sin (p.u+p.v) := by
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2*(p.a+p.b)/3 by
      linarith [p.ha,p.hb]) (by linarith [p.hab,pi_pos])
    rcases p.huv with h'|h'
    · rw [h']; exact hs
    · rw [h',sin_sub_two_pi]; exact hs
  have heq : p.n₂*p.n₃*sin (p.u+p.v) = 2*(p.e+p.x)*(p.t+p.e*p.x) := by
    rw [sin_add]
    calc
      _ = p.n₂*sin p.u*(p.n₃*cos p.v)+p.n₂*cos p.u*(p.n₃*sin p.v) := by ring
      _ = _ := by rw [p.ray₂.im,p.ray₃.re,p.ray₂.re,p.ray₃.im]; ring
  have hp := mul_pos (mul_pos p.ray₂.pos p.ray₃.pos) h
  rw [heq] at hp
  have := pos_of_mul_pos_right hp (by linarith [p.sep])
  linarith

lemma thick : 0 < p.t := by
  by_contra! ht
  have he : 0 < p.e := by
    by_contra! he
    nlinarith [p.orientation,p.sep]
  have hx : 0 < p.x := by
    by_contra! hx
    nlinarith [p.orientation]
  obtain ⟨hu,hup⟩ := p.ray₂.upper he
  obtain ⟨hv,hvp⟩ := p.ray₃.upper hx
  have heq : p.u+p.v=2*(p.a+p.b)/3 := by
    rcases p.huv with h|h
    · exact h
    · linarith [p.hab,pi_pos]
  have cu := p.ray₂.thin he ht
  have cv := p.ray₃.thin hx ht
  have hr := p.hr
  rcases le_or_gt 0 p.d with hd | hd
  · have av : p.a < p.v := by
      apply angle_order p.api hv
      nlinarith only [p.hA,cv,hr,hd,hx]
    have ub : p.u < p.b := by linarith [p.ha,p.hb]
    have ed : p.e < p.d := by
      have hB := ct_anti hu p.bpi ub
      by_contra! h
      nlinarith only [hB,cu,p.hB,h,hr]
    have wu := p.ray₂.order_thin p.ray₁ he ed ht p.gap
    have hw := (p.ray₁.upper (he.trans ed)).1
    rcases p.hwu with h|h <;> linarith [p.api,p.ha]
  · have bu : p.b < p.u := by
      apply angle_order p.bpi hu
      nlinarith only [p.hB,cu,hr,hd,he]
    have va : p.v < p.a := by linarith [p.ha,p.hb]
    have xd : p.x < -p.d := by
      have hA := ct_anti hv p.api va
      by_contra! h
      have hr' := mul_nonneg hr.le (show 0 ≤ p.d+p.x by linarith)
      nlinarith only [hA,cv,p.hA,hr']
    have vw := p.ray₃.order_thin p.ray₁.reflect hx xd ht p.gap
    have hw := (p.ray₁.reflect.upper (hx.trans xd)).1
    rcases p.hwu with h|h <;> linarith [p.api,p.ha,p.hab]

lemma Tpos : 0 < p.T := p.thick.trans p.gap
lemma uRange : -(π/2) < p.u ∧ p.u < π/2 := p.ray₂.acute p.thick
lemma vRange : -(π/2) < p.v ∧ p.v < π/2 := p.ray₃.acute p.thick
lemma wRange : -(π/2) < p.w ∧ p.w < π/2 := p.ray₁.acute p.Tpos
lemma uv : p.u+p.v=2*(p.a+p.b)/3 := by
  rcases p.huv with h|h
  · exact h
  · linarith [p.uRange.1,p.vRange.1,p.hab,pi_pos]
lemma wu : p.w-p.u=2*(π-p.a)/3 := by
  rcases p.hwu with h|h
  · exact h
  · linarith [p.wRange.1,p.uRange.2,p.ha,pi_pos]
lemma wv : p.w+p.v=2*π/3+2*p.b/3 := by linarith [p.uv,p.wu]
lemma bsmall : p.b < π/2 := by linarith [p.wv,p.wRange.2,p.vRange.2]
lemma vlow : π/6 < p.v := by linarith [p.wv,p.hb,p.wRange.2]
lemma vpos : 0 < p.v := by linarith [p.vlow,pi_pos]
lemma wpos : 0 < p.w := by linarith [p.wv,p.hb,p.vRange.2,pi_pos]
lemma dpos : 0 < p.d := p.ray₁.abscissa p.wpos (by linarith [p.wRange.2,pi_pos])
lemma xpos : 0 < p.x := p.ray₃.abscissa p.vpos (by linarith [p.vRange.2,pi_pos])
lemma epos : 0 < p.e := by
  have h : 0 < (1+p.r)*p.e := by
    linarith [p.hB,ct_pos p.hb p.bsmall,mul_pos p.hr p.dpos]
  exact pos_of_mul_pos_right h (by linarith [p.hr])
lemma upos : 0 < p.u := (p.ray₂.upper p.epos).1
lemma xA : p.x < ct p.a := by
  nlinarith only [p.hA,mul_pos p.hr p.dpos,mul_pos p.hr p.xpos]
lemma asmall : p.a < π/2 := by
  apply angle_order p.api (by linarith [pi_pos])
  rw [ct_half]; exact p.xpos.trans p.xA
lemma wlow : π/3+p.u < p.w := by linarith [p.wu,p.asmall]
lemma whi : π/3 < p.w := by linarith [p.upos,p.wlow]
lemma usmall : p.u < π/6 := by linarith [p.wlow,p.wRange.2]
lemma bv : p.b < p.v := by linarith [p.wv,p.vRange.2,p.wRange.2]
lemma dc : p.T = 2*p.d*ct p.w-p.d^2 := p.ray₁.formula p.dpos
lemma ec : p.t = 2*p.e*ct p.u-p.e^2 := p.ray₂.formula p.epos
lemma xc : p.t = 2*p.x*ct p.v-p.x^2 := p.ray₃.formula p.xpos
lemma cw : 0 < ct p.w := ct_pos p.wpos p.wRange.2
lemma cu : 0 < ct p.u := ct_pos p.upos p.uRange.2
lemma cv : 0 < ct p.v := ct_pos p.vpos p.vRange.2
lemma dsmall : p.d < 2*ct p.w := by
  have h : 0 < p.d*(2*ct p.w-p.d) := by nlinarith only [p.Tpos,p.dc]
  linarith [pos_of_mul_pos_right h p.dpos.le]
lemma Tmax : p.T ≤ ct p.w ^2 := by nlinarith only [p.dc,sq_nonneg (p.d-ct p.w)]
lemma tmax : p.t < ct p.w ^2 := p.gap.trans_le p.Tmax
lemma vbound : p.t ≤ ct p.v ^2 := by nlinarith only [p.xc,sq_nonneg (p.x-ct p.v)]

end Frame
end Plummer
end

-- Scale.lean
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
end

-- Estimates.lean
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
end

-- Mass.lean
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
end

-- Phase.lean
/-! Passing from the normalized complex equations to the angle frame.
No choice of a continuous global argument is used.
-/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 600000

def inSector (s : ℂ) : Prop := -(π/3) ≤ s.arg ∧ s.arg ≤ π/3

lemma angleWrap {x y : ℝ} (hx : -2*π ≤ x) (hx' : x ≤ 2*π)
    (hy : 0 < y) (hy' : y < π) (h : (x : Real.Angle) = (y : Real.Angle)) :
    x = y ∨ x = y - 2*π := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have hu : k ≤ 0 := by
    by_contra! hc
    have h1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [pi_pos]
  have hl : -1 ≤ k := by
    by_contra! hc
    have h2 : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    nlinarith [pi_pos]
  have hd : k = 0 ∨ k = -1 := by omega
  rcases hd with h|h
  · left; rw [h] at hk; norm_num at hk; linarith
  · right; rw [h] at hk; norm_num at hk; linarith

lemma cube_arg {s : ℂ} (hs : s ≠ 0) (sec : inSector s) (hne : (s^3).im ≠ 0) :
    (s^3).arg = 3*s.arg := by
  have ha : ((s^3).arg : Real.Angle) = ((3*s.arg : ℝ) : Real.Angle) := by
    rw [show (3:ℝ)*s.arg=s.arg+s.arg+s.arg by ring, pow_succ,
      Complex.arg_mul_coe_angle (pow_ne_zero 2 hs) hs, pow_two,
      Complex.arg_mul_coe_angle hs hs,Real.Angle.coe_add,Real.Angle.coe_add]
  have ha' := congrArg Real.Angle.toReal ha
  rw [Complex.arg_coe_angle_toReal_eq_arg] at ha'
  have hbound : -π ≤ 3*s.arg := by linarith [sec.1]
  rcases hbound.eq_or_lt with h|h
  · rw [← h] at ha
    obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp ha
    have h₁ := Complex.neg_pi_lt_arg (s^3)
    have h₂ := Complex.arg_lt_pi_iff.mpr (Or.inr hne)
    rcases le_or_gt k 0 with hk'|hk'
    · have ht : (k:ℝ) ≤ 0 := by exact_mod_cast hk'
      nlinarith [pi_pos]
    · have ht : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [pi_pos]
  · rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨h,by linarith [sec.2]⟩] at ha'
    exact ha'

lemma cot_arg {s : ℂ} (hs : s ≠ 0) : ct s.arg = s.re / s.im := by
  rw [ct,Complex.sin_arg,Complex.cos_arg hs]
  exact div_div_div_cancel_right₀ (Complex.abs.pos hs).ne' _ _

lemma zray (s t : ℝ) (z : ℂ) (hz : z ≠ 0)
    (h : z = ⟨s^2+t,2*s⟩) :
    Ray z.arg s t (Complex.abs z) := by
  refine ⟨Complex.abs.pos hz,(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z,?_,?_⟩
  · rw [Complex.cos_arg hz, mul_div_cancel₀ _ (Complex.abs.pos hz).ne']
    rw [h]
  · rw [Complex.sin_arg, mul_div_cancel₀ _ (Complex.abs.pos hz).ne']
    rw [h]

lemma arg_phase {s Z K : ℂ} {b : ℝ} (hs : s ≠ 0) (hz : Z ≠ 0) (hb : 0 < b)
    (eqn : s^2 * conj Z = (b : ℂ) * K) :
    ((2*s.arg - Z.arg : ℝ) : Real.Angle) = (K.arg : Real.Angle) := by
  have h := congrArg (fun z : ℂ => (z.arg : Real.Angle)) eqn
  simp only at h
  rw [Complex.arg_real_mul _ hb,Complex.arg_mul_coe_angle (pow_ne_zero 2 hs)
    (by simpa using hz : conj Z ≠ 0),pow_two,Complex.arg_mul_coe_angle hs hs,
    Complex.arg_conj_coe_angle] at h
  rw [show (2:ℝ)*s.arg=s.arg+s.arg by ring, Real.Angle.coe_sub,Real.Angle.coe_add,
    sub_eq_add_neg]
  exact h

lemma phase_diff {s t Z W K : ℂ} {b c : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hz : Z ≠ 0) (hw : W ≠ 0)
    (hb : 0 < b) (hc : 0 < c)
    (hz' : s^2 * conj Z = (b : ℂ) * K) (hw' : t^2 * conj W = (c : ℂ)*K) :
    ((Z.arg-W.arg : ℝ) : Real.Angle) =
    ((2*(s.arg-t.arg) : ℝ) : Real.Angle) := by
  have h := (arg_phase hs hz hb hz').trans (arg_phase ht hw hc hw').symm
  rw [Real.Angle.coe_sub, Real.Angle.coe_sub] at h
  rw [show 2*(s.arg-t.arg)=2*s.arg-2*t.arg by ring,Real.Angle.coe_sub,Real.Angle.coe_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp h).symm

lemma aux_neq {s Z K : ℂ} {b : ℝ} (hb : 0 < b) (hk : K ≠ 0)
    (eqn : s^2 * conj Z = (b : ℂ)*K) : s ≠ 0 ∧ Z ≠ 0 := by
  have h := mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') hk
  constructor
  · intro he; apply h; rw [← eqn,he]; simp
  · intro he; apply h; rw [← eqn,he]; simp

end Plummer
end

-- Lift.lean
/-! Derivation of the angle frame from normalized boundary equations.
The squared distances are represented by their conjugates.
The unknowns b₁,b₂,b₃ are proportional to the two-thirds powers of the masses.
-/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 800000

def zeta (q t : ℝ) : ℂ := ⟨q^2+t, 2*q⟩

/-- The coordinates have been translated, rotated and scaled to P=(i,0).
The imaginary parts of the two nonreal barycentric coordinates are ±1/(e+x).
The two real equations are the remaining barycentric identities (4). -/
structure Lift where
  r : ℝ
  d : ℝ
  e : ℝ
  x : ℝ
  t : ℝ
  T : ℝ
  s₁ : ℂ
  s₂ : ℂ
  s₃ : ℂ
  K : ℂ
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ
  hr : 0 < r
  sep : 0 < e + x
  gap : t < T
  one : s₁^3 = -(r : ℂ)
  bound : s₁.arg = π/3
  sec₂ : inSector s₂
  sec₃ : inSector s₃
  im₂ : (s₂^3).im = 1/(e+x)
  im₃ : (s₃^3).im = -(1/(e+x))
  re₂ : (s₂^3).re = (r*d + (1+r)*x)/(e+x)
  re₃ : (s₃^3).re = ((1+r)*e-r*d)/(e+x)
  nz : K ≠ 0
  m₁ : 0 < b₁
  m₂ : 0 < b₂
  m₃ : 0 < b₃
  eq₁ : s₁^2 * conj (zeta d T) = (b₁ : ℂ)*K
  eq₂ : s₂^2 * conj (zeta e t) = (b₂ : ℂ)*K
  eq₃ : s₃^2 * conj (zeta (-x) t) = (b₃ : ℂ)*K

namespace Lift
variable (p : Lift)
def a := (p.s₂^3).arg
def b := -(p.s₃^3).arg
lemma nz₁ : p.s₁ ≠ 0 ∧ zeta p.d p.T ≠ 0 := aux_neq p.m₁ p.nz p.eq₁
lemma nz₂ : p.s₂ ≠ 0 ∧ zeta p.e p.t ≠ 0 := aux_neq p.m₂ p.nz p.eq₂
lemma nz₃ : p.s₃ ≠ 0 ∧ zeta (-p.x) p.t ≠ 0 := aux_neq p.m₃ p.nz p.eq₃
lemma ipos : 0 < (p.s₂^3).im := by rw [p.im₂]; exact one_div_pos.mpr p.sep
lemma ineg : (p.s₃^3).im < 0 := by rw [p.im₃]; exact neg_neg_of_pos (one_div_pos.mpr p.sep)
lemma apos : 0 < p.a := by
  unfold a
  rcases (Complex.arg_nonneg_iff.mpr p.ipos.le).eq_or_lt with he|he
  · have h := (Complex.arg_eq_zero_iff.mp he.symm).2
    linarith [p.ipos]
  · exact he
lemma api : p.a < π := Complex.arg_lt_pi_iff.mpr (Or.inr p.ipos.ne')
lemma bpos : 0 < p.b := neg_pos.mpr (Complex.arg_neg_iff.mpr p.ineg)
lemma bpi : p.b < π := by unfold b; linarith [Complex.neg_pi_lt_arg (p.s₃^3)]
lemma ang₂ : p.a = 3*p.s₂.arg := cube_arg p.nz₂.1 p.sec₂ p.ipos.ne'
lemma ang₃ : p.b = -(3*p.s₃.arg) := by
  unfold b; rw [cube_arg p.nz₃.1 p.sec₃ p.ineg.ne]
lemma A : ct p.a = p.r*p.d + (1+p.r)*p.x := by
  unfold a
  rw [cot_arg (pow_ne_zero 3 p.nz₂.1),p.im₂,p.re₂]
  rw [div_div_div_cancel_right₀ p.sep.ne']; ring
lemma B : ct p.b = (1+p.r)*p.e-p.r*p.d := by
  have h : ∀ x, ct (-x) = -ct x := by intro x; rw [ct,ct,cos_neg,sin_neg,div_neg_eq_neg_div]
  unfold b
  rw [h,cot_arg (pow_ne_zero 3 p.nz₃.1),p.im₃,p.re₃,div_neg_eq_neg_div,neg_neg,
    div_div_div_cancel_right₀ p.sep.ne']; ring
lemma hab : p.a+p.b < π := by
  have eq : ct (π-p.b) = - ct p.b := by rw [ct,ct,cos_pi_sub,sin_pi_sub,neg_div]
  have h : ct p.a > ct (π-p.b) := by
    rw [p.A,eq,p.B]
    nlinarith only [p.sep,mul_pos p.hr p.sep]
  linarith [angle_order p.api (show 0 < π-p.b by linarith [p.bpi]) h]

def frame : Frame where
  r := p.r
  d := p.d
  e := p.e
  x := p.x
  t := p.t
  T := p.T
  a := p.a
  b := p.b
  u := (zeta p.e p.t).arg
  v := -(zeta (-p.x) p.t).arg
  w := (zeta p.d p.T).arg
  n₁ := Complex.abs (zeta p.d p.T)
  n₂ := Complex.abs (zeta p.e p.t)
  n₃ := Complex.abs (zeta (-p.x) p.t)
  hr := p.hr
  sep := p.sep
  gap := p.gap
  ha := p.apos
  hb := p.bpos
  hab := p.hab
  hA := p.A
  hB := p.B
  ray₁ := zray p.d p.T _ p.nz₁.2 rfl
  ray₂ := zray p.e p.t _ p.nz₂.2 rfl
  ray₃ := by simpa using (zray (-p.x) p.t _ p.nz₃.2 rfl).reflect
  huv := by
    have hh := phase_diff p.nz₂.1 p.nz₃.1 p.nz₂.2 p.nz₃.2 p.m₂ p.m₃ p.eq₂ p.eq₃
    have hi := Complex.arg_mem_Ioc (zeta p.e p.t)
    have hj := Complex.arg_mem_Ioc (zeta (-p.x) p.t)
    apply angleWrap (by linarith [hi.1, hj.2]) (by linarith [hi.2,hj.1])
      (by linarith [p.apos,p.bpos]) (by linarith [p.hab,pi_pos])
    rw [← sub_eq_add_neg,show 2*(p.a+p.b)/3=2*(p.s₂.arg-p.s₃.arg) by
      rw [p.ang₂,p.ang₃]; ring]
    exact hh
  hwu := by
    have hh := phase_diff p.nz₁.1 p.nz₂.1 p.nz₁.2 p.nz₂.2 p.m₁ p.m₂ p.eq₁ p.eq₂
    have hi := Complex.arg_mem_Ioc (zeta p.d p.T)
    have hj := Complex.arg_mem_Ioc (zeta p.e p.t)
    apply angleWrap (by linarith [hi.1,hj.2]) (by linarith [hi.2,hj.1])
      (by linarith [p.api]) (by linarith [p.apos,pi_pos])
    rw [show 2*(π-p.a)/3=2*(p.s₁.arg-p.s₂.arg) by rw [p.ang₂,p.bound]; ring]
    exact hh

end Lift
end Plummer
end

-- Boundary.lean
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
end

-- Secant.lean
/-! A calculus-free version of the real dominant-mass estimate.
The mass at the origin and the common Plummer radius are scaled to one.
-/
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1300000

def core (r : ℝ) := √(1+r^2)
def weight (r : ℝ) := 1 / (core r)^3

lemma core_sq (r : ℝ) : core r ^2 = 1+r^2 := sq_sqrt (by positivity)
lemma core_one (r : ℝ) : 1 ≤ core r := by
  have hp : 0 ≤ core r := sqrt_nonneg _
  nlinarith [core_sq r]
lemma core_pos (r : ℝ) : 0 < core r := lt_of_lt_of_le (by norm_num) (core_one r)
lemma weight_pos (r : ℝ) : 0 < weight r := one_div_pos.mpr (pow_pos (core_pos r) _)

def Coef (c r : ℝ) : Prop := c = -2 ∨ c = 1/4 ∧ r ≤ 1/2

lemma core_small {r : ℝ} (h : 0 ≤ r) (hh : r ≤ 1/2) : core r ≤ 5/4 := by
  nlinarith only [h,hh,core_sq r]

lemma weight_lower {r c : ℝ} (h : 0 ≤ r) (hc : Coef c r) : c ≤ weight r := by
  rcases hc with rfl|⟨rfl,hr⟩
  · linarith [weight_pos r]
  · apply (le_div_iff₀ (pow_pos (core_pos r) 3)).2
    linarith [pow_le_pow_left (core_pos r).le (core_small h hr) 3]

lemma secant_coeff {r s c : ℝ} (hs : 0 ≤ s) (h : s ≤ r) (hc : Coef c r) :
    c*core r^2*core s^3 ≤ core r^2-3*r^2 := by
  rcases hc with rfl | ⟨rfl,hc⟩
  · have hh := pow_le_pow_left (by norm_num : (0:ℝ) ≤ 1) (core_one s) 3
    nlinarith only [core_sq r, mul_le_mul_of_nonneg_left hh (sq_nonneg (core r))]
  · have ha : core r ^2 ≤ 5/4 := by nlinarith [core_sq r]
    have hb : core s ^2 ≤ 5/4 := by nlinarith [core_sq s]
    have hz : core s ^3 ≤ (5/4)^2 := by
      have hv := mul_le_mul hb (core_small hs (h.trans hc)) (core_pos s).le (by norm_num)
      linarith only [hv]
    have hx := mul_le_mul ha hz (pow_nonneg (core_pos s).le 3) (by norm_num)
    nlinarith only [core_sq r,ha,hx]

lemma secant_num {r s a b c : ℝ} (hs : 0 ≤ s) (h : s ≤ r)
    (hb : 0 < b) (ha : b ≤ a) (hrel : a^2-b^2 = r^2-s^2)
    (hc : c*a^2*b^3 ≤ a^2-3*r^2) :
    c*(r-s)*a^3*b^3 ≤ r*b^3-s*a^3 := by
  have hp := hb.trans_le ha
  have hr := hs.trans h
  have h1 : r*(r+s) ≤ 2*r^2 := by nlinarith only [mul_le_mul_of_nonneg_left h hr]
  have h2 : a^2+a*b+b^2 ≤ 3*a*(a+b)/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a+2*b by linarith)]
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left hc (show 0 ≤ a*(a+b) by positivity)
  have h5 : c*a^3*b^3*(a+b) ≤ a^3*(a+b)-r*(r+s)*(a^2+a*b+b^2) := by
    linarith only [h3,h4]
  apply le_of_mul_le_mul_right _ (add_pos hp hb)
  have eq : (r*b^3-s*a^3)*(a+b) =
      (r-s)*(a^3*(a+b)-r*(r+s)*(a^2+a*b+b^2)) := by
    linear_combination -r*(a^2+a*b+b^2)*hrel
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr h)]

lemma scalar_secant {r s c : ℝ} (hs : 0 ≤ s) (h : s ≤ r) (hc : Coef c r) :
    c*(r-s) ≤ weight r * r - weight s * s := by
  have a : core s ≤ core r := by
    unfold core
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hh := secant_num hs h (core_pos s) a
    (by linarith only [core_sq r,core_sq s]) (secant_coeff hs h hc)
  unfold weight
  have hr := core_pos r
  have hv := core_pos s
  field_simp
  apply (le_div_iff₀ (by positivity)).2
  linarith only [hh]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def pull (x : E) : E := weight ‖x‖ • x

lemma vector_secant_ordered (x y : E) {c : ℝ} (hc : Coef c ‖x‖) (hd : Coef c ‖y‖)
    (hn : ‖y‖ ≤ ‖x‖) : c * ‖x-y‖^2 ≤ ⟪pull x-pull y,x-y⟫ := by
  have cs : 0 ≤ ‖x‖ * ‖y‖ - ⟪x,y⟫ := by
    have hnorm := abs_norm_sub_norm_le x y
    have hsq := pow_le_pow_left (abs_nonneg _) hnorm 2
    rw [sq_abs,norm_sub_sq_real] at hsq
    linarith only [hsq]
  have hl := mul_le_mul_of_nonneg_right (scalar_secant (norm_nonneg y) hn hc)
    (sub_nonneg.mpr hn)
  have hh := mul_le_mul_of_nonneg_right (add_le_add (weight_lower (norm_nonneg x) hc)
    (weight_lower (norm_nonneg y) hd)) cs
  unfold pull
  rw [norm_sub_sq_real,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    inner_sub_right,inner_sub_right,real_inner_comm x y,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  linarith only [hl,hh]

lemma vector_secant (x y : E) {c : ℝ} (hc : Coef c ‖x‖) (hd : Coef c ‖y‖) :
    c * ‖x-y‖^2 ≤ ⟪pull x-pull y,x-y⟫ := by
  rcases le_total ‖y‖ ‖x‖ with h|h
  · exact vector_secant_ordered x y hc hd h
  · have hh := vector_secant_ordered y x hd hc h
    rw [← neg_sub x y,← neg_sub (pull x) (pull y),norm_neg,inner_neg_left,
      inner_neg_right,neg_neg] at hh
    exact hh

#print axioms vector_secant
end Plummer
end

-- Dominance.lean
/-! At most one equilibrium under the dominant-mass test.
The only bound assumed for the candidate points is containment in the
closed ball of scaled radius D centered at the dominant mass.
-/
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def peak : ℝ := 2/(3*√3)
lemma peak_pos : 0 < peak := by unfold peak; positivity
lemma peak_sq : peak^2 = 4/27 := by
  rw [peak,div_pow,mul_pow,sqrt3sq]; norm_num
lemma mag (x : E) : ‖pull x‖^2 = ‖x‖^2/(1+‖x‖^2)^3 := by
  rw [pull,norm_smul,Real.norm_eq_abs, abs_of_pos (weight_pos _),weight,mul_pow,
    div_pow,one_pow,show (core ‖x‖ ^3)^2=(core ‖x‖^2)^3 by ring,core_sq]
  ring
lemma amplitude (x : E) : ‖pull x‖ ≤ peak := by
  have h : ‖pull x‖^2 ≤ peak^2 := by
    rw [mag,peak_sq]
    apply (div_le_iff₀ (by positivity)).2
    have eq (t : ℝ) : 4*(1+t)^3-27*t=(2*t-1)^2*(t+4) := by ring
    linarith only [eq (‖x‖^2),mul_nonneg (sq_nonneg (2*‖x‖^2-1))
      (show (0:ℝ) ≤ ‖x‖^2+4 by positivity)]
  rw [sq_le_sq,abs_of_nonneg (norm_nonneg _),abs_of_pos peak_pos] at h
  exact h

lemma radial {u ρ : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ ρ) (hρ : ρ < 1/8)
    (hd : ρ*u < 5/4) (hb : u ≤ (4/27)*ρ^2*(1+u)^3) : u < 1/4 := by
  rcases le_total u 2 with h | h
  · have h1 := pow_le_pow_left (show 0 ≤ 1+u by linarith) (show 1+u ≤ 3 by linarith) 3
    have h2 := mul_le_mul (square_lower hr hρ).le h1
      (by positivity) (by norm_num)
    linarith only [hb,h2]
  · have h1 := pow_le_pow_left (show 0 ≤ 1+u by linarith)
      (show 1+u ≤ (3/2)*u by linarith) 3
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
    have h3 := mul_le_mul_of_nonneg_right (square_lower (mul_nonneg hr hu) hd).le hu
    linarith only [h,hb,h2,h3]

def equilibrium (a b : E) (m n : ℝ) (x : E) : Prop :=
  pull x + (m • pull (x-a) + n • pull (x-b)) = 0

lemma localized {a b x : E} {m n D : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : m+n < 1/8) (hd : (m+n)*D^2 < 5/4) (hx : ‖x‖ ≤ D)
    (he : equilibrium a b m n x) : ‖x‖ < 1/2 := by
  have hnorm : ‖pull x‖ ≤ (m+n)*peak := by
    have hh : pull x = -(m • pull (x-a)+n • pull (x-b)) := eq_neg_of_add_eq_zero_left he
    rw [hh,norm_neg,add_mul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm,abs_of_nonneg hn]
    exact add_le_add (mul_le_mul_of_nonneg_left (amplitude _) hm)
      (mul_le_mul_of_nonneg_left (amplitude _) hn)
  have hu := pow_le_pow_left (norm_nonneg _) hnorm 2
  rw [mag,mul_pow,peak_sq] at hu
  have h2 := (div_le_iff₀ (by positivity)).mp hu
  have h3 := (mul_le_mul_of_nonneg_left (pow_le_pow_left (norm_nonneg x) hx 2)
    (add_nonneg hm hn)).trans_lt hd
  have h4 := radial (sq_nonneg ‖x‖) (add_nonneg hm hn) hs h3 (by linarith only [h2])
  nlinarith only [h4]

lemma minor (x y a : E) :
    (-2:ℝ)*‖x-y‖^2 ≤ ⟪pull (x-a) - pull (y-a),x-y⟫ := by
  have h := vector_secant (x-a) (y-a) (c := -2) (Or.inl rfl) (Or.inl rfl)
  rw [sub_sub_sub_cancel_right] at h
  exact h

theorem dominant {a b x y : E} {m n D : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : m+n < 1/8) (hd : (m+n)*D^2 < 5/4) (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D)
    (ex : equilibrium a b m n x) (ey : equilibrium a b m n y) : x = y := by
  have lx := localized hm hn hs hd hx ex
  have ly := localized hm hn hs hd hy ey
  have h := vector_secant x y (c := 1/4) (Or.inr ⟨rfl,lx.le⟩) (Or.inr ⟨rfl,ly.le⟩)
  have ma := mul_le_mul_of_nonneg_left (minor x y a) hm
  have mb := mul_le_mul_of_nonneg_left (minor x y b) hn
  have z : ⟪pull x + (m • pull (x-a) + n • pull (x-b)),x-y⟫ -
      ⟪pull y + (m • pull (y-a) + n • pull (y-b)),x-y⟫ = 0 := by
    unfold equilibrium at ex ey
    rw [ex,ey,sub_self]
  rw [inner_sub_left] at h ma mb
  simp only [inner_add_left,real_inner_smul_left] at z
  by_contra hne
  have hh := mul_lt_mul_of_pos_right hs (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith only [hh,z,h,ma,mb]

#print axioms dominant
end Plummer
end

-- Coordinates.lean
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
end

-- Escape.lean
/-! The algebra at infinity. In this module p₃=(0,0), p₁=(a,0), p₂=(b,c),
with a,c positive. All variables qᵢ are limiting coordinates scaled by
the maximum modulus. The lemma does not assume that the limiting masses
are nonzero, apart from the normalization b₃=1. -/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1200000

lemma sector_re {z : ℂ} (h : inSector z) (hn : z ≠ 0) : 0 < z.re := by
  have hc := cos_pos_of_mem_Ioo (show z.arg ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [h.1,pi_pos],by linarith [h.2,pi_pos]⟩)
  rw [Complex.cos_arg hn] at hc
  have := (lt_div_iff (Complex.abs.pos hn)).mp hc
  simpa using this

lemma same_ray {z w : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hz : inSector z) (hw : inSector w) (e : z^2 = (b:ℂ)*w^2) :
    z = (√b:ℂ)*w := by
  have ee : z^2 = ((√b:ℂ)*w)^2 := by
    rw [e,mul_pow,← Complex.ofReal_pow,sq_sqrt hb]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ee with he|he
  · exact he
  by_cases hn : (√b:ℂ)*w = 0
  · rw [he,hn,neg_zero]
  have hw' : w ≠ 0 := right_ne_zero_of_mul hn
  have hz' : z ≠ 0 := he ▸ neg_ne_zero.mpr hn
  have hp := mul_nonneg (sqrt_nonneg b) (sector_re hw hw').le
  have hx := sector_re hz hz'
  rw [he,Complex.neg_re,Complex.re_ofReal_mul] at hx
  exact (not_lt_of_ge (neg_nonpos.mpr hp) hx).elim

lemma coefficient {q₁ q₂ q₃ : ℂ} {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (s₁ : inSector q₁) (s₂ : inSector q₂) (s₃ : inSector q₃)
    (nonzero : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0)
    (sum : q₁^3+q₂^3+q₃^3=0) :
    q₁^2 - (m:ℂ)*q₃^2 ≠ 0 ∨ q₂^2 - (n:ℂ)*q₃^2 ≠ 0 := by
  by_contra! h
  have e₁ := same_ray hm s₁ s₃ (sub_eq_zero.mp h.1)
  have e₂ := same_ray hn s₂ s₃ (sub_eq_zero.mp h.2)
  have hh : q₃ ≠ 0 := by
    intro hh
    simp [e₁,e₂,hh] at nonzero
  have ha : (√m)^3+(√n)^3+1 > (0:ℝ) := by positivity
  have hv := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (pow_ne_zero 3 hh)
  apply hv
  rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_pow]
  rw [e₁,e₂] at sum
  linear_combination sum

lemma null_line {z : ℂ} {a b : ℝ} (h : 0 < a^2+b^2)
    (e : ((a:ℂ)*z)^2+((b:ℂ)*z)^2 = 0) : z = 0 := by
  by_contra hc
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') (pow_ne_zero 2 hc)
  rw [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
  linear_combination e

lemma null_support {q₁ q₂ q₃ X Y : ℂ} {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (nonzero : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0)
    (sum : q₁^3+q₂^3+q₃^3=0)
    (hx : X=(a:ℂ)*q₁^3+(b:ℂ)*q₂^3) (hy : Y=(c:ℂ)*q₂^3)
    (hnull : X^2+Y^2=0) : q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₃ ≠ 0 := by
  have h12 : ¬ (q₁ = 0 ∧ q₂ = 0) := by
    rintro ⟨h1,h2⟩
    simp [h1,h2] at sum
    simp [h1,h2,sum] at nonzero
  rw [hx,hy] at hnull
  have h1 : q₁ ≠ 0 := by
    intro hn
    simp only [hn,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,zero_add] at hnull
    have h2 := null_line (show 0 < b^2+c^2 by positivity) hnull
    exact h12 ⟨hn,pow_eq_zero h2⟩
  have h2 : q₂ ≠ 0 := by
    intro hn
    have h : ((a:ℂ)*q₁^3)^2+(((0:ℝ):ℂ)*q₁^3)^2=0 := by simpa [hn] using hnull
    exact h1 (pow_eq_zero (null_line (by positivity : 0 < a^2+0^2) h))
  refine ⟨h1,h2,?_⟩
  intro h3
  have e : q₁^3 = -q₂^3 := by
    rw [h3,zero_pow (by decide : (3:ℕ) ≠ 0),add_zero] at sum
    exact eq_neg_of_add_eq_zero_left sum
  rw [e] at hnull
  have h : (((b-a:ℝ):ℂ)*q₂^3)^2+((c:ℂ)*q₂^3)^2=0 := by
    rw [Complex.ofReal_sub]; linear_combination hnull
  exact h2 (pow_eq_zero (null_line (by positivity : 0 < (b-a)^2+c^2) h))

theorem impossible_limit {q₁ q₂ q₃ X Y β τ : ℂ} {a b c m n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (s₁ : inSector q₁) (s₂ : inSector q₂) (s₃ : inSector q₃)
    (nonzero : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0)
    (sum : q₁^3+q₂^3+q₃^3=0)
    (hx : X=(a:ℂ)*q₁^3+(b:ℂ)*q₂^3) (hy : Y=(c:ℂ)*q₂^3)
    (hnull : X^2+Y^2=0)
    (e₁ : q₁^2*(β-2*(a:ℂ)*X)=(m:ℂ)*τ)
    (e₂ : q₂^2*(β-2*((b:ℂ)*X+(c:ℂ)*Y))=(n:ℂ)*τ)
    (e₃ : q₃^2*β=τ) : False := by
  obtain ⟨h1,h2,h3⟩ := null_support ha hc nonzero sum hx hy hnull
  have hp : (m:ℂ)*q₁+(n:ℂ)*q₂+q₃ ≠ 0 := by
    intro hh
    have h := congrArg Complex.re hh
    simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.zero_re] at h
    linarith only [h,mul_nonneg hm (sector_re s₁ h1).le,
      mul_nonneg hn (sector_re s₂ h2).le,sector_re s₃ h3]
  have hτ : τ = 0 := by
    have eq : ((m:ℂ)*q₁+(n:ℂ)*q₂+q₃)*τ=0 := by
      linear_combination β*sum - q₁*e₁ - q₂*e₂ - q₃*e₃ + 2*X*hx + 2*Y*hy - 2*hnull
    exact (mul_eq_zero.mp eq).resolve_left hp
  rw [hτ] at e₃
  have hβ := (mul_eq_zero.mp e₃).resolve_left (pow_ne_zero 2 h3)
  rw [hτ,hβ,mul_zero] at e₁
  have hX : X = 0 := by
    have hq := (mul_eq_zero.mp e₁).resolve_left (pow_ne_zero 2 h1)
    by_contra hne
    exact (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')) hne)
      (by linear_combination -hq)
  rw [hX,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,hy] at hnull
  exact pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
    (pow_ne_zero 3 h2)) hnull

#print axioms coefficient
#print axioms impossible_limit
end Plummer
end

-- Horizon.lean
/-!
Polynomial elimination of the potentially unbounded scalar beta.
It is enough to exclude solutions of three polynomial identities at
u = 0, where u is the inverse cube of the largest coordinate modulus.
For affine input the two equations have the form Aᵢ W² = u Bᵢ.
The third identity is obtained by eliminating W² when u is nonzero.
-/
noncomputable section
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 900000

lemma eliminate_beta {A B C D U W : ℂ} (h : U ≠ 0)
    (e₁ : A * W = U * C) (e₂ : B * W = U * D) : A * D = B * C := by
  apply mul_left_cancel₀ h
  linear_combination B*e₁ - A*e₂

lemma beta_exists {A B C D : ℂ} (nz : A ≠ 0 ∨ B ≠ 0) (h : A*D = B*C) :
    ∃ β : ℂ, A*β=C ∧ B*β=D := by
  rcases nz with hn|hn
  · refine ⟨C/A,mul_div_cancel₀ _ hn,?_⟩
    rw [← mul_div_assoc,← h,mul_div_cancel_left₀ _ hn]
  · refine ⟨D/B,?_,mul_div_cancel₀ _ hn⟩
    rw [← mul_div_assoc,h,mul_div_cancel_left₀ _ hn]

theorem no_horizon {q₁ q₂ q₃ X Y : ℂ} {a b c m n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (s₁ : inSector q₁) (s₂ : inSector q₂) (s₃ : inSector q₃)
    (nonzero : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0)
    (sum : q₁^3+q₂^3+q₃^3=0)
    (hx : X=(a:ℂ)*q₁^3+(b:ℂ)*q₂^3) (hy : Y=(c:ℂ)*q₂^3)
    (h1 : (q₁^2-(m:ℂ)*q₃^2)*(X^2+Y^2)=0)
    (h2 : (q₂^2-(n:ℂ)*q₃^2)*(X^2+Y^2)=0)
    (cross : (q₁^2-(m:ℂ)*q₃^2)*(q₂^2*(2*((b:ℂ)*X+(c:ℂ)*Y))) =
      (q₂^2-(n:ℂ)*q₃^2)*(q₁^2*(2*(a:ℂ)*X))) : False := by
  have h := coefficient hm hn s₁ s₂ s₃ nonzero sum
  obtain ⟨β,e₁,e₂⟩ := beta_exists h cross
  have hz : X^2+Y^2=0 := by
    rcases h with e|e
    · exact (mul_eq_zero.mp h1).resolve_left e
    · exact (mul_eq_zero.mp h2).resolve_left e
  exact impossible_limit (β := β) (τ := q₃^2*β) ha hc hm hn s₁ s₂ s₃ nonzero sum
    hx hy hz (by linear_combination e₁) (by linear_combination e₂) rfl

/-- A scaled equation before the limit, with p₃ at the origin,
P=(X/u,Y/u), and pᵢ=(a,b). Both sides have been multiplied by u². -/
theorem scaled_equation {X Y u q w a b m H : ℂ}
    (h : q^2*((X-u*a)^2+(Y-u*b)^2+H*u^2)=m*w^2*(X^2+Y^2+H*u^2)) :
    (q^2-m*w^2)*(X^2+Y^2)=
      u*(q^2*(2*(a*X+b*Y)-u*(a^2+b^2+H))+m*w^2*u*H) := by
  linear_combination h

#print axioms eliminate_beta
#print axioms scaled_equation
#print axioms no_horizon
end Plummer
end

-- Compact.lean
/-! A compactification by polynomial equations. This gives a uniform
bound on all sector roots over any compact family of normalized triangles.
Our gauge is p₁=(a,0), p₂=(b,c), p₃=(0,0). -/
noncomputable section
open Real Set Metric
namespace Plummer.Compact
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

abbrev Triple := ℂ × ℂ × ℂ

lemma sector_iff (z : ℂ) : inSector z ↔ ‖z‖ ≤ 2*z.re := by
  by_cases hz : z = 0
  · subst z
    simp only [inSector,Complex.arg_zero,norm_zero,Complex.zero_re,mul_zero,le_refl,iff_true]
    constructor <;> linarith [pi_pos]
  rw [inSector,← abs_le,Complex.norm_eq_abs]
  have h1 : |z.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩
  have h2 := Complex.abs.pos hz
  constructor
  · intro h
    have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg)
      (show π/3 ≤ π by linarith [pi_pos]) h
    rw [cos_abs,cos_pi_div_three,Complex.cos_arg hz] at hc
    linarith only [(le_div_iff₀ h2).mp hc]
  · intro h
    by_contra! hh
    have hc := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/3) h1 hh
    rw [cos_abs,cos_pi_div_three,Complex.cos_arg hz] at hc
    linarith only [h,(div_lt_iff h2).mp hc]

lemma sector_closed {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) :
    IsClosed {x | inSector (f x)} := by
  simp_rw [sector_iff]
  exact isClosed_le hf.norm (continuous_const.mul (Complex.continuous_re.comp hf))

variable {X : Type*} [TopologicalSpace X]

structure Family (X : Type*) [TopologicalSpace X] where
  a : X → ℝ
  b : X → ℝ
  c : X → ℝ
  H : X → ℝ
  m : X → ℝ
  n : X → ℝ
  acont : Continuous a
  bcont : Continuous b
  ccont : Continuous c
  hcont : Continuous H
  mcont : Continuous m
  ncont : Continuous n
  apos : ∀ p, 0 < a p
  cpos : ∀ p, 0 < c p
  mnonneg : ∀ p, 0 ≤ m p
  nnonneg : ∀ p, 0 ≤ n p

def U (q : Triple) : ℂ := q.1^3+q.2.1^3+q.2.2^3
lemma U_cont : Continuous U := by unfold U; fun_prop

namespace Family
variable (d : Family X)

def W₁ (p : X) (q : Triple) : ℂ := d.a p * q.1^3 + d.b p * q.2.1^3
def W₂ (p : X) (q : Triple) : ℂ := d.c p * q.2.1^3
def Q (p : X) (q : Triple) : ℂ := d.W₁ p q ^2 + d.W₂ p q ^2
def A₁ (p : X) (q : Triple) : ℂ := q.1^2 - d.m p * q.2.2^2
def A₂ (p : X) (q : Triple) : ℂ := q.2.1^2 - d.n p * q.2.2^2
def B₁ (p : X) (q : Triple) : ℂ :=
  q.1^2 * (2*d.a p*d.W₁ p q - U q *((d.a p:ℂ)^2+d.H p)) +
  d.m p*q.2.2^2*U q*d.H p
def B₂ (p : X) (q : Triple) : ℂ :=
  q.2.1^2 * (2*(d.b p*d.W₁ p q+d.c p*d.W₂ p q) -
    U q *((d.b p:ℂ)^2+(d.c p:ℂ)^2+d.H p)) + d.n p*q.2.2^2*U q*d.H p

def sat : Set (X × Triple) := {v |
    ‖v.2‖ = 1 ∧ inSector v.2.1 ∧ inSector v.2.2.1 ∧ inSector v.2.2.2 ∧
    d.A₁ v.1 v.2 * d.Q v.1 v.2 = U v.2 * d.B₁ v.1 v.2 ∧
    d.A₂ v.1 v.2 * d.Q v.1 v.2 = U v.2 * d.B₂ v.1 v.2 ∧
    d.A₁ v.1 v.2 * d.B₂ v.1 v.2 = d.A₂ v.1 v.2 * d.B₁ v.1 v.2 }

lemma sat_closed : IsClosed d.sat := by
  have h1 := d.acont
  have h2 := d.bcont
  have h3 := d.ccont
  have h4 := d.hcont
  have h5 := d.mcont
  have h6 := d.ncont
  unfold sat
  simp only [Set.setOf_and]
  refine (isClosed_eq (by fun_prop) continuous_const).inter
    ((sector_closed (by fun_prop)).inter ((sector_closed (by fun_prop)).inter
    ((sector_closed (by fun_prop)).inter ((isClosed_eq ?_ ?_).inter
    ((isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_))))))
  all_goals
    simp only [A₁,A₂,B₁,B₂,Q,W₁,W₂,U]
    fun_prop

lemma sat_compact [CompactSpace X] : IsCompact d.sat := by
  apply ((isCompact_univ (X:=X)).prod (isCompact_sphere (0:Triple) 1)).of_isClosed_subset d.sat_closed
  intro x hx
  exact ⟨mem_univ _, by simpa only [Metric.mem_sphere,dist_zero_right] using hx.1⟩

lemma U_ne {p : X} {q : Triple} (hz : (p,q) ∈ d.sat) : U q ≠ 0 := by
  intro hu
  obtain ⟨hn,h1,h2,h3,he,hf,hg⟩ := hz
  have nn : q.1 ≠ 0 ∨ q.2.1 ≠ 0 ∨ q.2.2 ≠ 0 := by
    by_contra! h
    have hq : q = 0 := Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    change ‖q‖ = 1 at hn
    simp [hq] at hn
  change d.A₁ p q * d.Q p q = U q * d.B₁ p q at he
  change d.A₂ p q * d.Q p q = U q * d.B₂ p q at hf
  rw [hu,zero_mul] at he hf
  change d.A₁ p q * d.B₂ p q = d.A₂ p q * d.B₁ p q at hg
  simp only [B₁,B₂,hu,zero_mul,mul_zero,add_zero,sub_zero] at hg
  exact no_horizon (a:=d.a p) (b:=d.b p) (c:=d.c p) (X:=d.W₁ p q) (Y:=d.W₂ p q)
    (d.apos p) (d.cpos p) (d.mnonneg p) (d.nnonneg p)
    h1 h2 h3 nn hu rfl rfl he hf hg

lemma reciprocal_bound [CompactSpace X] : ∃ C : ℝ, ∀ z ∈ d.sat, ‖1 / U z.2‖ ≤ C := by
  apply d.sat_compact.exists_bound_of_continuousOn
  exact continuousOn_const.div (U_cont.comp continuous_snd).continuousOn
    (by rintro ⟨p,q⟩ h;exact d.U_ne h)

end Family
end Plummer.Compact
end

-- Uniform.lean
/-! Uniform boundedness for zeros in the sector, including the limit
of two vanishing masses. This is the compactness lemma in the gauge
p₁=(a,0), p₂=(b,c), p₃=(0,0). -/
noncomputable section
open Real
namespace Plummer.Compact
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

lemma U_scale (r : ℝ) (s : Triple) : U (r • s) = (r:ℂ)^3 * U s := by
  simp only [U,Prod.smul_fst,Prod.smul_snd,Complex.real_smul];ring

lemma sector_scale {s : ℂ} (hs : inSector s) {r : ℝ} (hr : 0 < r) :
    inSector (r • s) := by
  rw [Complex.real_smul,inSector,Complex.arg_real_mul _ hr]
  exact hs

lemma change_scale {X Y q w a b m H : ℂ} (r : ℂ)
    (h : q^2*((X-a)^2+(Y-b)^2+H)=m*w^2*(X^2+Y^2+H)) :
    (r*q)^2*((r^3*X-r^3*a)^2+(r^3*Y-r^3*b)^2+H*(r^3)^2) =
    m*(r*w)^2*((r^3*X)^2+(r^3*Y)^2+H*(r^3)^2) := by
  linear_combination r^8*h

namespace Family
variable {X : Type*} [TopologicalSpace X] (d : Family X)

def root (p : X) (s : Triple) : Prop :=
  U s = 1 ∧ inSector s.1 ∧ inSector s.2.1 ∧ inSector s.2.2 ∧
  s.1^2*((d.W₁ p s-d.a p)^2+d.W₂ p s^2+d.H p)=
    d.m p*s.2.2^2*(d.Q p s+d.H p) ∧
  s.2.1^2*((d.W₁ p s-d.b p)^2+(d.W₂ p s-d.c p)^2+d.H p)=
    d.n p*s.2.2^2*(d.Q p s+d.H p)

lemma W₁_scale (r : ℝ) (s : Triple) (p : X) :
    d.W₁ p (r • s) = (r:ℂ)^3 * d.W₁ p s := by
  simp only [W₁,Prod.smul_fst,Prod.smul_snd,Complex.real_smul];ring

lemma W₂_scale (r : ℝ) (s : Triple) (p : X) :
    d.W₂ p (r • s) = (r:ℂ)^3 * d.W₂ p s := by
  simp only [W₂,Prod.smul_fst,Prod.smul_snd,Complex.real_smul];ring

lemma root_ne {p : X} {s : Triple} (hs : d.root p s) : s ≠ 0 := by
  intro he
  have hz := hs.1
  simp [he,U] at hz

lemma scaled_root {p : X} {s : Triple} (hr : d.root p s) :
    (p,‖s‖⁻¹ • s) ∈ d.sat := by
  have nz := norm_pos_iff.mpr (d.root_ne hr)
  let r := ‖s‖⁻¹
  have hp : 0 < r := inv_pos.mpr nz
  obtain ⟨hu,h1,h2,h3,eq1,eq2⟩ := hr
  have hq : ‖r • s‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hp.le]
    exact inv_mul_cancel₀ nz.ne'
  have hu' : U (r • s) = (r:ℂ)^3 := by rw [U_scale,hu,mul_one]
  have hn : U (r • s) ≠ 0 := by rw [hu']; exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hp.ne')
  have e1 : d.A₁ p (r • s) * d.Q p (r • s) = U (r • s)*d.B₁ p (r • s) := by
    have he := scaled_equation (change_scale (r:ℂ)
      (X:=d.W₁ p s) (Y:=d.W₂ p s) (q:=s.1) (w:=s.2.2)
      (a:=d.a p) (b:=0) (H:=d.H p) (m:=d.m p) (by simpa only [sub_zero,Q] using eq1))
    simp only [B₁,A₁,Q,d.W₁_scale,d.W₂_scale,hu',Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
    linear_combination he
  have e2 : d.A₂ p (r • s) * d.Q p (r • s) = U (r • s)*d.B₂ p (r • s) := by
    have he := scaled_equation (change_scale (r:ℂ)
      (X:=d.W₁ p s) (Y:=d.W₂ p s) (q:=s.2.1) (w:=s.2.2)
      (a:=d.b p) (b:=d.c p) (H:=d.H p) (m:=d.n p) eq2)
    simp only [B₂,A₂,Q,d.W₁_scale,d.W₂_scale,hu',Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
    linear_combination he
  exact ⟨hq,sector_scale h1 hp,sector_scale h2 hp,sector_scale h3 hp,
    e1,e2,eliminate_beta hn e1 e2⟩

theorem uniform_bound [CompactSpace X] :
    ∃ C : ℝ, ∀ p : X, ∀ s : Triple, d.root p s → ‖s‖ ≤ C := by
  obtain ⟨B,hB⟩ := d.reciprocal_bound
  refine ⟨max 1 B,?_⟩
  intro p s hs
  have h := hB _ (d.scaled_root hs)
  change ‖1 / U (‖s‖⁻¹ • s)‖ ≤ B at h
  rw [U_scale,hs.1,mul_one,Complex.ofReal_inv,inv_pow,one_div,inv_inv,
    norm_pow,Complex.norm_eq_abs,Complex.abs_of_nonneg (norm_nonneg s)] at h
  rcases le_or_gt ‖s‖ 1 with h₁|h₁
  · exact le_max_of_le_left h₁
  apply le_max_of_le_right
  have h₂ : 1 ≤ ‖s‖^2 := by nlinarith
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg s)]
    : ‖s‖ ≤ ‖s‖^3) h

#print axioms uniform_bound
end Family
end Plummer.Compact
end

-- Nonzero.lean
/-! No vanishing common multiplier in the affine chart.
Also the homogeneous equations have no common point on s₃=0.
-/
noncomputable section
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Even on a complex affine line, two equal squared distances force
the midpoint, whose softened squared distance is positive. -/
lemma two_support {x y : ℂ} {d H : ℝ} (hd : 0 < d) (hh : 0 < H)
    (hs : x+y=1)
    (e₁ : x*((H:ℂ)+d*y^2)=0) (e₂ : y*((H:ℂ)+d*x^2)=0) : False := by
  have hn : (H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hm : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  rcases mul_eq_zero.mp e₁ with h|h
  · rw [h,zero_add] at hs
    rw [h,hs] at e₂; simp [hn] at e₂
  rcases mul_eq_zero.mp e₂ with g|g
  · rw [g,add_zero] at hs
    rw [g] at h; simp [hn] at h
  have hy : y=1/2 := by
    apply mul_left_cancel₀ hm
    linear_combination (h - g + (d:ℂ)*(1-y+x)*hs)/2
  rw [hy] at h
  have ht : H + d*(1/2)^2 > 0 := by positivity
  apply (Complex.ofReal_ne_zero.mpr ht.ne')
  push_cast; exact h

lemma three_support {X Y : ℂ} {a b c H : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hh : 0 < H)
    (e₁ : (X-a)^2+Y^2+H=0)
    (e₂ : (X-b)^2+(Y-c)^2+H=0)
    (e₃ : X^2+Y^2+H=0) : False := by
  have hx : X = (a:ℂ)/2 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
    linear_combination (e₃-e₁)/2
  have hy : (c:ℂ)*Y = ((b:ℂ)^2+(c:ℂ)^2-(a:ℂ)*b)/2 := by
    linear_combination (e₃-e₂)/2 - (b:ℂ)*hx
  have hn : 0 < (c*(a/2))^2 + ((b^2+c^2-a*b)/2)^2 + c^2*H := by positivity
  apply Complex.ofReal_ne_zero.mpr hn.ne'
  push_cast
  rw [← hx,← hy]
  linear_combination (c:ℂ)^2*e₃

lemma no_zero_multiplier {u v w : ℂ} {a b c H : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hh : 0 < H) (hs : u+v+w=1)
    (e₁ : u*(((a:ℂ)*u+b*v-a)^2+((c:ℂ)*v)^2+H)=0)
    (e₂ : v*(((a:ℂ)*u+b*v-b)^2+((c:ℂ)*v-c)^2+H)=0)
    (e₃ : w*(((a:ℂ)*u+b*v)^2+((c:ℂ)*v)^2+H)=0) : False := by
  by_cases hu : u=0
  · subst u
    apply two_support (x:=v) (y:=w) (show 0 < b^2+c^2 by positivity) hh
      (by simpa using hs)
    · push_cast
      rw [show w=1-v by linear_combination hs]
      linear_combination e₂
    · push_cast
      linear_combination e₃
  by_cases hv : v=0
  · subst v
    apply two_support (x:=u) (y:=w) (show 0 < a^2 by positivity) hh
      (by simpa using hs)
    · push_cast
      rw [show w=1-u by linear_combination hs]
      linear_combination e₁
    · push_cast
      linear_combination e₃
  by_cases hw : w=0
  · subst w
    apply two_support (x:=u) (y:=v) (show 0 < (a-b)^2+c^2 by positivity) hh
      (by simpa using hs)
    · push_cast
      have he : u=1-v := by linear_combination hs
      rw [he] at e₁ ⊢
      linear_combination e₁
    · push_cast
      have he : v=1-u := by linear_combination hs
      rw [he] at e₂ ⊢
      linear_combination e₂
  exact three_support (b:=b) (X:=(a:ℂ)*u+b*v) (Y:=(c:ℂ)*v) ha hc hh
    ((mul_eq_zero.mp e₁).resolve_left hu) ((mul_eq_zero.mp e₂).resolve_left hv)
    ((mul_eq_zero.mp e₃).resolve_left hw)

lemma line_at_infinity {s t : ℂ} {d H : ℝ} (hd : 0 < d) (hh : 0 < H)
    (hn : s ≠ 0 ∨ t ≠ 0)
    (h₁ : s^2*((d:ℂ)*(t^3)^2 + H*(s^3+t^3)^2)=0)
    (h₂ : t^2*((d:ℂ)*(s^3)^2 + H*(s^3+t^3)^2)=0) : False := by
  have hm : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hp : (H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rcases mul_eq_zero.mp h₁ with z|e
  · have h := (hn.resolve_left (not_not.mpr (pow_eq_zero z)))
    simp [pow_eq_zero z,h,hp] at h₂
  rcases mul_eq_zero.mp h₂ with z|f
  · have h := (hn.resolve_right (not_not.mpr (pow_eq_zero z)))
    simp [pow_eq_zero z,h,hp] at h₁
  have hs : (t^3)^2=(s^3)^2 := by
    apply mul_left_cancel₀ hm
    linear_combination e-f
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
  · rw [he] at e
    have hpos : (0:ℝ) < d + 4*H := by positivity
    have h0 : ((d+4*H:ℝ):ℂ)*(s^3)^2=0 := by push_cast;linear_combination e
    have hsn := pow_eq_zero (pow_eq_zero ((mul_eq_zero.mp h0).resolve_left
      (Complex.ofReal_ne_zero.mpr hpos.ne')))
    have htn : t=0 := pow_eq_zero (by rw [he,hsn];norm_num : t^3=0)
    exact hn.elim (fun h => h hsn) (fun h => h htn)
  · have h0 : (d:ℂ)*(s^3)^2=0 := by rw [he] at f;simpa using f
    have hsn := pow_eq_zero (pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hm))
    have htn : t=0 := pow_eq_zero (by rw [he,hsn];norm_num : t^3=0)
    exact hn.elim (fun h => h hsn) (fun h => h htn)

#print axioms no_zero_multiplier
#print axioms line_at_infinity
end Plummer
end

-- Start.lean
/-! The singular limit at the equilateral triangle of side two.
A and B are the first two barycentric coordinates. The third is 1-A-B.
The active equations listed here have at most seven different solutions.
-/
noncomputable section
open Real
namespace Plummer.Start
set_option autoImplicit false
set_option maxHeartbeats 800000

def r₁ (A B : ℂ) := 1+(1+B-A)^2+3*(1-A-B)^2
def r₂ (A B : ℂ) := 1+(B-A-1)^2+3*(1-A-B)^2
def r₃ (A B : ℂ) := 1+(B-A)^2+3*(A+B)^2

def c : ℂ := Complex.I/2
def d : ℂ := Complex.I*(√(2/3:ℝ):ℂ)

lemma c2 : c^2 = -(1/4:ℂ) := by
  rw [c,div_pow,Complex.I_sq]; norm_num
lemma d2 : d^2 = -(2/3:ℂ) := by
  rw [d,mul_pow,Complex.I_sq,← Complex.ofReal_pow,sq_sqrt (by norm_num)]
  norm_num

lemma on_axis {A : ℂ} (h : 1+4*(1-A)^2=0) : A=1+c ∨ A=1-c := by
  have e : (A-1)^2 = c^2 := by
    rw [c2]; linear_combination h/4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he|he
  · left;linear_combination he
  · right;linear_combination he

lemma both {A B : ℂ} (h1 : r₁ A B=0) (h2 : r₂ A B=0) :
    A=B ∧ (A=(1+d)/2 ∨ A=(1-d)/2) := by
  unfold r₁ at h1
  unfold r₂ at h2
  have e : A=B := by linear_combination (h2-h1)/4
  refine ⟨e,?_⟩
  rw [← e] at h1
  have hx : (2*A-1)^2=d^2 := by rw [d2]; linear_combination h1/3
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with he|he
  · left;linear_combination he/2
  · right;linear_combination he/2

def slots : Fin 7 → ℂ × ℂ :=
  ![(0,0),(1+c,0),(1-c,0),(0,1+c),(0,1-c),
    ((1+d)/2,(1+d)/2),((1-d)/2,(1-d)/2)]

theorem seven_slots {A B : ℂ}
    (h1 : A * r₁ A B=0) (h2 : B * r₂ A B=0) :
    ∃ i : Fin 7, (A,B)=slots i := by
  rcases mul_eq_zero.mp h1 with ea|ea <;> rcases mul_eq_zero.mp h2 with eb|eb
  · subst A; subst B; exact ⟨0,rfl⟩
  · subst A
    unfold r₂ at eb
    have h : 1+4*(1-B)^2=0 := by linear_combination eb
    rcases on_axis h with hh|hh
    · subst B;exact ⟨3,rfl⟩
    · subst B;exact ⟨4,rfl⟩
  · subst B
    unfold r₁ at ea
    have h : 1+4*(1-A)^2=0 := by linear_combination ea
    rcases on_axis h with hh|hh
    · subst A;exact ⟨1,rfl⟩
    · subst A;exact ⟨2,rfl⟩
  · obtain ⟨he,hq⟩ := both ea eb
    subst B
    rcases hq with hq|hq
    · subst A;exact ⟨5,rfl⟩
    · subst A;exact ⟨6,rfl⟩

lemma single_regular {A : ℂ} (h : 1+4*(1-A)^2=0) :
    8*(A-1) ≠ 0 ∧ 1-A ≠ 0 ∧ 1+4*A^2 ≠ 0 ∧ 1+(1+A)^2+3*(1-A)^2 ≠ 0 := by
  have z : A ≠ 1 := by intro e; rw [e] at h; norm_num at h
  refine ⟨mul_ne_zero (by norm_num) (sub_ne_zero.mpr z), sub_ne_zero.mpr z.symm,?_,?_⟩
  · intro t
    have hv : A=1/2 := by linear_combination (t-h)/8
    rw [hv] at h; norm_num at h
  · intro t
    have hv : A=0 := by linear_combination (t-h)/4
    rw [hv] at h; norm_num at h

/-- The diagonal case A=B. The determinant is for the two active
distance equations expressed in A,B. -/
lemma double_regular {A : ℂ} (h : r₁ A A=0) :
    (1-2*A) ≠ 0 ∧ r₃ A A ≠ 0 ∧
    (-2-6*(1-2*A))*(-2-6*(1-2*A)) -
      (2-6*(1-2*A))*(2-6*(1-2*A)) ≠ 0 := by
  unfold r₁ at h
  have hq : A ≠ 1/2 := by intro e; rw [e] at h; norm_num at h
  refine ⟨?_,?_,?_⟩
  · intro e;apply hq;linear_combination -e/2
  · unfold r₃
    intro e
    have hf : A = 1/3 := by linear_combination (e-h)/12
    rw [hf] at h; norm_num at h
  · intro e;apply hq;linear_combination -e/96

lemma unique_square {z w : ℂ} (hz : inSector z) (hw : inSector w)
    (h : z^2=w^2) : z=w := by
  have he : z^2 = ((1:ℝ):ℂ)*w^2 := by simpa using h
  simpa using same_ray (by norm_num) hz hw he

lemma unique_cube {z w : ℂ} (hz : inSector z) (hw : inSector w)
    (h : z^3=w^3) (hc : (z^3).im ≠ 0) : z=w := by
  have nz : z ≠ 0 := by
    intro he;apply hc;simp [he]
  have nw : w ≠ 0 := by
    intro he;apply hc;rw [h,he];simp
  have hn : (w^3).im ≠ 0 := by rw [← h]; exact hc
  have h1 := cube_arg nz hz hc
  rw [h,cube_arg nw hw hn] at h1
  have ha : z.arg=w.arg := by linarith
  have habs := congrArg Complex.abs h
  rw [Complex.abs_pow,Complex.abs_pow] at habs
  have eq : Complex.abs z = Complex.abs w := by
    rcases lt_trichotomy (Complex.abs z) (Complex.abs w) with h'|h'|h'
    · linarith only [cmp_cube (Complex.abs.pos nz) h',habs]
    · exact h'
    · linarith only [cmp_cube (Complex.abs.pos nw) h',habs]
  have heq := (Complex.arg_eq_arg_iff nz nw).mp ha
  rwa [eq,div_self (Complex.ofReal_ne_zero.mpr (Complex.abs.pos nw).ne'),one_mul] at heq

#print axioms seven_slots
#print axioms single_regular
#print axioms double_regular
#print axioms unique_square
#print axioms unique_cube
end Plummer.Start
end

-- Sharp.lean
/-! Equilateral construction. Lengths are doubled from the manuscript,
so that the core radius is one and the circumradius is two. -/
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace Plummer.Sharp
set_option autoImplicit false
set_option maxHeartbeats 1000000

def A (s : ℝ) := 5-8*s+4*s^2
def B (s : ℝ) := 5+4*s+4*s^2
def P (s : ℝ) := (1-s)^2 * B s^3 - (1+2*s)^2 * A s^3

lemma AP (s : ℝ) : 0 < A s := by unfold A; nlinarith [sq_nonneg (1-s)]
lemma BP (s : ℝ) : 0 < B s := by unfold B; nlinarith [sq_nonneg (1+2*s)]
lemma poly : Continuous P := by unfold P A B; fun_prop

theorem two_intervals : (∃ s : ℝ, -1/2 ≤ s ∧ s ≤ -1/8 ∧ P s = 0) ∧
    (∃ t : ℝ, 1/4 ≤ t ∧ t ≤ 1 ∧ P t = 0) := by
  have h₁ : 0 ∈ Set.Icc (P (-1/8)) (P (-1/2)) := by
    constructor <;> norm_num [P,A,B]
  have h₂ : 0 ∈ Set.Icc (P 1) (P (1/4)) := by
    constructor <;> norm_num [P,A,B]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ)/2 ≤ -1/8)
    poly.continuousOn h₁
  obtain ⟨t,ht,hf⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/4 ≤ 1)
    poly.continuousOn h₂
  exact ⟨⟨s,hs.1,hs.2,he⟩,⟨t,ht.1,ht.2,hf⟩⟩

lemma unsquare {s : ℝ} (h1 : -1/2 ≤ s) (h2 : s ≤ 1) (h : P s = 0) :
    (1-s)/power32 (A s) = (1+2*s)/power32 (B s) := by
  have hx := power_pos (AP s)
  have hy := power_pos (BP s)
  apply (div_eq_div_iff hx.ne' hy.ne').mpr
  have e : ((1-s)*power32 (B s))^2 = ((1+2*s)*power32 (A s))^2 := by
    rw [mul_pow,mul_pow,power_sq (BP s),power_sq (AP s)]
    exact sub_eq_zero.mp h
  have he := sq_eq_sq_iff_eq_or_eq_neg.mp e
  rcases he with he | he
  · exact he
  · linarith only [he,mul_nonneg (by linarith : 0 ≤ 1-s) hy.le,
      mul_nonneg (by linarith : 0 ≤ 1+2*s) hx.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def balance (p q r x : E) : Prop := pull (x-p) + pull (x-q) + pull (x-r) = 0

omit [InnerProductSpace ℝ E] in
lemma unit_weight {x : E} : weight ‖x‖ = 1 / power32 (1+‖x‖^2) := by
  have he : (core ‖x‖)^3 = power32 (1+‖x‖^2) := by
    rw [pow_succ,core_sq,power32]; rfl
  rw [weight,he]

lemma norm_data (p q : E) (s : ℝ) (hp : ‖p‖=2) (hq : ‖q‖=2) (hpq : ⟪p,q⟫ = -2) :
    1+‖s • p - q‖^2 = B s := by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    hp,hq,hpq,B];ring

lemma on_line (p q r : E) {s : ℝ} (hp : ‖p‖=2) (hq : ‖q‖=2) (hr : ‖r‖=2)
    (hpq : ⟪p,q⟫ = -2) (hpr : ⟪p,r⟫ = -2) (hb : p+q+r=0)
    (h1 : -1/2 ≤ s) (h2 : s ≤ 1) (h : P s=0) : balance p q r (s • p) := by
  have ha : 1+‖s • p - p‖^2 = A s := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hp,A]; ring
  have hh := unsquare h1 h2 h
  have he : (1 / power32 (A s))*(s-1)+(1 / power32 (B s))*(1+2*s) = 0 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    rw [one_mul,one_mul,show s-1= -(1-s) by ring,neg_div,hh];ring
  have hre : r= -(p+q) := eq_neg_of_add_eq_zero_right hb
  unfold balance pull
  rw [unit_weight,unit_weight,unit_weight,ha,norm_data p q s hp hq hpq,norm_data p r s hp hr hpr]
  rw [hre]
  calc
    _ = ((1 / power32 (A s))*(s-1)+(1 / power32 (B s))*(1+2*s)) • p := by module
    _ = 0 := by rw [he,zero_smul]

theorem three_axes (p q r : E) (hp : ‖p‖=2) (hq : ‖q‖=2) (hr : ‖r‖=2)
    (hpq : ⟪p,q⟫ = -2) (hpr : ⟪p,r⟫ = -2) (hqr : ⟪q,r⟫ = -2) (hb : p+q+r=0) :
    balance p q r 0 ∧
    ∃ s t : ℝ, s < 0 ∧ 0 < t ∧
      (∀ z : ℝ, z=s ∨ z=t → balance p q r (z • p) ∧ balance p q r (z • q) ∧
        balance p q r (z • r)) := by
  have hc := on_line p q r (s:=0) hp hq hr hpq hpr hb (by norm_num) (by norm_num)
    (by norm_num [P,A,B])
  rw [zero_smul] at hc
  obtain ⟨⟨s,h1,h2,h3⟩,⟨t,h4,h5,h6⟩⟩ := two_intervals
  refine ⟨hc,s,t,by linarith,by linarith,?_⟩
  intro z hz
  have h : -1/2 ≤ z ∧ z ≤ 1 ∧ P z=0 := by
    rcases hz with h | h
    · exact ⟨by linarith,by linarith,by rwa [h]⟩
    · exact ⟨by linarith,by linarith,by rwa [h]⟩
  have hh := on_line q p r hq hp hr (by rw [real_inner_comm,hpq]) hqr
    (by rw [add_comm q p,hb]) h.1 h.2.1 h.2.2
  have hj := on_line r p q hr hp hq (by rw [real_inner_comm,hpr])
    (by rw [real_inner_comm,hqr]) (by rw [add_assoc,add_comm r,hb]) h.1 h.2.1 h.2.2
  refine ⟨on_line p q r hp hq hr hpq hpr hb h.1 h.2.1 h.2.2,?_,?_⟩
  · unfold balance at hh ⊢
    rwa [add_comm (pull (z • q-p)) (pull (z • q-q))]
  · unfold balance at hj ⊢
    rw [add_assoc] at hj
    rw [add_comm]; exact hj

#print axioms three_axes
end Plummer.Sharp
end

-- Seven.lean
/-! An explicit configuration attaining at least seven distinct points. -/
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace Plummer.Sharp
set_option autoImplicit false
set_option maxHeartbeats 1500000

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inner_eq (p q r : E) (hp : ‖p‖=2) (hq : ‖q‖=2) (hr : ‖r‖=2)
    (h : p+q+r=0) : ⟪p,q⟫ = -2 := by
  have e := norm_add_sq_real p q
  rw [eq_neg_of_add_eq_zero_left h,norm_neg,hp,hq,hr] at e
  linarith

lemma distinct (p q : E) (hp : ‖p‖=2) (hq : ‖q‖=2) (h : ⟪p,q⟫ = -2)
    {s : ℝ} (t : ℝ) (hs : s ≠ 0) : s • p ≠ t • q := by
  intro eq
  have eq1 := congrArg (fun z : E => ⟪z,p⟫) eq
  have eq2 := congrArg (fun z : E => ⟪z,q⟫) eq
  have h' : ⟪q,p⟫=(-2:ℝ) := by rw [real_inner_comm,h]
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq,hp,hq,h,h'] at eq1 eq2
  apply hs
  linarith

lemma seven_for_triangle (p q r : E) (hp : ‖p‖=2) (hq : ‖q‖=2) (hr : ‖r‖=2)
    (hb : p+q+r=0) :
    ∃ S : Finset E, S.card=7 ∧ ∀ x ∈ S, balance p q r x := by
  classical
  have hpq := inner_eq p q r hp hq hr hb
  have hpr := inner_eq p r q hp hr hq (by rw [add_right_comm,hb])
  have hqr := inner_eq q r p hq hr hp (by rw [add_comm (q+r),← add_assoc,hb])
  obtain ⟨h0,s,t,hs,ht,h⟩ := three_axes p q r hp hq hr hpq hpr hqr hb
  obtain ⟨sp,sq,sr⟩ := h s (Or.inl rfl)
  obtain ⟨tp,tq,tr⟩ := h t (Or.inr rfl)
  have hn (z : E) (hz : ‖z‖ = 2) : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
  have pn := hn p hp
  have qn := hn q hq
  have rn := hn r hr
  have s0 := hs.ne
  have t0 := ht.ne'
  have st : s ≠ t := (hs.trans ht).ne
  have same (z : E) (hz : z ≠ 0) : s • z ≠ t • z := by
    intro e
    have he : (s-t) • z = 0 := by rw [sub_smul,e,sub_self]
    exact (smul_ne_zero (sub_ne_zero.mpr st) hz) he
  let L : List E := [s • p,t • p,s • q,t • q,s • r,t • r,0]
  have nodup : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      List.nodup_nil,not_false_eq_true,and_true]
    refine ⟨⟨same p pn, distinct p q hp hq hpq s s0, distinct p q hp hq hpq t s0,
      distinct p r hp hr hpr s s0, distinct p r hp hr hpr t s0, smul_ne_zero s0 pn⟩,
      ⟨distinct p q hp hq hpq s t0,distinct p q hp hq hpq t t0,distinct p r hp hr hpr s t0,
      distinct p r hp hr hpr t t0,smul_ne_zero t0 pn⟩,⟨same q qn,distinct q r hq hr hqr s s0,
      distinct q r hq hr hqr t s0,smul_ne_zero s0 qn⟩,⟨distinct q r hq hr hqr s t0,
      distinct q r hq hr hqr t t0,smul_ne_zero t0 qn⟩,⟨same r rn,smul_ne_zero s0 rn⟩,
      smul_ne_zero t0 rn⟩
  refine ⟨L.toFinset,?_,?_⟩
  · rw [List.toFinset_card_of_nodup nodup];rfl
  · intro x hx
    simp only [L,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end

def P₁ : ℂ := ⟨2,0⟩
def P₂ : ℂ := ⟨-1,√3⟩
def P₃ : ℂ := ⟨-1,-√3⟩

lemma c_norm (x : ℂ) (h : x.re^2+x.im^2=4) : ‖x‖=2 := by
  have hh : ‖x‖^2=4 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
    simpa [pow_two] using h
  nlinarith [norm_nonneg x]

theorem seven_distinct : ∃ S : Finset ℂ, S.card=7 ∧ ∀ x ∈ S, balance P₁ P₂ P₃ x := by
  apply seven_for_triangle
  · apply c_norm; norm_num [P₁]
  · apply c_norm; norm_num [P₂,sqrt3sq]
  · apply c_norm; norm_num [P₃,neg_sq,sqrt3sq]
  · apply Complex.ext <;> norm_num [P₁,P₂,P₃]

#print axioms seven_distinct
end Plummer.Sharp
end

-- Triangle.lean
/-! Intrinsic side coordinates. The letters a,b,c denote squared
opposite sides. The three positive factors m,n,o have physical masses
power32 m, power32 n, power32 o. No reference side or center is fixed. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1400000

def R (H a b c : ℝ) (v w : ℂ) : ℂ :=
  H + c*v^2 + b*w^2 + ((b:ℂ)+c-a)*v*w

lemma R_flip (H a b c : ℝ) (v w : ℂ) : R H a c b w v = R H a b c v w := by
  unfold R;ring

lemma R_conj (H a b c : ℝ) (v w : ℂ) :
    R H a b c (conj v) (conj w) = conj (R H a b c v w) := by simp [R]

structure Triangle where
  H : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  m : ℝ
  n : ℝ
  o : ℝ
  hp : 0 < H
  ap : 0 < a
  bp : 0 < b
  cp : 0 < c
  mp : 0 < m
  np : 0 < n
  op : 0 < o
  area : 0 < 4*a*b-(a+b-c)^2

def test (H D m n o : ℝ) : Prop :=
  (power32 n+power32 o)/power32 m < 1/8 ∧
  (power32 n+power32 o)/power32 m * D < (5/4)*H

lemma test_comm (H D m n o : ℝ) : test H D m n o = test H D m o n := by
  unfold test;rw [add_comm (power32 n)]

namespace Triangle
variable (d : Triangle)

def cycle : Triangle :=
  ⟨d.H,d.b,d.c,d.a,d.n,d.o,d.m,d.hp,d.bp,d.cp,d.ap,d.np,d.op,d.mp,
    by linarith only [d.area]⟩
def swap : Triangle :=
  ⟨d.H,d.a,d.c,d.b,d.m,d.o,d.n,d.hp,d.ap,d.cp,d.bp,d.mp,d.op,d.np,
    by linarith only [d.area]⟩

def diam := max d.a (max d.b d.c)
def equalSides : Prop := d.a = d.b ∧ d.b = d.c
def strong : Prop := test d.H d.diam d.m d.n d.o ∨ test d.H d.diam d.n d.o d.m ∨
  test d.H d.diam d.o d.m d.n
def conclusion : Prop := ¬d.equalSides ∧ d.strong

lemma cycle_back : d.cycle.conclusion → d.conclusion := by
  have hd : d.cycle.diam = d.diam := by simp only [cycle,diam,max_assoc,max_comm,max_left_comm]
  unfold conclusion equalSides strong
  rw [hd]
  change (¬(d.b = d.c ∧ d.c = d.a) ∧ _) → _
  rintro ⟨h,h'⟩
  refine ⟨fun e => h ⟨e.2,(e.1.trans e.2).symm⟩,?_⟩
  exact h'.elim (fun j => Or.inr (Or.inl j))
    (fun k => k.elim (fun l => Or.inr (Or.inr l)) Or.inl)

lemma swap_back : d.swap.conclusion → d.conclusion := by
  have hd : d.swap.diam = d.diam := by simp only [swap,diam,max_comm,max_left_comm,max_assoc]
  unfold conclusion equalSides strong
  rw [hd]
  rintro ⟨h,hm|hn|ho⟩
  · exact ⟨fun e => h ⟨e.1.trans e.2,e.2.symm⟩,Or.inl ((test_comm _ _ _ _ _).mp hm)⟩
  · exact ⟨fun e => h ⟨e.1.trans e.2,e.2.symm⟩,Or.inr (Or.inr ((test_comm _ _ _ _ _).mp hn))⟩
  · exact ⟨fun e => h ⟨e.1.trans e.2,e.2.symm⟩,Or.inr (Or.inl ((test_comm _ _ _ _ _).mp ho))⟩

structure Root (p : Triangle) where
  s : ℂ
  t : ℂ
  u : ℂ
  K : ℂ
  ss : inSector s
  st : inSector t
  su : inSector u
  sum : s^3+t^3+u^3 = 1
  e₁ : s^2 * R p.H p.a p.b p.c (t^3) (u^3) = (p.m:ℂ)*K
  e₂ : t^2 * R p.H p.b p.c p.a (u^3) (s^3) = (p.n:ℂ)*K
  e₃ : u^2 * R p.H p.c p.a p.b (s^3) (t^3) = (p.o:ℂ)*K

lemma sec_conj {z : ℂ} (hs : inSector z) : inSector (conj z) := by
  rw [Compact.sector_iff,Complex.norm_eq_abs,Complex.abs_conj,Complex.conj_re]
  rwa [Compact.sector_iff,Complex.norm_eq_abs] at hs

namespace Root
variable {d} (q : Root d)

def cycle : Root d.cycle :=
  ⟨q.t,q.u,q.s,q.K,q.st,q.su,q.ss,by linear_combination q.sum,q.e₂,q.e₃,q.e₁⟩

def swap : Root d.swap where
  s := q.s
  t := q.u
  u := q.t
  K := q.K
  ss := q.ss
  st := q.su
  su := q.st
  sum := by linear_combination q.sum
  e₁ := by simp only [Triangle.swap,R_flip d.H d.a d.b d.c (q.t^3) (q.u^3),q.e₁]
  e₂ := by simp only [Triangle.swap,R_flip d.H d.c d.a d.b (q.s^3) (q.t^3),q.e₃]
  e₃ := by simp only [Triangle.swap,R_flip d.H d.b d.c d.a (q.u^3) (q.s^3),q.e₂]

def reflect : Root d where
  s := conj q.s
  t := conj q.t
  u := conj q.u
  K := conj q.K
  ss := sec_conj q.ss
  st := sec_conj q.st
  su := sec_conj q.su
  sum := by simpa using congrArg (fun z : ℂ => conj z) q.sum
  e₁ := by simpa [R] using congrArg (fun z : ℂ => conj z) q.e₁
  e₂ := by simpa [R] using congrArg (fun z : ℂ => conj z) q.e₂
  e₃ := by simpa [R] using congrArg (fun z : ℂ => conj z) q.e₃

end Root
end Triangle
end Plummer
end

-- Intrinsic.lean
/-! No vanishing multiplier. All claims in this file are in squared
side coordinates, including the support and circumcenter calculations. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1700000

lemma circum {a b c H : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < H) (ar : 0 < 4*a*b-(a+b-c)^2)
    {u v w : ℂ} (hs : u+v+w=1)
    (e₁ : R H a b c v w = 0)
    (e₂ : R H b c a w u = 0)
    (e₃ : R H c a b u v = 0) : False := by
  rw [show w=1-u-v by linear_combination hs] at e₁ e₂
  unfold R at e₁ e₂ e₃
  let k : ℂ := (a:ℂ)+b-c
  let Δ : ℂ := 4*(a:ℂ)*b-k^2
  have h₁ : 2*(b:ℂ)*u+k*v=b := by dsimp only [k]; linear_combination e₃-e₁
  have h₂ : k*u+2*(a:ℂ)*v=a := by dsimp only [k]; linear_combination e₃-e₂
  have h₃ : 2*(H:ℂ)+b*u+a*v=0 := by
    dsimp only [k] at h₁ h₂
    linear_combination 2*e₃-u*h₁-v*h₂
  have hu : Δ*u=(a:ℂ)*(2*b-k) := by
    dsimp only [Δ];linear_combination 2*(a:ℂ)*h₁-k*h₂
  have hv : Δ*v=(b:ℂ)*(2*a-k) := by
    dsimp only [Δ];linear_combination 2*(b:ℂ)*h₂-k*h₁
  have hp : 0 < H * (4*a*b-(a+b-c)^2)+a*b*c := by positivity
  apply Complex.ofReal_ne_zero.mpr hp.ne'
  push_cast
  dsimp only [Δ,k] at hu hv
  linear_combination ((4*(a:ℂ)*b-((a:ℂ)+b-c)^2)*h₃-(b:ℂ)*hu-(a:ℂ)*hv)/2

namespace Root
variable {d : Triangle} (q : Root d)

lemma nz_left (hk : q.K=0) (hs : q.s=0) : False := by
  have e₂ := q.e₂
  have e₃ := q.e₃
  simp only [R,hs,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_mul,add_zero,
    hk] at e₂ e₃
  apply two_support d.ap d.hp (x:=q.t^3) (y:=q.u^3) (by simpa [hs] using q.sum)
  · linear_combination q.t*e₂
  · linear_combination q.u*e₃

theorem nz : q.K ≠ 0 := by
  intro hk
  have ns := pow_ne_zero 2 (fun z => q.nz_left hk z)
  have nt := pow_ne_zero 2 (fun z => q.cycle.nz_left hk z)
  have nu := pow_ne_zero 2 (fun z => q.cycle.cycle.nz_left hk z)
  have e₁ := q.e₁
  have e₂ := q.e₂
  have e₃ := q.e₃
  rw [hk,mul_zero] at e₁ e₂ e₃
  exact circum d.ap d.bp d.cp d.hp d.area q.sum
    ((mul_eq_zero.mp e₁).resolve_left ns) ((mul_eq_zero.mp e₂).resolve_left nt)
    ((mul_eq_zero.mp e₃).resolve_left nu)

lemma ns : q.s ≠ 0 := by
  intro h
  have e := q.e₁
  rw [h,zero_pow (by decide),zero_mul] at e
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr d.mp.ne') q.nz e.symm

lemma nt : q.t ≠ 0 := q.cycle.ns
lemma nu : q.u ≠ 0 := q.cycle.cycle.ns

end Root

lemma point_real {a b c H : ℝ} (hb : 0 < b) (hh : 0 < H)
    (ar : 0 < 4*b*c-(b+c-a)^2)
    {v w : ℂ} (hv : v.im=0) (hw : w.im=0) :
    ∃ r : ℝ, 0 < r ∧ R H a b c v w = (r:ℂ) := by
  refine ⟨H+c*v.re^2+b*w.re^2+(b+c-a)*v.re*w.re,?_,?_⟩
  · apply pos_of_mul_pos_right _ (show 0 ≤ 4*b by positivity)
    linarith only [mul_pos (show 0 < 4*b by positivity) hh, mul_nonneg ar.le (sq_nonneg v.re),
      sq_nonneg (2*b*w.re+(b+c-a)*v.re)]
  · have h₁ : (v.re:ℂ) = v := Complex.ext rfl (by simpa using hv.symm)
    have h₂ : (w.re:ℂ) = w := Complex.ext rfl (by simpa using hw.symm)
    unfold R
    push_cast
    rw [h₁,h₂]

#print axioms Root.nz
end Plummer.Triangle
end

-- Cut.lean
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
end

-- Similarity.lean
/-! An explicit real similarity built from squared sides and the imaginary
barycentric coordinate. It takes the complex point to (i,0). -/
noncomputable section
open Real
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1800000

lemma rescaled {H a b c L x y v w z k : ℝ} {A B C : ℂ}
    (hl : 0 < L)
    (ha : a=L*((v-z)^2+(w-k)^2))
    (hb : b=L*((z-x)^2+(k-y)^2))
    (hc : c=L*((x-v)^2+(y-w)^2))
    (hs : A+B+C=1) (hx : A*x+B*v+C*z=Complex.I) (hy : A*y+B*w+C*k=0) :
    R H a b c B C=(L:ℂ)*dist2 x y (H/L) := by
  have xx : Complex.I-(x:ℂ)=B*((v:ℂ)-x)+C*((z:ℂ)-x) := by
    linear_combination -hx + (x:ℂ)*hs
  have yy : -(y:ℂ)=B*((w:ℂ)-y)+C*((k:ℂ)-y) := by
    linear_combination -hy + (y:ℂ)*hs
  rw [R,ha,hb,hc,dist2,xx,← neg_sq (y:ℂ),yy]
  push_cast
  have he : (L:ℂ)*((H:ℂ)/L) = H := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hl.ne')
  linear_combination -he

structure Pose (d : Triangle) where
  L : ℝ
  x : ℝ
  e : ℝ
  f : ℝ
  y : ℝ
  l : ℝ
  hp : 0 < L
  ha : d.a = L*(e-f)^2
  hb : d.b = L*((x-f)^2+l^2)
  hc : d.c = L*((e-x)^2+l^2)
  sep : 0 < e-f
  alt : l ≠ 0

/-- Build the similarity without taking an argument of an edge. -/
lemma pose_exists {d : Triangle} (q : Root d) {r : ℝ}
    (h : q.s^3=-(r:ℂ)) (pos : 0 < (q.t^3).im) :
    ∃ p : Pose d,
      q.s^3*p.x+q.t^3*p.e+q.u^3*p.f=Complex.I ∧
      q.s^3*((p.y:ℂ)+p.l)+q.t^3*p.y+q.u^3*p.y=0 := by
  let k := (d.a+d.b-d.c)/(2*d.a)
  let V := (q.t^3).im
  let W := (q.t^3).re
  let U := V⁻¹
  let L := d.a*V^2
  have ap := d.ap
  have vn : V ≠ 0 := pos.ne'
  have up : 0 < U := inv_pos.mpr pos
  have lp : 0 < L := mul_pos ap (sq_pos_of_ne_zero vn)
  have kn : 2*d.a*k=d.a+d.b-d.c := mul_div_cancel₀ _ (by positivity)
  have kp : 0 < d.b-d.a*k^2 := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*d.a by positivity)
    have h' := d.area
    rw [← kn] at h'
    linarith only [h']
  let l := √((d.b-d.a*k^2)/L)
  have hp : 0 < l := sqrt_pos_of_pos (div_pos kp lp)
  have ls : L*l^2=d.b-d.a*k^2 := by
    rw [show l=√((d.b-d.a*k^2)/L) from rfl,sq_sqrt (div_pos kp lp).le,mul_div_cancel₀ _ lp.ne']
  have au : L*U^2=d.a := by dsimp only [L,U];field_simp
  let f := (r*k-W)*U
  let p : Pose d :=
    { L := L, x := f+k*U, e := f+U, f := f, y := r*l, l := l,
      hp := lp, ha := by rw [add_sub_cancel_left,au],
      hb := by rw [add_sub_cancel_left];linear_combination -ls-k^2*au,
      hc := by linear_combination -ls-(1-k)^2*au+kn,
      sep := by simpa only [add_sub_cancel_left] using up, alt := hp.ne' }
  refine ⟨p,?_,?_⟩
  · have e : q.t^3=(W:ℂ)+V*Complex.I := by
      apply Complex.ext <;> simp [W,V]
    have ei : (V:ℂ)*U=1 := by
      dsimp only [U];rw [Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr vn)]
    dsimp only [p,f]
    push_cast
    have hs := q.sum
    rw [h,e] at hs ⊢
    linear_combination (((r:ℂ)*k-W)*U)*hs + Complex.I*ei
  · dsimp only [p]
    push_cast
    linear_combination ((r:ℂ)*l)*q.sum + (l:ℂ)*h

end Plummer.Triangle
end

-- GlobalBoundary.lean
/-! The sector-boundary lemma for arbitrary triangles and arbitrary
positive masses, in invariant squared side coordinates. -/
noncomputable section
open Real
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1600000

lemma pullback {s R Z K : ℂ} {b L : ℝ} (hl : 0 < L)
    (h : s^2*R=(b:ℂ)*K) (g : R=(L:ℂ)*Z) :
    s^2*Z=(b:ℂ)*(K/L) := by
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne')
  rw [mul_assoc (b:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hl.ne')]
  rw [g] at h;linear_combination h

namespace Root
variable {d : Triangle} (q : Root d)
lemma positive_boundary (arg : q.s.arg = π/3) {r : ℝ} (hr : 0 < r)
    (h : q.s^3=-(r:ℂ)) (pos : 0 < (q.t^3).im) : d.conclusion := by
  obtain ⟨p,hx,hy⟩ := pose_exists q h pos
  have a : d.a = p.L*((p.e-p.f)^2+(p.y-p.y)^2) := by simpa using p.ha
  have b : d.b = p.L*((p.f-p.x)^2+(p.y-(p.y+p.l))^2) := by linear_combination p.hb
  have c : d.c = p.L*((p.x-p.e)^2+(p.y+p.l-p.y)^2) := by linear_combination p.hc
  have hyy : q.s^3*((p.y+p.l:ℝ):ℂ)+q.t^3*p.y+q.u^3*p.y=0 := by push_cast;exact hy
  have e₁ := pullback p.hp q.e₁ (rescaled p.hp a b c q.sum hx hyy)
  have e₂ := pullback p.hp q.e₂ (rescaled p.hp b c a q.cycle.sum
    (by dsimp only [cycle];linear_combination hx) (by dsimp only [cycle];linear_combination hyy))
  have e₃ := pullback p.hp q.e₃ (rescaled p.hp c a b q.cycle.cycle.sum
    (by dsimp only [cycle];linear_combination hx) (by dsimp only [cycle];linear_combination hyy))
  let n : Normalized :=
    { d:=p.x, e:=p.e, x:= -p.f, y:=p.y, l:=p.l, H:=d.H/p.L, r:=r,
      s₁:=q.s, s₂:=q.t, s₃:=q.u, K:=q.K/p.L, b₁:=d.m, b₂:=d.n, b₃:=d.o,
      hr:=hr, sep:=p.sep, altitude:=p.alt, soft:=div_pos d.hp p.hp, one:=h,
      bound:=arg, sec₂:=q.st, sec₃:=q.su, total:=q.sum,
      hor:=by push_cast;linear_combination hx, vert:=hy,
      nz:=div_ne_zero q.nz (Complex.ofReal_ne_zero.mpr p.hp.ne'),
      m₁:=d.mp, m₂:=d.np, m₃:=d.op, eq₁:=e₁, eq₂:=e₂, eq₃:=by rw [neg_neg];exact e₃ }
  obtain ⟨hb,hc,hm,hh⟩ := n.boundary
  dsimp only [n,Normalized.ratio] at hb hc hm hh
  have ba : d.b<d.a := by
    rw [p.hb,p.ha];exact mul_lt_mul_of_pos_left hb p.hp
  have ca : d.c<d.a := by
    rw [p.hc,p.ha];exact mul_lt_mul_of_pos_left hc p.hp
  have hd : d.diam=d.a := max_eq_left (max_le ba.le ca.le)
  refine ⟨fun he => ba.ne he.1.symm,Or.inr (Or.inl ?_)⟩
  rw [test_comm,hd]
  refine ⟨hm,?_⟩
  rw [p.ha]
  rw [← mul_div_assoc] at hh
  have hw := (lt_div_iff p.hp).mp hh
  rw [mul_comm p.L,← mul_assoc]
  exact hw

lemma upper_boundary (arg : q.s.arg = π/3) : d.conclusion := by
  obtain ⟨r,hr,h⟩ := edge_cube q.ns arg
  rcases lt_or_gt_of_ne (q.offset hr h) with hn|hp
  · apply d.swap_back
    apply q.swap.positive_boundary arg hr h
    change 0 < (q.u^3).im
    rw [q.imag_sum h];exact neg_pos.mpr hn
  · exact q.positive_boundary arg hr h hp

lemma first_boundary (h : ‖q.s‖=2*q.s.re) : d.conclusion := by
  rcases edge_arg q.ns q.ss h with ha|ha
  · exact q.upper_boundary ha
  · apply q.reflect.upper_boundary
    change (starRingEnd ℂ q.s).arg=π/3
    rw [Complex.arg_conj,if_neg (show q.s.arg ≠ π by linarith [pi_pos]),ha,neg_neg]

/-- Any zero on any face excludes the equilateral case and the two
mass inequalities for some center. No angle, multiplier, orientation
or nonvanishing-coordinate assumptions are imposed on the zero. -/
theorem boundary (h : ‖q.s‖=2*q.s.re ∨ ‖q.t‖=2*q.t.re ∨ ‖q.u‖=2*q.u.re) :
    ¬d.equalSides ∧ d.strong := by
  rcases h with h|h|h
  · exact q.first_boundary h
  · exact d.cycle_back (q.cycle.first_boundary h)
  · exact d.cycle_back (d.cycle.cycle_back (q.cycle.cycle.first_boundary h))

#print axioms boundary
end Root
end Plummer.Triangle
end

-- Forces.lean
/-! Returning to the physical force in a real inner product space.
The common squared radius H is arbitrary. The centers are not normalized. -/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma linear_ball {a b x : E} {m n D : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) (hx : equilibrium a b m n x) : ‖x‖ ≤ D := by
  let f := weight ‖x‖
  let g := m * weight ‖x-a‖
  let k := n * weight ‖x-b‖
  have fp : 0 < f := weight_pos _
  have gp : 0 ≤ g := mul_nonneg hm (weight_pos _).le
  have kp : 0 ≤ k := mul_nonneg hn (weight_pos _).le
  have dp : 0 ≤ D := le_trans (norm_nonneg _) ha
  have hp : 0 < f+g+k := by positivity
  have he : (f+g+k) • x = g • a + k • b := by
    unfold equilibrium pull at hx
    dsimp only [f,g,k]
    rw [← sub_eq_zero]
    convert hx using 1
    module
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖(f+g+k) • x‖ := by rw [norm_smul,Real.norm_of_nonneg hp.le]
    _ ≤ ‖g • a‖+‖k • b‖ := by rw [he];apply norm_add_le
    _ ≤ _ := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg gp,Real.norm_of_nonneg kp]
      linarith only [mul_nonneg fp.le dp,mul_le_mul_of_nonneg_left ha gp,
        mul_le_mul_of_nonneg_left hb kp]

def factor (H M : ℝ) (x : E) := M / power32 (H+‖x‖^2)
def balanced (H M N O : ℝ) (p q r x : E) : Prop :=
  factor H M (x-p) • (x-p) + factor H N (x-q) • (x-q) +
    factor H O (x-r) • (x-r) = 0

omit [InnerProductSpace ℝ E] in
lemma factor_pos {H M : ℝ} (hh : 0 < H) (hm : 0 < M) (x : E) :
    0 < factor H M x := div_pos hm (power_pos (by positivity))

lemma rescale_pull {H : ℝ} (hh : 0 < H) (x : E) :
    pull ((√H)⁻¹ • x) = (H / power32 (H+‖x‖^2)) • x := by
  have hp := sqrt_pos_of_pos hh
  have hn := inv_pos.mpr hp
  have he : core (‖(√H)⁻¹ • x‖)*√H = √(H+‖x‖^2) := by
    have ep : (core (‖(√H)⁻¹ • x‖)*√H)^2 = (√(H+‖x‖^2))^2 := by
      rw [mul_pow,core_sq,norm_smul,Real.norm_of_nonneg hn.le,mul_pow,inv_pow,sq_sqrt hh.le,
        sq_sqrt (by positivity : 0 ≤ H+‖x‖^2)]
      field_simp
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp ep).resolve_right
      (by have ht := mul_pos (core_pos ‖(√H)⁻¹ • x‖) hp
          linarith only [ht,sqrt_nonneg (H+‖x‖^2)])
  have hq : (core (‖(√H)⁻¹ • x‖))^3 * (√H)^3 = power32 (H+‖x‖^2) := by
    rw [← mul_pow,he,power32,pow_succ,sq_sqrt (by positivity)]
  rw [pull,weight,smul_smul,← hq]
  congr 1
  have hp' := core_pos ‖(√H)⁻¹ • x‖
  generalize core ‖(√H)⁻¹ • x‖ = c at hp' ⊢
  rw [← one_div (√H),div_mul_div_comm,one_mul]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [show (√H)^3=√H*H by rw [pow_succ',sq_sqrt hh.le]]
  ring

lemma rescale_balance {H M N O : ℝ} (hh : 0 < H) (hm : 0 < M)
    {p q r x : E} (ex : balanced H M N O p q r x) :
    equilibrium ((√H)⁻¹ • (q-p)) ((√H)⁻¹ • (r-p)) (N/M) (O/M)
      ((√H)⁻¹ • (x-p)) := by
  rw [equilibrium,← smul_sub,← smul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    rescale_pull hh,rescale_pull hh,rescale_pull hh,smul_smul,smul_smul]
  have f (v : E) : H/power32 (H+‖v‖^2) = (H/M) * factor H M v := by
    unfold factor;field_simp
  have g (w : ℝ) (v : E) : w/M*(H/power32 (H+‖v‖^2)) = (H/M)*factor H w v := by
    unfold factor;ring
  rw [f (x-p),g N,g O,← add_assoc,← smul_smul,← smul_smul,← smul_smul,
    ← smul_add,← smul_add]
  exact (congrArg (fun v : E => (H/M) • v) ex).trans (smul_zero _)

end Plummer
end

-- Physical.lean
/-! Boundary-to-uniqueness for the original force equation at any
later softening radius. No a priori localization of the candidates is used. -/
noncomputable section
open Real
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Fits (d : Triangle) (p q r : E) : Prop :=
  ‖q-r‖^2=d.a ∧ ‖r-p‖^2=d.b ∧ ‖p-q‖^2=d.c

def eqAt (d : Triangle) (H : ℝ) (p q r x : E) :=
  balanced H (power32 d.m) (power32 d.n) (power32 d.o) p q r x

variable {d : Triangle} {H : ℝ} {p q r x y : E}

omit [InnerProductSpace ℝ E] in
lemma Fits.cycle (h : d.Fits p q r) : d.cycle.Fits q r p := ⟨h.2.1,h.2.2,h.1⟩

lemma eqAt.cycle (h : d.eqAt H p q r x) : d.cycle.eqAt H q r p x := by
  dsimp only [eqAt,balanced,Triangle.cycle] at *
  rw [add_comm _ (factor H (power32 d.m) (x-p) • (x-p)),← add_assoc]
  exact h

lemma diam_pos (d : Triangle) : 0 < d.diam := d.ap.trans_le (le_max_left _ _)

lemma cycle_diam (d : Triangle) : d.cycle.diam=d.diam := by
  simp only [Triangle.cycle,diam,max_assoc,max_comm,max_left_comm]

lemma first_unique (g : d.Fits p q r) (hh : d.H ≤ H)
    (h : test d.H d.diam d.m d.n d.o) (ex : d.eqAt H p q r x)
    (ey : d.eqAt H p q r y) : x=y := by
  have hp := d.hp.trans_le hh
  have mp := power_pos d.mp
  have np := div_pos (power_pos d.np) mp
  have op := div_pos (power_pos d.op) mp
  let D := √(d.diam/H)
  have hD := div_pos d.diam_pos hp
  have hsq : D^2=d.diam/H := sq_sqrt hD.le
  have dp : 0 < D := sqrt_pos_of_pos hD
  have bound (v : E) (hv : ‖v‖^2 ≤ d.diam) : ‖(√H)⁻¹ • v‖ ≤ D := by
    have he : ‖(√H)⁻¹ • v‖^2 ≤ D^2 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (sqrt_pos_of_pos hp)).le,
        mul_pow,inv_pow,sq_sqrt hp.le,hsq,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hv hp.le
    nlinarith only [he,dp]
  have a := bound (q-p) (by rw [norm_sub_rev,g.2.2];exact le_max_of_le_right (le_max_right _ _))
  have b := bound (r-p) (by rw [g.2.1];exact le_max_of_le_right (le_max_left _ _))
  have e₁ := rescale_balance hp mp ex
  have e₂ := rescale_balance hp mp ey
  have hEq : (√H)⁻¹ • (x-p) = (√H)⁻¹ • (y-p) := by
    apply dominant np.le op.le _ _ (linear_ball np.le op.le a b e₁)
        (linear_ball np.le op.le a b e₂) e₁ e₂
    · rw [← add_div];exact h.1
    · rw [← add_div,hsq,← mul_div_assoc]
      exact (div_lt_iff hp).mpr (h.2.trans_le (mul_le_mul_of_nonneg_left hh (by norm_num)))
  exact sub_left_inj.mp ((smul_right_injective E (inv_pos.mpr (sqrt_pos_of_pos hp)).ne') hEq)

theorem unique (g : d.Fits p q r) (hh : d.H ≤ H) (h : d.strong)
    (ex : d.eqAt H p q r x) (ey : d.eqAt H p q r y) : x=y := by
  rcases h with h|h|h
  · exact first_unique g hh h ex ey
  · apply first_unique g.cycle hh _ ex.cycle ey.cycle
    rw [cycle_diam];exact h
  · apply first_unique g.cycle.cycle hh _ ex.cycle.cycle ey.cycle.cycle
    rw [cycle_diam,cycle_diam];exact h

/-- A zero on any sector face at d.H implies uniqueness in the
original space for every H ≥ d.H, with no point rescaling assumptions. -/
theorem Root.unique_later (s : Root d)
    (face : ‖s.s‖=2*s.s.re ∨ ‖s.t‖=2*s.t.re ∨ ‖s.u‖=2*s.u.re)
    (g : d.Fits p q r) (hh : d.H ≤ H)
    (ex : d.eqAt H p q r x) (ey : d.eqAt H p q r y) : x=y :=
  unique g hh (s.boundary face).2 ex ey

#print axioms Root.unique_later
end Plummer.Triangle
end

-- Barycentric.lean
/-! Real equilibria give points of the open sector. The common length,
all masses, and the ambient real inner product space are arbitrary. -/
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1400000

lemma positive_cube {T : ℝ} (h : 0 < T) : ∃ v : ℝ, 0 < v ∧ v^3=T := by
  have hp : T ≤ (T+1)^3 := by
    nlinarith only [h,sq_nonneg T,pow_pos h 3]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ T+1)
    (show ContinuousOn (fun x : ℝ => x^3) (Set.Icc 0 (T+1)) by fun_prop)
    (show T ∈ Set.Icc ((0:ℝ)^3) ((T+1)^3) from ⟨by simpa using h.le,hp⟩)
  exact ⟨x,hx.1.lt_of_ne (by intro g;subst x;norm_num at he;linarith),he⟩

theorem mass_onto {M : ℝ} (hp : 0 < M) : ∃ m : ℝ, 0 < m ∧ power32 m = M := by
  obtain ⟨x,hx,he⟩ := positive_cube hp
  refine ⟨x^2,sq_pos_of_pos hx,?_⟩
  rw [power32,sqrt_sq hx.le,← pow_succ,he]

lemma weight_coord {m Q T : ℝ} (hm : 0 < m) (hq : 0 < Q) (ht : 0 < T) :
    ∃ z : ℝ, 0 < z ∧ z^3=(power32 m / power32 Q)/T^3 ∧ z^2*Q=m*(1/T^2) := by
  refine ⟨√m/(√Q*T),by positivity,?_,?_⟩
  · rw [div_pow,mul_pow,show (√m)^3=power32 m by rw [pow_succ,sq_sqrt hm.le,power32],
      show (√Q)^3=power32 Q by rw [pow_succ,sq_sqrt hq.le,power32]]
    ring
  · rw [div_pow,mul_pow,sq_sqrt hm.le,sq_sqrt hq.le]
    field_simp
    ring

lemma positive_sector {s : ℝ} (h : 0 < s) : inSector (s:ℂ) := by
  rw [inSector,Complex.arg_ofReal_of_nonneg h.le]
  constructor <;> linarith [pi_pos]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q r x : E} {u v w H a b c : ℝ}

lemma bary_eval (hs : u+v+w=1) (hx : x=u • p+v • q+w • r) :
    x-p=v • (q-p)+w • (r-p) := by
  rw [hx,show u = 1-v-w by linarith only [hs]]
  module

lemma real_R (ha : ‖q-r‖^2=a) (hb : ‖r-p‖^2=b) (hc : ‖p-q‖^2=c)
    (hs : u+v+w=1) (hx : x=u • p+v • q+w • r) :
    R H a b c v w = ((H+‖x-p‖^2:ℝ):ℂ) := by
  have hc' : ‖q-p‖^2=c := by rw [norm_sub_rev,hc]
  have h : 2*⟪q-p,r-p⟫ = b+c-a := by
    have e := norm_sub_sq_real (q-p) (r-p)
    rw [sub_sub_sub_cancel_right,ha,hb,hc'] at e
    linarith
  have he : ‖x-p‖^2=c*v^2+b*w^2+(b+c-a)*v*w := by
    rw [bary_eval hs hx,norm_add_sq_real,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,hc',hb,
      real_inner_smul_left,real_inner_smul_right]
    linear_combination v*w*h
  rw [he,R];push_cast;ring

lemma bary_sum {f g k T : ℝ} (ht : 0 < T)
    (hf : u=f/T) (hg : v=g/T) (hk : w=k/T) (hs : f+g+k=T)
    (he : f • (x-p) + g • (x-q) + k • (x-r)=0) :
    u+v+w=1 ∧ x=u • p+v • q+w • r := by
  subst u v w
  refine ⟨by rw [← add_div,← add_div,hs,div_self ht.ne'],?_⟩
  apply smul_right_injective E ht.ne'
  dsimp only
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',
    mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne',← hs,← sub_eq_zero]
  convert he using 1
  module

#print axioms mass_onto
end Plummer
end

-- RealLift.lean
/-! The direction of the correspondence used in the upper bound.
Any eight distinct real equilibria give eight distinct complex triples
in the open product of sectors. -/
noncomputable section
open Real
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : Triangle} {p q r x : E}

def coords (z : Root d) : Compact.Triple := (z.s,z.t,z.u)
def realize (p q r : E) (s : Compact.Triple) : E :=
  (s.1^3).re • p + (s.2.1^3).re • q + (s.2.2^3).re • r

def interior (s : Compact.Triple) : Prop :=
  ‖s.1‖ < 2*s.1.re ∧ ‖s.2.1‖ < 2*s.2.1.re ∧ ‖s.2.2‖ < 2*s.2.2.re
def sectorRoots (d : Triangle) (s : Compact.Triple) : Prop :=
  interior s ∧ ∃ z : Root d, coords z=s

lemma open_coord {s : ℝ} (h : 0 < s) : ‖(s:ℂ)‖ < 2*(s:ℂ).re := by
  rw [Complex.norm_eq_abs,Complex.abs_of_nonneg h.le,Complex.ofReal_re]
  linarith

lemma coord_eq {u v w m k : ℝ} (g : d.Fits p q r)
    (hs : u^3+v^3+w^3=1) (hx : x=u^3 • p+v^3 • q+w^3 • r)
    (he : u^2*(d.H+‖x-p‖^2)=m*k) :
    (u:ℂ)^2 * R d.H d.a d.b d.c ((v:ℂ)^3) ((w:ℂ)^3)=(m:ℂ)*k := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,
    real_R g.1 g.2.1 g.2.2 hs hx,← Complex.ofReal_mul,← Complex.ofReal_mul,he]

theorem lift_point (g : d.Fits p q r) (ex : d.eqAt d.H p q r x) :
    ∃ s, d.sectorRoots s ∧ x=realize p q r s := by
  let f := factor d.H (power32 d.m) (x-p)
  let j := factor d.H (power32 d.n) (x-q)
  let k := factor d.H (power32 d.o) (x-r)
  have fp : 0 < f := factor_pos d.hp (power_pos d.mp) _
  have jp : 0 < j := factor_pos d.hp (power_pos d.np) _
  have kp : 0 < k := factor_pos d.hp (power_pos d.op) _
  obtain ⟨T,ht,he⟩ := positive_cube (show 0 < f+j+k by positivity)
  have hp := d.hp
  obtain ⟨u,hu,eu,fu⟩ := weight_coord d.mp (show 0 < d.H+‖x-p‖^2 by positivity) ht
  obtain ⟨v,hv,ev,fv⟩ := weight_coord d.np (show 0 < d.H+‖x-q‖^2 by positivity) ht
  obtain ⟨w,hw,ew,fw⟩ := weight_coord d.op (show 0 < d.H+‖x-r‖^2 by positivity) ht
  obtain ⟨hs,hx⟩ := bary_sum (pow_pos ht 3) eu ev ew he.symm
    (show f • (x-p) + j • (x-q) + k • (x-r)=0 from ex)
  have hx₂ : x=v^3 • q + w^3 • r + u^3 • p := by rw [hx];module
  have hx₃ : x=w^3 • r + u^3 • p + v^3 • q := by rw [hx];module
  let z : Root d :=
    { s:=u, t:=v, u:=w, K:=((1/T^2:ℝ):ℂ),
      ss:=positive_sector hu, st:=positive_sector hv, su:=positive_sector hw,
      sum:=by exact_mod_cast hs,
      e₁:=coord_eq g hs hx fu,
      e₂:=coord_eq g.cycle (by linear_combination hs) hx₂ fv,
      e₃:=coord_eq g.cycle.cycle (by linear_combination hs) hx₃ fw }
  refine ⟨coords z,⟨⟨open_coord hu,open_coord hv,open_coord hw⟩,⟨z,rfl⟩⟩,?_⟩
  simpa only [realize,coords,z,← Complex.ofReal_pow,Complex.ofReal_re] using hx

def AtMostSeven {X : Type*} (P : X → Prop) :=
  ∀ f : Fin 8 → X, (∀ i, P (f i)) → ¬Function.Injective f

theorem physical_count (g : d.Fits p q r) (h : AtMostSeven d.sectorRoots) :
    AtMostSeven (d.eqAt d.H p q r) := by
  intro f hf hi
  choose s hs he using fun i => lift_point g (hf i)
  apply h s hs
  intro i j hij
  exact hi (by rw [he i,he j,hij])

#print axioms lift_point
#print axioms physical_count
end Plummer.Triangle
end

-- Perturb.lean
/-! An elementary substitute for degree in complex dimension three.
A holomorphic one-parameter family admits arbitrarily small affine
perturbations regular at every zero for every *real* parameter.
The bad coefficients are covered by three images of real dimension
23 in a space of dimension 24. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

attribute [fun_prop] ContDiff
attribute [fun_prop] contDiff_const contDiff_id ContDiff.comp ContDiff.fst ContDiff.snd
  ContDiff.prod ContDiff.add ContDiff.sub ContDiff.neg ContDiff.mul ContDiff.smul ContDiff.pow
  ContDiff.div_const ContDiff.clm_apply

abbrev V := ℂ × ℂ × ℂ
abbrev Mat := V × V × V
abbrev Params := Mat × V
abbrev Smaller := V × (ℂ × ℂ) × V × V
abbrev Chart := ℝ × Smaller
abbrev ComplexChart := ℂ × Smaller
abbrev Family := ℂ × V → V

def act (a : Mat) (x : V) : V := x.1 • a.1 + x.2.1 • a.2.1 + x.2.2 • a.2.2
def affine (p : Params) (x : V) : V := act p.1 x + p.2
def val (F : Family) (p : Params) (t : ℂ) (x : V) := F (t,x) - affine p x

lemma act_zero (x : V) : act 0 x = 0 := by simp [act]
lemma affine_zero (x : V) : affine 0 x = 0 := by simp [affine,act_zero]
lemma val_zero (F : Family) (t : ℂ) (x : V) : val F 0 t x = F (t,x) := by
  rw [val,affine_zero,sub_zero]
lemma val_add (F : Family) (p q : Params) (t : ℂ) (x : V) :
    val F (p+q) t x = val F p t x - affine q x := by
  simp only [val,affine,act,Prod.fst_add,Prod.snd_add]
  module

def op (a : Mat) : V →L[ℂ] V :=
  { toFun:=act a
    map_add':= by intro x y;simp only [act,Prod.fst_add,Prod.snd_add];module
    map_smul':= by intro c x;simp only [act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      RingHom.id_apply];module
    cont:=by unfold act;fun_prop }

lemma op_apply (a : Mat) (x : V) : op a x=act a x := rfl
lemma smooth_aff : ContDiff ℂ 2 (fun x : Params × V => affine x.1 x.2) := by
  unfold affine act;fun_prop

def slope (F : Family) (q : ℂ × V) (v : V) := fderiv ℂ F q (0,v)
def Regular (F : Family) (p : Params) : Prop :=
  ∀ (t : ℝ) (x : V), val F p t x=0 → ∀ v, slope F (t,x) v=act p.1 v → v=0

lemma slope_smooth {F : Family} (h : ContDiff ℂ 2 F) :
    ContDiff ℝ 1 (fun q : (ℂ × V) × V => slope F q.1 q.2) := by
  apply ContDiff.restrict_scalars ℝ (𝕜':=ℂ)
  have h' : ContDiff ℂ 1 (fderiv ℂ F) := h.fderiv_right (by norm_num)
  exact (h'.comp contDiff_fst).clm_apply (contDiff_const.prod contDiff_snd)

lemma slope_scale {F : Family} {q : ℂ × V} {a : Mat} {v : V}
    (h : slope F q v=act a v) (c : ℂ) : slope F q (c • v)=act a (c • v) := by
  change fderiv ℂ F q (0,c • v)=op a (c • v)
  rw [show ((0:ℂ),c • v)=c • ((0:ℂ),v) by simp,map_smul,map_smul]
  exact congrArg (fun z : V => c • z) h

def image (F : Family) (t : ℂ) (x : V) (a : Mat) : Params := (a,F (t,x)-act a x)
def chart1 (F : Family) (z : ComplexChart) : Params :=
  let t := z.1
  let x := z.2.1
  let b := z.2.2.1.1
  let c := z.2.2.1.2
  let v := z.2.2.2.1
  let w := z.2.2.2.2
  image F t x (slope F (t,x) (1,b,c)-b • v-c • w,v,w)
def chart2 (F : Family) (z : ComplexChart) : Params :=
  let t := z.1
  let x := z.2.1
  let b := z.2.2.1.1
  let c := z.2.2.1.2
  let v := z.2.2.2.1
  let w := z.2.2.2.2
  image F t x (v,slope F (t,x) (b,1,c)-b • v-c • w,w)
def chart3 (F : Family) (z : ComplexChart) : Params :=
  let t := z.1
  let x := z.2.1
  let b := z.2.2.1.1
  let c := z.2.2.1.2
  let v := z.2.2.2.1
  let w := z.2.2.2.2
  image F t x (v,w,slope F (t,x) (b,c,1)-b • v-c • w)

lemma charts_smooth {F : ℂ × V → V} (h : ContDiff ℂ 2 F) :
    ContDiff ℂ 1 (chart1 F) ∧ ContDiff ℂ 1 (chart2 F) ∧ ContDiff ℂ 1 (chart3 F) := by
  have sf := h.of_le (show (1 : ℕ∞) ≤ 2 by norm_num)
  have sd : ContDiff ℂ 1 (fderiv ℂ F) := h.fderiv_right (by norm_num)
  unfold chart1 chart2 chart3 image act slope
  dsimp only
  generalize fderiv ℂ F = D at sd ⊢
  refine ⟨?_,?_,?_⟩ <;> fun_prop

end Plummer.Continuation
end

-- Generic.lean
/-! A nonzero kernel direction has at least one nonzero coordinate.
Normalizing it to one recovers the corresponding column of the
perturbing matrix. The equation itself fixes the affine offset. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open FiniteDimensional

def embed (z : Chart) : ComplexChart := (z.1,z.2)
def bad (F : Family) : Set Params :=
  range (chart1 F ∘ embed) ∪ range (chart2 F ∘ embed) ∪ range (chart3 F ∘ embed)

lemma small_range {f : ComplexChart → Params} (hf : ContDiff ℂ 1 f) :
    dimH (range (f ∘ embed)) < finrank ℝ Params := by
  have he : ContDiff ℝ 1 embed :=
    ((Complex.ofRealCLM.contDiff).comp contDiff_fst).prod contDiff_snd
  apply lt_of_le_of_lt (((hf.restrict_scalars ℝ).comp he).dimH_range_le)
  have hd : finrank ℝ Chart < finrank ℝ Params := by
    norm_num [Chart,Smaller,Params,Mat,V,finrank_prod,Complex.finrank_real_complex,finrank_self]
  exact_mod_cast hd

lemma outside_regular {F : Family} {p : Params} (hp : p ∉ bad F) : Regular F p := by
  intro t x he v hv
  have h : image F t x p.1 = p := by
    rw [val,sub_eq_zero,affine] at he
    simp [image,he]
  by_contra nz
  have hh : ∃ w : V, slope F (t,x) w = act p.1 w ∧ (w.1=1 ∨ w.2.1=1 ∨ w.2.2=1) := by
    by_cases ha : v.1=0
    · by_cases hb : v.2.1=0
      · have hc : v.2.2 ≠ 0 := fun e => nz (Prod.ext ha (Prod.ext hb e))
        exact ⟨_,slope_scale hv v.2.2⁻¹,Or.inr (Or.inr (inv_mul_cancel₀ hc))⟩
      · exact ⟨_,slope_scale hv v.2.1⁻¹,Or.inr (Or.inl (inv_mul_cancel₀ hb))⟩
    · exact ⟨_,slope_scale hv v.1⁻¹,Or.inl (inv_mul_cancel₀ ha)⟩
  apply hp
  obtain ⟨⟨a,b,c⟩,e,he⟩ := hh
  change a=1 ∨ b=1 ∨ c=1 at he
  rcases he with rfl|rfl|rfl
  · refine Or.inl (Or.inl ⟨(t,x,(b,c),p.1.2.1,p.1.2.2),?_⟩)
    have g : slope F (t,x) (1,b,c) - b • p.1.2.1 - c • p.1.2.2 = p.1.1 := by
      rw [e,act];simp only [one_smul];module
    dsimp only [Function.comp_apply,chart1,embed]
    rw [g];exact h
  · refine Or.inl (Or.inr ⟨(t,x,(a,c),p.1.1,p.1.2.2),?_⟩)
    have g : slope F (t,x) (a,1,c) - a • p.1.1 - c • p.1.2.2 = p.1.2.1 := by
      rw [e,act];simp only [one_smul];module
    dsimp only [Function.comp_apply,chart2,embed]
    rw [g];exact h
  · refine Or.inr ⟨(t,x,(a,b),p.1.1,p.1.2.1),?_⟩
    have g : slope F (t,x) (a,b,1) - a • p.1.1 - b • p.1.2.1 = p.1.2.2 := by
      rw [e,act];simp only [one_smul];module
    dsimp only [Function.comp_apply,chart3,embed]
    rw [g];exact h

theorem regular_dense {F : Family} (h : ContDiff ℂ 2 F) : Dense {p | Regular F p} := by
  have hh : dimH (bad F) < finrank ℝ Params := by
    obtain ⟨h₁,h₂,h₃⟩ := charts_smooth h
    rw [bad,dimH_union,dimH_union,max_lt_iff,max_lt_iff]
    exact ⟨⟨small_range h₁,small_range h₂⟩,small_range h₃⟩
  exact Dense.mono (fun _ hp => outside_regular hp) (dense_compl_of_dimH_lt_finrank hh)

#print axioms regular_dense
end Plummer.Continuation
end

-- ImplicitRoots.lean
/-! Local inversion in a product, with the parameter carried along. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
def Simple (f : V → V) (x : V) : Prop := ∀ v, fderiv ℂ f x v=0 → v=0
def extend (G : E × V → V) (z : E × V) := (z.1,G z)
def IsLocal {Z : Type*} [TopologicalSpace Z] (f : Z → Z) (z : Z) :=
  (∃ U ∈ 𝓝 z, InjOn f U) ∧ map f (𝓝 z) = 𝓝 (f z)

theorem inverse_of_kernel {f : E → E} {x : E} (h : ContDiff ℂ 1 f)
    (hk : ∀ v, fderiv ℂ f x v=0 → v=0) : IsLocal f x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let L := fderiv ℂ f x
  have h₁ : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr hk
  have h₂ : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp h₁))
  let A : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective L h₁ h₂
  have hf : HasStrictFDerivAt f (A : E →L[ℂ] E) x := h.contDiffAt.hasStrictFDerivAt le_rfl
  let e := hf.toPartialHomeomorph f
  exact ⟨⟨e.source,e.open_source.mem_nhds hf.mem_toPartialHomeomorph_source,e.injOn⟩,
    hf.map_nhds_eq_of_equiv⟩

omit [FiniteDimensional ℂ E] in
lemma partial_deriv {G : E × V → V} (h : ContDiff ℂ 1 G) (p : E) (x v : V) :
    fderiv ℂ (fun y => G (p,y)) x v=fderiv ℂ G (p,x) (0,v) := by
  have he := ((h.differentiable le_rfl (p,x)).hasFDerivAt.comp x
    (hasFDerivAt_prod_mk_right (𝕜:=ℂ) p x)).fderiv
  exact DFunLike.congr_fun he v

lemma local_root [FiniteDimensional ℂ V] {G : E × V → V} {p : E} {x : V} (h : ContDiff ℂ 1 G)
    (hs : Simple (fun y => G (p,y)) x) : IsLocal (extend G) (p,x) := by
  apply inverse_of_kernel (contDiff_fst.prod h)
  rintro ⟨a,v⟩ hv
  have L := (hasFDerivAt_fst.prod (h.differentiable le_rfl (p,x)).hasFDerivAt).fderiv
  rw [L] at hv
  change (a,fderiv ℂ G (p,x) (a,v))=0 at hv
  have ha : a=0 := congrArg Prod.fst hv
  subst a
  have eq : fderiv ℂ G (p,x) (0,v)=0 := congrArg Prod.snd hv
  rw [← partial_deriv h] at eq
  rw [hs v eq];rfl

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedSpace ℂ V] in
lemma local_exists {G : E × V → V} {p : E} {x : V} (h : IsLocal (extend G) (p,x))
    (he : G (p,x)=0) {W : Set V} (hw : W ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 p, ∃ y ∈ W, G (q,y)=0 := by
  have he' : extend G (p,x)=(p,0) := Prod.ext rfl he
  have hW : (extend G) '' (Prod.snd ⁻¹' W) ∈ 𝓝 (p,(0:V)) := by
    rw [← he',← h.2]
    exact image_mem_map (continuousAt_snd.preimage_mem_nhds hw)
  have ht : Tendsto (fun q : E => (q,(0:V))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prod_mk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (eventually_mem_set.mpr hW)] with q hq
  obtain ⟨⟨a,y⟩,hy,eq⟩ := hq
  have ea : a=q := congrArg Prod.fst eq
  subst a
  exact ⟨y,hy,congrArg Prod.snd eq⟩

end

lemma regular_simple {F : Family} {p : Params} (h : ContDiff ℂ 2 F)
    (hr : Regular F p) {t : ℝ} {x : V} (he : val F p t x=0) : Simple (val F p t) x := by
  have hf := h.of_le (show (1:ℕ∞) ≤ 2 by norm_num)
  have hs := ((hf.differentiable le_rfl (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prod_mk_right (𝕜:=ℂ) (t:ℂ) x))
  have ha : HasFDerivAt (affine p) (op p.1) x := (op p.1).hasFDerivAt.add_const p.2
  intro v hv
  have eq := (hs.sub ha).fderiv
  change fderiv ℂ (fun y => (F ∘ Prod.mk (t:ℂ)) y - affine p y) x v = 0 at hv
  rw [eq] at hv
  exact hr t x he v (sub_eq_zero.mp hv)

#print axioms local_root
end Plummer.Continuation
end

-- CountLocal.lean
/-! Counting distinct zeros on a compact set. For a smooth family the
condition of having at least n distinct zeros is open at a regular
fiber without boundary zeros, and closed at any regular fiber. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open Metric

variable {V : Type*} [NormedAddCommGroup V]

def Many (n : ℕ) (K : Set V) (f : V → V) : Prop :=
  ∃ w : Fin n → V, Function.Injective w ∧ (∀ i, w i ∈ K) ∧ ∀ i, f (w i) = 0
def Inward (K : Set V) (f : V → V) : Prop := ∀ x ∈ K, f x = 0 → K ∈ 𝓝 x

variable {n : ℕ} {K : Set V}

lemma nearby_injective {w : Fin n → V} (h : Function.Injective w) :
    ∀ᶠ z in 𝓝 w, Function.Injective z := by
  have he : ∀ᶠ z in 𝓝 w, ∀ i j, i ≠ j → z i ≠ z j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h' : i=j
    · exact Eventually.of_forall (fun _ hij => False.elim (hij h'))
    have hc : Continuous (fun z : Fin n → V => z i-z j) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (x:=w)
      (sub_ne_zero.mpr (h.ne h'))] with z hz
    exact fun _ => sub_ne_zero.mp hz
  filter_upwards [he] with z hz
  exact fun i j hij => by_contra fun h' => hz i j h' hij

lemma persist_many {X : Type*} [TopologicalSpace X] {G : X → V → V} {p : X}
    (hi : Inward K (G p)) (hm : Many n K (G p))
    (h : ∀ x ∈ K, G p x=0 → ∀ W ∈ 𝓝 x, ∀ᶠ q in 𝓝 p, ∃ y ∈ W, G q y=0) :
    ∀ᶠ q in 𝓝 p, Many n K (G q) := by
  obtain ⟨w,inj,hw,he⟩ := hm
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (nearby_injective inj)
  have he' : ∀ᶠ q in 𝓝 p, ∀ i, ∃ y ∈ (ball (w i) δ ∩ K), G q y=0 := by
    apply eventually_all.mpr
    exact fun i => h _ (hw i) (he i) _ (inter_mem (ball_mem_nhds _ hδ) (hi _ (hw i) (he i)))
  filter_upwards [he'] with q hq
  choose z hz hval using hq
  exact ⟨z,hs ((dist_pi_lt_iff hδ).mpr (fun i => (hz i).1)),fun i => (hz i).2,hval⟩

variable [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : E × V → V} {p : E}

lemma open_count (h : ContDiff ℂ 1 G)
    (hr : ∀ x ∈ K, G (p,x)=0 → Simple (fun y => G (p,y)) x)
    (hi : Inward K (fun y => G (p,y))) (hm : Many n K (fun y => G (p,y))) :
    ∀ᶠ q in 𝓝 p, Many n K (fun y => G (q,y)) :=
  persist_many (G:=fun q y => G (q,y)) hi hm fun x hx he _ hw =>
    local_exists (local_root h (hr x hx he)) he hw

lemma closed_count (h : ContDiff ℂ 1 G) (hk : IsCompact K)
    (hr : ∀ x ∈ K, G (p,x)=0 → Simple (fun y => G (p,y)) x)
    (hm : ¬ Many n K (fun y => G (p,y))) :
    ∀ᶠ q in 𝓝 p, ¬Many n K (fun y => G (q,y)) := by
  let Z := {w : Fin n → V | ∀ i, w i ∈ K}
  have hc : IsCompact Z := isCompact_pi_infinite (fun _ => hk)
  have hn : ∀ᶠ q in 𝓝 p, ∀ w ∈ Z, ¬(Function.Injective w ∧ ∀ i, G (q,w i)=0) := by
    apply hc.eventually_forall_of_forall_eventually
    intro w hw
    by_cases he : ∀ i, G (p,w i)=0
    · have h' : ¬Function.Injective w := fun hi => hm ⟨w,hi,hw,he⟩
      unfold Function.Injective at h'
      push_neg at h'
      obtain ⟨i,j,eq,ne⟩ := h'
      obtain ⟨U,hU,hg⟩ := (local_root h (hr _ (hw i) (he i))).1
      have ht (k : Fin n) : Continuous (fun z : E × (Fin n → V) => (z.1,z.2 k)) := by fun_prop
      have hU' : U ∈ 𝓝 (p,w j) := by rw [← eq];exact hU
      have a : ∀ᶠ z : E × (Fin n → V) in 𝓝 (p,w), (z.1,z.2 i) ∈ U :=
        (ht i).continuousAt.preimage_mem_nhds hU
      have b : ∀ᶠ z : E × (Fin n → V) in 𝓝 (p,w), (z.1,z.2 j) ∈ U :=
        (ht j).continuousAt.preimage_mem_nhds hU'
      filter_upwards [a,b] with z za zb
      rintro ⟨inj,ez⟩
      have hh : (z.1,z.2 i)=(z.1,z.2 j) := hg za zb
        (Prod.ext rfl ((ez i).trans (ez j).symm))
      exact ne (inj (congrArg Prod.snd hh))
    · push_neg at he
      obtain ⟨i,hi⟩ := he
      have ht : Continuous (fun z : E × (Fin n → V) => G (z.1,z.2 i)) :=
        h.continuous.comp (by fun_prop : Continuous (fun z : E × (Fin n → V) => (z.1,z.2 i)))
      filter_upwards [ht.continuousAt.eventually_ne (x:=(p,w)) hi] with z hz
      exact fun hz' => hz (hz'.2 i)
  filter_upwards [hn] with q hq
  rintro ⟨w,hinj,hw,he⟩
  exact hq w hw ⟨hinj,he⟩

#print axioms closed_count
end Plummer.Continuation
end

-- ArcCount.lean
/-! Constancy of the existence of an n-tuple of distinct zeros
along a regular real arc. The parameter has a holomorphic extension. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

abbrev I := Icc (0:ℝ) 1
lemma zeroI : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
lemma oneI : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one

lemma interval_const (P : ℝ → Prop)
    (ho : ∀ t ∈ I, P t → ∀ᶠ u in 𝓝 t, P u)
    (hc : ∀ t ∈ I, ¬P t → ∀ᶠ u in 𝓝 t, ¬P u)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (h : P a) : P b := by
  let A := {t | P t}
  have hs : I ⊆ interior A ∪ interior Aᶜ := by
    intro t ht
    by_cases hp : P t
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (ho t ht hp))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (hc t ht hp))
  have hd : Disjoint (interior A) (interior Aᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  have hz : I ⊆ interior A := isPreconnected_Icc.subset_left_of_subset_union
    isOpen_interior isOpen_interior hd hs ⟨a,ha,mem_interior_iff_mem_nhds.mpr (ho a ha h)⟩
  exact interior_subset (hz hb)

variable {F : Family} {K : Set V} {n : ℕ} {p : Params}

def shifted (f : V → V) (p : Params) (x : V) := f x - affine p x
def slice (F : Family) (t : ℝ) (x : V) := F (t,x)
def Clear (K : Set V) (F : Family) := ∀ t ∈ I, Inward K (slice F t)
def matrixFamily (F : Family) (p : Params) (z : ℂ × V) := F z - affine p z.2

lemma smooth_matrix (h : ContDiff ℂ 2 F) (p : Params) : ContDiff ℂ 2 (matrixFamily F p) :=
  h.sub (smooth_aff.comp (contDiff_const.prod contDiff_snd))

lemma full_cont {F : ℂ × V → V} (h : ContDiff ℂ 2 F) :
    Continuous (fun z : Params × ℝ × V => val F z.1 z.2.1 z.2.2) := by
  have hh := h.continuous
  unfold val affine act;fun_prop

theorem arc_count (h : ContDiff ℂ 2 F) (hk : IsCompact K) (hr : Regular F p)
    (hi : Clear K (matrixFamily F p)) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I)
    (hm : Many n K (val F p a)) : Many n K (val F p b) := by
  have hg := (smooth_matrix h p).of_le (show (1:ℕ∞) ≤ 2 by norm_num)
  have rt (t : ℝ) (x : V) (_ : x ∈ K) (hx : val F p t x=0) :=
    regular_simple h hr hx
  apply interval_const (fun t => Many n K (val F p t)) _ _ a b ha hb hm
  · intro t ht hw
    have hw' := open_count (p:=(t:ℂ)) hg (rt t) (hi t ht) hw
    exact (Complex.continuous_ofReal.tendsto t).eventually hw'
  · intro t _ hw
    have hw' := closed_count (p:=(t:ℂ)) hg hk (rt t) hw
    exact (Complex.continuous_ofReal.tendsto t).eventually hw'

theorem clear_near (h : ContDiff ℂ 2 F) (hk : IsCompact K) (hi : Clear K F) :
    ∀ᶠ p in 𝓝 (0:Params), Clear K (matrixFamily F p) := by
  have hK : IsCompact (I ×ˢ (K \ interior K)) := isCompact_Icc.prod (hk.diff isOpen_interior)
  have hn : ∀ᶠ p in 𝓝 (0:Params), ∀ u ∈ (I ×ˢ (K \ interior K)),
      val F p u.1 u.2 ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro u hu
    apply (full_cont h).continuousAt.eventually_ne
    change val F 0 u.1 u.2 ≠ 0
    rw [val_zero]
    exact fun he => hu.2.2 (mem_interior_iff_mem_nhds.mpr (hi u.1 hu.1 _ hu.2.1 he))
  filter_upwards [hn] with p hp
  intro t ht x hx he
  by_contra hh
  exact hp (t,x) ⟨ht,hx,fun hw => hh (mem_interior_iff_mem_nhds.mp hw)⟩ he

#print axioms arc_count
end Plummer.Continuation
end

-- Transport.lean
/-! Transport a bound for all nearby regular affine perturbations.
Singular fibers along the original arc do not require a choice of a
continuous branch. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

def RegularOn (K : Set V) (f : V → V) := ∀ x ∈ K, f x=0 → Simple f x
def Stops (n : ℕ) (K : Set V) (f : V → V) :=
  ∀ᶠ p in 𝓝 (0:Params), RegularOn K (shifted f p) → ¬Many n K (shifted f p)

variable {F : Family} {K : Set V} {n : ℕ}

lemma slice_smooth (h : ContDiff ℂ 2 F) (t : ℝ) : ContDiff ℂ 2 (slice F t) :=
  h.comp (contDiff_const.prod contDiff_id)

lemma smooth_shifted {f : V → V} (h : ContDiff ℂ 2 f) :
    ContDiff ℂ 2 (fun z : Params × V => shifted f z.1 z.2) :=
  (h.comp contDiff_snd).sub smooth_aff

lemma shift_open {f : V → V} (h : ContDiff ℂ 2 f) {p : Params}
    (hr : RegularOn K (shifted f p)) (hi : Inward K (shifted f p))
    (hm : Many n K (shifted f p)) :
    ∀ᶠ q in 𝓝 p, Many n K (shifted f q) :=
  open_count (p:=p) ((smooth_shifted h).of_le (by norm_num)) hr hi hm

lemma regular_near (h : ContDiff ℂ 2 F) {p : Params} {P : Params → Prop}
    (he : ∀ᶠ q in 𝓝 p, P q) : ∃ q, Regular F q ∧ P q := by
  obtain ⟨q,hq,h'⟩ := (regular_dense h).inter_nhds_nonempty he
  exact ⟨q,hq,h'⟩

theorem transport (h : ContDiff ℂ 2 F) (hk : IsCompact K) (hi : Clear K F)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (h₀ : Stops n K (slice F a)) :
    Stops n K (slice F b) := by
  have h' := (clear_near h hk hi).and h₀
  filter_upwards [h'.eventually_nhds] with p hp
  intro hr hm
  have hi' : Inward K (shifted (slice F b) p) := hp.self_of_nhds.1 b hb
  have hh := shift_open (slice_smooth h b) hr hi' hm
  obtain ⟨q,hq,⟨hc,hf⟩,h₁⟩ := regular_near h (hp.and hh)
  have reg : RegularOn K (shifted (slice F a) q) := fun _ _ he => regular_simple h hq he
  exact hf reg (arc_count h hk hq hc b a hb ha h₁)

lemma at_zero (f : V → V) : shifted f 0 = f := by
  ext x <;> simp [shifted,affine_zero]

theorem start_stop {f : V → V} (h : ContDiff ℂ 2 f) (hk : IsCompact K)
    (hr : RegularOn K f) (hm : ¬Many n K f) : Stops n K f := by
  have hg := (smooth_shifted h).of_le (show (1:ℕ∞) ≤ 2 by norm_num)
  rw [← at_zero f] at hr hm
  exact (closed_count (p:=(0:Params)) hg hk hr hm).mono (fun _ hn _ => hn)

#print axioms transport
end Plummer.Continuation
end

-- Anchor.lean
/-! Even a singular zero contributes. A scalar linear perturbation
fixing the given zero makes it regular outside a finite exceptional set.
Nearby affine perturbations then have a zero in any prescribed neighborhood. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

def diag (a : ℂ) : Mat := ((a,0,0),(0,a,0),(0,0,a))
def anchor (x : V) (a : ℂ) : Params := (diag a,-(a • x))

lemma act_diag (a : ℂ) (x : V) : act (diag a) x = a • x := by
  ext <;> simp [act,diag,mul_comm]
lemma anchor_zero (x : V) : anchor x 0=0 := by simp [anchor,diag]
lemma anchor_fix (x : V) (a : ℂ) : affine (anchor x a) x = 0 := by
  simp [anchor,affine,act_diag]

variable {K : Set V} {x : V} {f : V → V}

lemma anchored {S : Set Params} (hs : S ∈ 𝓝 (0:Params)) (h : ContDiff ℂ 2 f)
    (he : f x=0) :
    ∃ p ∈ S, shifted f p x=0 ∧ Simple (shifted f p) x := by
  have hc : Continuous (anchor x) := by unfold anchor diag;fun_prop
  have hn : anchor x ⁻¹' S ∈ 𝓝 (0:ℂ) :=
    hc.continuousAt.preimage_mem_nhds (by rw [anchor_zero];exact hs)
  let T := (fderiv ℂ f x).toLinearMap
  obtain ⟨a,ha,ne⟩ := (infinite_of_mem_nhds _ hn).exists_not_mem_finite
    (Module.End.finite_hasEigenvalue T)
  refine ⟨anchor x a,ha,by rw [shifted,he,anchor_fix,sub_zero],?_⟩
  have hf := (h.differentiable (by norm_num) x).hasFDerivAt
  have hd : HasFDerivAt (affine (anchor x a)) (op (diag a)) x :=
    (op (diag a)).hasFDerivAt.add_const (-(a • x))
  have hg : HasFDerivAt (shifted f (anchor x a)) (fderiv ℂ f x - op (diag a)) x := hf.sub hd
  intro v hv
  rw [hg.fderiv,ContinuousLinearMap.sub_apply,op_apply,act_diag,sub_eq_zero] at hv
  by_contra nv
  exact ne (Module.End.hasEigenvalue_of_hasEigenvector
    (show Module.End.HasEigenvector T a v from ⟨Module.End.mem_eigenspace_iff.mpr hv,nv⟩))

def constantFamily (f : V → V) (z : ℂ × V) : V := f z.2

theorem no_stop_one (h : ContDiff ℂ 2 f) (hx : K ∈ 𝓝 x) (he : f x=0) :
    ¬Stops 1 K f := by
  intro h₀
  let S := {p : Params | RegularOn K (shifted f p) → ¬Many 1 K (shifted f p)}
  have hs : S ∈ 𝓝 (0:Params) := h₀
  obtain ⟨p,hp,eq,hs'⟩ := anchored (interior_mem_nhds.mpr hs) h he
  have hh := local_root (p:=p) ((smooth_shifted h).of_le (by norm_num)) hs'
  have h₁ : ∀ᶠ q in 𝓝 p, ∃ y ∈ K, shifted f q y=0 := local_exists hh eq hx
  have h₂ : ∀ᶠ q in 𝓝 p, q ∈ S := mem_interior_iff_mem_nhds.mp hp
  have hf : ContDiff ℂ 2 (constantFamily f) := h.comp contDiff_snd
  obtain ⟨q,hq,⟨y,hy,hf'⟩,hsq⟩ := regular_near hf (h₁.and h₂)
  have hr : RegularOn K (shifted f q) := fun z _ hz => regular_simple (t:=0) hf hq hz
  exact hsq hr ⟨fun _ => y,fun i j _ => Subsingleton.elim i j,fun _ => hy,fun _ => hf'⟩

#print axioms no_stop_one
end Plummer.Continuation
end

-- Persistence.lean
/-! Local persistence of every isolated zero under small affine
perturbations. Combined with transport, this replaces positivity of
local Brouwer degree for the polynomial family used here. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open Metric
def straight (f : V → V) (p : Params) (z : ℂ × V) : V :=
  f z.2 - z.1 • affine p z.2

variable {f : V → V} {K : Set V} {x : V} {n : ℕ}

lemma straight_smooth (h : ContDiff ℂ 2 f) (p : Params) :
    ContDiff ℂ 2 (straight f p) := by
  unfold straight affine act
  fun_prop

lemma straight_clear (h : ContDiff ℂ 2 f) (hk : IsCompact K) (hi : Inward K f) :
    ∀ᶠ p in 𝓝 (0:Params), Clear K (straight f p) := by
  have hK : IsCompact (I ×ˢ (K \ interior K)) := isCompact_Icc.prod (hk.diff isOpen_interior)
  have hc : Continuous (fun z : Params × ℝ × V => straight f z.1 (z.2.1,z.2.2)) := by
    have hf := h.continuous
    unfold straight affine act;fun_prop
  have hn : ∀ᶠ p in 𝓝 (0:Params), ∀ u ∈ (I ×ˢ (K \ interior K)),
      straight f p (u.1,u.2) ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro u hu
    apply hc.continuousAt.eventually_ne
    change straight f 0 (u.1,u.2) ≠ 0
    simp only [straight,affine_zero,smul_zero,sub_zero]
    exact fun he => hu.2.2 (mem_interior_iff_mem_nhds.mpr (hi _ hu.2.1 he))
  filter_upwards [hn] with p hp
  intro t ht y hy he
  by_contra hh
  exact hp (t,y) ⟨ht,hy,fun hw => hh (mem_interior_iff_mem_nhds.mp hw)⟩ he

lemma zero_persists (h : ContDiff ℂ 2 f) (hk : IsCompact K) (hi : Inward K f)
    (hx : K ∈ 𝓝 x) (he : f x=0) :
    ∀ᶠ p in 𝓝 (0:Params), ∃ y ∈ K, shifted f p y = 0 := by
  filter_upwards [straight_clear h hk hi] with p hc
  by_contra hn
  push_neg at hn
  have z : slice (straight f p) 0=f := by funext y;simp [slice,straight]
  have o : slice (straight f p) 1=shifted f p := by funext y;simp [slice,straight,shifted]
  have hf := straight_smooth h p
  have hs := slice_smooth hf 1
  have hh : Stops 1 K (slice (straight f p) 1) := by
    apply start_stop hs hk
    · rw [o]; exact fun y hy eq => False.elim (hn y hy eq)
    · rw [o]
      rintro ⟨w,_,hw,eq⟩
      exact hn (w 0) (hw 0) (eq 0)
  have ht := transport hf hk hc 1 0 oneI zeroI hh
  rw [z] at ht
  exact no_stop_one h hx he ht

def Isolated (K : Set V) (f : V → V) :=
  ∀ x ∈ K, f x=0 → ∀ᶠ y in 𝓝 x, f y=0 → y=x

lemma isolated_of_finite (hi : Inward K f) (hf : {x ∈ K | f x=0}.Finite) : Isolated K f := by
  intro x hx ex
  have hn : ({y ∈ K | f y=0} \ {x})ᶜ ∈ 𝓝 x :=
    ((hf.diff {x}).isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [hn,hi x hx ex] with y h yk
  intro ey
  by_contra hne
  exact h ⟨⟨yk,ey⟩,hne⟩

lemma isolated_persists (h : ContDiff ℂ 2 f) (hs : ∀ᶠ y in 𝓝 x, f y=0 → y=x)
    (he : f x=0) (W : Set V) (hw : W ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 (0:Params), ∃ y ∈ W, shifted f p y = 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show {y | f y=0 → y=x} ∩ W ∈ 𝓝 x from inter_mem hs hw)
  have hx := closedBall_mem_nhds x hr
  have hi : Inward (closedBall x r) f := by
    intro y hy ey
    rw [(hb hy).1 ey];exact hx
  filter_upwards [zero_persists h (isCompact_closedBall x r) hi hx he] with p hp
  obtain ⟨y,hy,eq⟩ := hp
  exact ⟨y,(hb hy).2,eq⟩

theorem finish (h : ContDiff ℂ 2 f) (hi : Inward K f) (hf : Isolated K f)
    (h₀ : Stops n K f) : ¬Many n K f := by
  intro hm
  have hi' := hi
  have hm' := hm
  rw [← at_zero f] at hi' hm'
  have hp : ∀ᶠ p in 𝓝 (0:Params), Many n K (shifted f p) := by
    apply persist_many (G:=shifted f) hi' hm'
    intro x hx he
    rw [at_zero] at he
    exact isolated_persists h (hf _ hx he) he
  have hg : ContDiff ℂ 2 (constantFamily f) := h.comp contDiff_snd
  obtain ⟨p,hp',ht,hn⟩ := regular_near hg (hp.and h₀)
  exact hn (fun _ _ he => regular_simple (t:=0) hg hp' he) ht

#print axioms isolated_persists
#print axioms finish
end Plummer.Continuation
end

-- Quadratic.lean
/-! Pair arithmetic modulo a quadratic. Multiplication and reduction
are scaled by the leading coefficient, so the resultant identity
does not require division or a nonzero leading coefficient. -/
noncomputable section
namespace Plummer.Elimination
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

abbrev Line (R : Type*) := R × R

structure Quad (R : Type*) where
  a : R
  b : R
  c : R

namespace Quad
variable {R : Type*} [CommRing R] (p : Quad R)

def eval (x : R) := p.a*x^2+p.b*x+p.c
def ev (u : Line R) (x : R) := u.1+u.2*x
def red (q : Quad R) (s : R) : Line R :=
  (s*(p.a*q.c-p.c*q.a),s*(p.a*q.b-p.b*q.a))
def mul (u v : Line R) : Line R :=
  (p.a*u.1*v.1-p.c*u.2*v.2,p.a*(u.1*v.2+u.2*v.1)-p.b*u.2*v.2)
def N (u : Line R) := p.a*u.1^2-p.b*u.1*u.2+p.c*u.2^2
def cube (u : Line R) : Line R := p.mul (p.mul u u) u
def combine (u v : Line R) : Line R :=
  let y := p.mul (p.mul (0,1) (0,1)) (p.cube u)
  let z := p.cube v
  (y.1-p.a^2*z.1,y.2-p.a^2*z.2)

lemma ev_mul (u v : Line R) {x : R} (h : p.eval x=0) :
    ev (p.mul u v) x=p.a*ev u x*ev v x := by
  dsimp only [ev,mul]
  unfold eval at h
  linear_combination -u.2*v.2*h

lemma ev_red (q : Quad R) (s : R) {x : R} (h : p.eval x=0) :
    ev (p.red q s) x=p.a*s*q.eval x := by
  dsimp only [ev,red,eval]
  unfold eval at h
  linear_combination -q.a*s*h

lemma ev_cube (u : Line R) {x : R} (h : p.eval x=0) :
    ev (p.cube u) x=p.a^2*(ev u x)^3 := by
  rw [cube,p.ev_mul _ _ h,p.ev_mul _ _ h];ring

lemma ev_combine (u v : Line R) {x : R} (h : p.eval x=0) :
    ev (p.combine u v) x=p.a^4*(x^2*(ev u x)^3-(ev v x)^3) := by
  have eq : ev (p.combine u v) x =
      ev (p.mul (p.mul (0,1) (0,1)) (p.cube u)) x - p.a^2*ev (p.cube v) x := by
    dsimp only [ev,combine];ring
  rw [eq,p.ev_mul _ _ h,p.ev_mul _ _ h,p.ev_cube u h,p.ev_cube v h]
  simp only [ev,zero_add,one_mul];ring

lemma vanish (u : Line R) {x : R} (h : p.eval x=0) (he : ev u x=0) : p.N u=0 := by
  unfold ev at he
  unfold eval at h
  rw [N,eq_neg_of_add_eq_zero_left he]
  linear_combination u.2^2*h

lemma N_mul (u v : Line R) : p.N (p.mul u v) = p.a*p.N u*p.N v := by
  dsimp only [N,mul];ring

lemma combine_zero (u : Line R) :
    p.combine u (0,0) = p.mul (p.mul (0,1) (0,1)) (p.cube u) := by
  simp [combine,cube,mul]

lemma eliminate (q r : Quad R) (s t : R) {y : R} (h : p.eval (y^3)=0)
    (he : y^2*(s*q.eval (y^3))=t*r.eval (y^3)) :
    p.N (p.combine (p.red q s) (p.red r t))=0 := by
  apply p.vanish _ h
  rw [p.ev_combine _ _ h,p.ev_red _ _ h,p.ev_red _ _ h]
  have e := congrArg (fun z : R => z^3) he
  dsimp only at e
  linear_combination p.a^7*e

end Quad
end Plummer.Elimination
end

-- Eliminant.lean
/-! Project to z = s₃/s₁. The auxiliary variable y = s₂/s₁ occurs
in a quadratic in y³ and in a second equation with a factor y².
Cube the second equation and reduce it modulo the quadratic. -/
noncomputable section
namespace Plummer.Elimination
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

def Q1 (H a b c m o z : R) : Quad R :=
  ⟨o*(H+c)-m*z^2*(H+a),
    o*(2*H*(1+z^3)+(b+c-a)*z^3)-m*z^2*(2*H*(1+z^3)+a+b-c),
    o*(H*(1+z^3)^2+b*(z^3)^2)-m*z^2*(H*(1+z^3)^2+b)⟩

def Q2 (H a b c z : R) : Quad R :=
  ⟨H,2*H*(1+z^3),H*(1+z^3)^2+a*(z^3)^2+c+(c+a-b)*z^3⟩

def Q3 (H a b c z : R) : Quad R :=
  ⟨H+a,2*H*(1+z^3)+a+b-c,H*(1+z^3)^2+b⟩

def res (H a b c m n o z : R) : R :=
  let p := Q1 H a b c m o z
  p.N (p.combine (p.red (Q2 H a b c z) o) (p.red (Q3 H a b c z) (n*z^2)))

namespace Quad
def push (φ : R →+* S) (p : Quad R) : Quad S := ⟨φ p.a,φ p.b,φ p.c⟩
def pushL (φ : R →+* S) (u : Line R) : Line S := (φ u.1,φ u.2)
variable (φ : R →+* S) (p q : Quad R) (u v : Line R)
lemma push_N : φ (p.N u)=(push φ p).N (pushL φ u) := by simp [N,push,pushL]
lemma push_mul : pushL φ (p.mul u v)=(push φ p).mul (pushL φ u) (pushL φ v) := by
  simp [pushL,mul,push]
lemma push_red (a : R) : pushL φ (p.red q a)=(push φ p).red (push φ q) (φ a) := by
  simp [pushL,red,push]
lemma push_cube : pushL φ (p.cube u)=(push φ p).cube (pushL φ u) := by
  rw [cube,push_mul,push_mul];rfl
lemma push_combine :
    pushL φ (p.combine u v)=(push φ p).combine (pushL φ u) (pushL φ v) := by
  have h (y z : Line R) :
      pushL φ (y.1-p.a^2*z.1,y.2-p.a^2*z.2)=
      ((pushL φ y).1-(push φ p).a^2*(pushL φ z).1,
       (pushL φ y).2-(push φ p).a^2*(pushL φ z).2) := by simp [pushL,push]
  dsimp only [combine]
  rw [h,push_mul,push_mul,push_cube,push_cube,show pushL φ (0,1)=(0,1) by simp [pushL]]
end Quad

lemma res_map (φ : R →+* S) (H a b c m n o z : R) :
    φ (res H a b c m n o z) =
      res (φ H) (φ a) (φ b) (φ c) (φ m) (φ n) (φ o) (φ z) := by
  dsimp only [res]
  rw [Quad.push_N,Quad.push_combine,Quad.push_red,Quad.push_red]
  have ht : φ 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  simp [Q1,Q2,Q3,Quad.push,ht]

def polynomial (H a b c m n o : R) : R[X] :=
  res (C H) (C a) (C b) (C c) (C m) (C n) (C o) X

lemma eval_polynomial (H a b c m n o z : R) :
    (polynomial H a b c m n o).eval z = res H a b c m n o z := by
  change (evalRingHom z) (polynomial H a b c m n o) = _
  rw [polynomial,res_map]
  simp

lemma norm_at_zero (H a b c m o : R) :
    (Q1 H a b c m o 0).N ((Q1 H a b c m o 0).red (Q2 H a b c 0) o) =
      o^5*c^3*(H+c)*(4*H+c) := by
  simp [Q1,Q2,Quad.N,Quad.red]
  ring

end Plummer.Elimination
end

-- Projection.lean
/-! Every closed-sector root projects to one of finitely many ratios.
The eliminant has a nonzero constant coefficient for all allowed data. -/
noncomputable section
namespace Plummer.Elimination
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open Polynomial

lemma res_at_zero {H a b c m n o : ℂ} (hh : H ≠ 0) (hc : c ≠ 0) (ho : o ≠ 0)
    (hs : H+c ≠ 0) (ht : 4*H+c ≠ 0) : res H a b c m n o 0 ≠ 0 := by
  let p := Q1 H a b c m o 0
  let u := p.red (Q2 H a b c 0) o
  have ha : p.a ≠ 0 := by simpa [p,Q1] using (mul_ne_zero ho hs)
  have h1 : p.N (0,1) ≠ 0 := by simpa [p,Quad.N,Q1] using (mul_ne_zero ho hh)
  have h2 : p.N u ≠ 0 := by
    dsimp only [u,p]; rw [norm_at_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ho) (pow_ne_zero _ hc)) hs) ht
  have e : p.red (Q3 H a b c 0) (n*0^2) = (0,0) := by simp [Quad.red]
  change p.N (p.combine u (p.red (Q3 H a b c 0) (n*0^2))) ≠ 0
  rw [e,p.combine_zero,Quad.cube,p.N_mul,p.N_mul,p.N_mul,p.N_mul]
  exact mul_ne_zero (mul_ne_zero ha (mul_ne_zero (mul_ne_zero ha h1) h1))
    (mul_ne_zero (mul_ne_zero ha (mul_ne_zero (mul_ne_zero ha h2) h2)) h2)

lemma project {H a b c m n o s y z K : ℂ} (hn : s ≠ 0)
    (hs : s^3+(s*y)^3+(s*z)^3=1)
    (e₁ : s^2*(H+c*((s*y)^3)^2+b*((s*z)^3)^2+(b+c-a)*(s*y)^3*(s*z)^3)=m*K)
    (e₂ : (s*y)^2*(H+a*((s*z)^3)^2+c*(s^3)^2+(c+a-b)*(s*z)^3*s^3)=n*K)
    (e₃ : (s*z)^2*(H+b*(s^3)^2+a*((s*y)^3)^2+(a+b-c)*s^3*(s*y)^3)=o*K) :
    res H a b c m n o z=0 := by
  apply Quad.eliminate _ _ _ _ _ (y:=y)
  · apply mul_left_cancel₀ (pow_ne_zero 8 hn)
    dsimp only [Q1,Quad.eval]
    linear_combination o*e₁-m*e₃ + s^2*(o-m*z^2)*H*(s^3*(1+y^3+z^3)+1)*hs
  · apply mul_left_cancel₀ (pow_ne_zero 8 hn)
    dsimp only [Q2,Q3,Quad.eval]
    linear_combination o*e₂-n*e₃ + s^2*(o*y^2-n*z^2)*H*(s^3*(1+y^3+z^3)+1)*hs

end Plummer.Elimination

noncomputable section
namespace Plummer.Triangle
open Elimination Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {d : Triangle}

def projection (d : Triangle) : ℂ[X] := polynomial (d.H:ℂ) d.a d.b d.c d.m d.n d.o

lemma projection_ne (d : Triangle) : d.projection ≠ 0 := by
  have hp := d.hp
  have cp := d.cp
  have hz : (d.H:ℂ)+d.c ≠ 0 := by exact_mod_cast (show d.H+d.c ≠ 0 by positivity)
  have hz' : 4*(d.H:ℂ)+d.c ≠ 0 := by exact_mod_cast (show 4*d.H+d.c ≠ 0 by positivity)
  have e : d.projection.eval 0 ≠ 0 := by
    rw [projection,eval_polynomial]
    exact res_at_zero (Complex.ofReal_ne_zero.mpr d.hp.ne') (Complex.ofReal_ne_zero.mpr d.cp.ne')
      (Complex.ofReal_ne_zero.mpr d.op.ne') hz hz'
  exact fun h => e (by rw [h,eval_zero])

lemma Root.projected (q : Root d) : q.u/q.s ∈ d.projection.roots := by
  rw [mem_roots d.projection_ne,IsRoot,projection,eval_polynomial]
  apply project (K:=q.K) q.ns (y:=q.t/q.s)
  all_goals rw [mul_div_cancel₀ _ q.ns,mul_div_cancel₀ _ q.ns]
  · exact q.sum
  · exact q.e₁
  · exact q.e₂
  · exact q.e₃

#print axioms Root.projected
end Plummer.Triangle
end
end

-- FiniteFiber.lean
/-! Finiteness without invoking a projective intersection theorem.
Two ratio eliminants leave only a cubic choice of scale. -/
noncomputable section
open Set Polynomial
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1400000

def choices (w : ℂ) : Set ℂ := {z | z^3=w}

lemma finite_choices (w : ℂ) : (choices w).Finite := by
  let p : ℂ[X] := X^3-C w
  have hn : p ≠ 0 := by
    intro he
    have e₀ := congrArg (eval (0:ℂ)) he
    have e₁ := congrArg (eval (1:ℂ)) he
    simp [p] at e₀ e₁
    simp [e₀] at e₁
  apply (p.roots.toFinset.finite_toSet).subset
  intro z hz
  have he : z^3=w := hz
  simp [Multiset.mem_toFinset,mem_roots hn,IsRoot]
  simp [p,he]

def allowed (d : Triangle) := (↑d.projection.roots.toFinset : Set ℂ)
lemma finite_allowed (d : Triangle) : d.allowed.Finite := Finset.finite_toSet _
lemma Root.allowed {d : Triangle} (q : Root d) : q.u/q.s ∈ d.allowed :=
  Multiset.mem_toFinset.mpr q.projected

def scaleCube (a b : ℂ) := (1+(b⁻¹)^3+a^3)⁻¹
def liftTriple (a b z : ℂ) : Compact.Triple := (z,b⁻¹*z,a*z)

lemma by_scaling {s t u a b : ℂ} (hs : s≠0) (_ht : t≠0)
    (hz : s^3+t^3+u^3=1) (ha : u/s=a) (hb : s/t=b) :
    s ∈ choices (scaleCube a b) ∧ liftTriple a b s=(s,t,u) := by
  have h1 : b⁻¹*s=t := by rw [← hb,inv_div,div_mul_cancel₀ _ hs]
  have h2 : a*s=u := by rw [← ha,div_mul_cancel₀ _ hs]
  have he : (1+(b⁻¹)^3+a^3)*s^3=1 := by
    rw [add_mul,add_mul,one_mul,← mul_pow,← mul_pow,h1,h2,hz]
  exact ⟨(inv_eq_of_mul_eq_one_right he).symm,by rw [liftTriple,h1,h2]⟩

theorem finite_fiber (d : Triangle) : (range (@coords d)).Finite := by
  let S := ⋃ a ∈ d.allowed, ⋃ b ∈ d.cycle.allowed,
    (liftTriple a b) '' (choices (scaleCube a b))
  have hs : S.Finite := d.finite_allowed.biUnion fun a _ =>
    d.cycle.finite_allowed.biUnion fun b _ => (finite_choices _).image _
  apply hs.subset
  rintro _ ⟨q,rfl⟩
  obtain ⟨hh,eq⟩ := by_scaling q.ns q.nt q.sum rfl rfl
  exact mem_iUnion₂.mpr ⟨_,q.allowed,mem_iUnion₂.mpr ⟨_,q.cycle.allowed,q.s,hh,eq⟩⟩

#print axioms finite_fiber
end Plummer.Triangle
end

-- System.lean
/-! The holomorphic map in intrinsic coordinates, and a compact
counting region cut out by the three sectors and a large ball. -/
noncomputable section
open Set Filter Topology
open Plummer.Continuation
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def quad (H a b c v w : ℂ) : ℂ := H+c*v^2+b*w^2+(b+c-a)*v*w

def system (H a b c m n o : ℂ) (z : V) : V :=
  let r₁ := quad H a b c (z.2.1^3) (z.2.2^3)
  let r₂ := quad H b c a (z.2.2^3) (z.1^3)
  let r₃ := quad H c a b (z.1^3) (z.2.1^3)
  (z.1^3+z.2.1^3+z.2.2^3-1,
    o*(z.1^2*r₁)-m*(z.2.2^2*r₃),o*(z.2.1^2*r₂)-n*(z.2.2^2*r₃))

lemma system_iff (H a b c m n o : ℂ) (z : V) :
    system H a b c m n o z = 0 ↔ Compact.U z=1 ∧
      o*(z.1^2*quad H a b c (z.2.1^3) (z.2.2^3))=m*(z.2.2^2*quad H c a b (z.1^3) (z.2.1^3)) ∧
      o*(z.2.1^2*quad H b c a (z.2.2^3) (z.1^3))=n*(z.2.2^2*quad H c a b (z.1^3) (z.2.1^3)) := by
  change system H a b c m n o z = ((0:ℂ),(0:ℂ),(0:ℂ)) ↔ _
  simp only [system,Prod.mk.injEq,sub_eq_zero,Compact.U]

def sys (d : Triangle) : V → V := system d.H d.a d.b d.c d.m d.n d.o
def sector (z : V) := inSector z.1 ∧ inSector z.2.1 ∧ inSector z.2.2
def cap (B : ℝ) := {z : V | ‖z‖ ≤ B ∧ sector z}
def BoundedAt (B : ℝ) (d : Triangle) :=
  ∀ z, sector z → sys d z=0 → ‖z‖ < B
def Safe (d : Triangle) := d.equalSides ∨ ¬d.strong

variable {d : Triangle} {B : ℝ}
lemma root_of_zero (z : V) (hs : sector z) (he : d.sys z=0) :
    ∃ q : Root d, coords q=z := by
  obtain ⟨hz,h1,h2⟩ := (system_iff _ _ _ _ _ _ _ z).mp he
  let K := z.2.2^2*quad d.H d.c d.a d.b (z.1^3) (z.2.1^3)/(d.o:ℂ)
  have hn := Complex.ofReal_ne_zero.mpr d.op.ne'
  refine ⟨⟨z.1,z.2.1,z.2.2,K,hs.1,hs.2.1,hs.2.2,hz,?_,?_,?_⟩,rfl⟩
  · dsimp only [K]
    rw [← mul_div_assoc,eq_div_iff hn,mul_comm]
    exact h1
  · dsimp only [K]
    rw [← mul_div_assoc,eq_div_iff hn,mul_comm]
    exact h2
  · dsimp only [K];rw [mul_div_cancel₀ _ hn];rfl

lemma Root.zero (q : Root d) : d.sys (coords q)=0 := by
  apply (system_iff _ _ _ _ _ _ _ _).mpr
  refine ⟨q.sum,?_,?_⟩
  · change (d.o:ℂ)*(q.s^2*R _ _ _ _ _ _)=(d.m:ℂ)*(q.u^2*R _ _ _ _ _ _)
    dsimp only [coords]
    rw [q.e₁,q.e₃];ring
  · change (d.o:ℂ)*(q.t^2*R _ _ _ _ _ _)=(d.n:ℂ)*(q.u^2*R _ _ _ _ _ _)
    dsimp only [coords]
    rw [q.e₂,q.e₃];ring

lemma cap_compact (B : ℝ) : IsCompact (cap B) := by
  have hc : IsClosed {z : V | sector z} := by
    simp only [sector,setOf_and]
    exact (Compact.sector_closed continuous_fst).inter
      ((Compact.sector_closed (by fun_prop)).inter (Compact.sector_closed (by fun_prop)))
  have h : cap B=Metric.closedBall (0:V) B ∩ {z | sector z} := by
    ext z;simp [cap,Metric.mem_closedBall]
  rw [h];exact (isCompact_closedBall _ _).inter_right hc

lemma narrow (h : d.Safe) (q : Root d) : interior (coords q) := by
  have he := (Compact.sector_iff _).mp q.ss
  have ht := (Compact.sector_iff _).mp q.st
  have hu := (Compact.sector_iff _).mp q.su
  have no : ¬(‖q.s‖=2*q.s.re ∨ ‖q.t‖=2*q.t.re ∨ ‖q.u‖=2*q.u.re) := by
    intro e;obtain ⟨ne,st⟩ := q.boundary e
    exact h.elim ne (fun hh => hh st)
  push_neg at no
  exact ⟨he.lt_of_ne no.1,ht.lt_of_ne no.2.1,hu.lt_of_ne no.2.2⟩

lemma cap_nhd {z : V} (hl : ‖z‖ < B) (hs : interior z) : cap B ∈ 𝓝 z := by
  have e {w : ℂ} (h : ‖w‖ < 2*w.re) : ∀ᶠ y in 𝓝 w, inSector y := by
    have g : ∀ᶠ y : ℂ in 𝓝 w, ‖y‖ < 2*y.re :=
      (isOpen_lt continuous_norm (continuous_const.mul Complex.continuous_re)).mem_nhds h
    exact g.mono fun y hy => (Compact.sector_iff _).mpr hy.le
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hl),
    continuous_fst.continuousAt.eventually (e hs.1),
    (continuous_fst.comp continuous_snd).continuousAt.eventually (e hs.2.1),
    (continuous_snd.comp continuous_snd).continuousAt.eventually (e hs.2.2)]
    with y hy h1 h2 h3
  exact ⟨le_of_lt hy,h1,h2,h3⟩

theorem inward (h : d.Safe) (hb : BoundedAt B d) : Inward (cap B) d.sys := by
  intro z hz he
  obtain ⟨q,rfl⟩ := root_of_zero z hz.2 he
  exact cap_nhd (hb _ hz.2 he) (narrow h q)

lemma isolated (hi : Inward (cap B) d.sys) : Isolated (cap B) d.sys := by
  apply isolated_of_finite hi
  exact d.finite_fiber.subset fun z hz => root_of_zero z hz.1.2 hz.2

theorem real_bound (hb : BoundedAt B d) (hn : ¬Many 8 (cap B) d.sys) :
    AtMostSeven d.sectorRoots := by
  intro f hf h
  apply hn
  have he : ∀ i, sector (f i) ∧ d.sys (f i)=0 := by
    intro i
    obtain ⟨q,hq⟩ := (hf i).2
    rw [← hq];exact ⟨⟨q.ss,q.st,q.su⟩,q.zero⟩
  exact ⟨f,h,fun i => ⟨(hb _ (he i).1 (he i).2).le,(he i).1⟩,fun i => (he i).2⟩

#print axioms inward
#print axioms real_bound
end Plummer.Triangle
end

-- Gauge.lean
/-! A uniformly valid real frame for compact families of intrinsic
data, including families with the first two mass parameters vanishing. -/
noncomputable section
open Set Filter Topology
open Plummer.Continuation
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open Real
lemma gauge_eq {a b c x y z H u v w : ℂ} (ha : a=y^2+z^2)
    (hb : b=x^2) (hc : c=(x-y)^2+z^2) (ht : u+v+w=1) :
    quad H a b c v w = (x*u+y*v-x)^2+(z*v)^2+H ∧
    quad H b c a w u = (x*u+y*v-y)^2+(z*v-z)^2+H ∧
    quad H c a b u v = (x*u+y*v)^2+(z*v)^2+H := by
  rw [ha,hb,hc,show w=1-u-v by linear_combination ht]
  unfold quad
  constructor
  · ring
  constructor <;> ring

lemma to_gauge {a b c x y z H m n o : ℝ} {s : V}
    (ha : a=y^2+z^2) (hb : b=x^2) (hc : c=(x-y)^2+z^2) (ho : 0 < o)
    (he : system H a b c m n o s=0) :
    Compact.U s=1 ∧
    s.1^2*(((x:ℂ)*s.1^3+y*s.2.1^3-x)^2+((z:ℂ)*s.2.1^3)^2+H) =
      ((m/o:ℝ):ℂ)*s.2.2^2*(((x:ℂ)*s.1^3+y*s.2.1^3)^2+((z:ℂ)*s.2.1^3)^2+H) ∧
    s.2.1^2*(((x:ℂ)*s.1^3+y*s.2.1^3-y)^2+((z:ℂ)*s.2.1^3-z)^2+H) =
      ((n/o:ℝ):ℂ)*s.2.2^2*(((x:ℂ)*s.1^3+y*s.2.1^3)^2+((z:ℂ)*s.2.1^3)^2+H) := by
  obtain ⟨hs,e₁,e₂⟩ := (system_iff _ _ _ _ _ _ _ _).mp he
  obtain ⟨h₁,h₂,h₃⟩ := gauge_eq (H:=(H:ℂ)) (x:=(x:ℂ)) (y:=(y:ℂ)) (z:=(z:ℂ))
    (a:=(a:ℂ)) (b:=(b:ℂ)) (c:=(c:ℂ))
    (u:=s.1^3) (v:=s.2.1^3) (w:=s.2.2^3)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) hs
  refine ⟨hs,?_,?_⟩
  · rw [← h₁,← h₃,Complex.ofReal_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      eq_div_iff (Complex.ofReal_ne_zero.mpr ho.ne')]
    linear_combination e₁
  · rw [← h₂,← h₃,Complex.ofReal_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      eq_div_iff (Complex.ofReal_ne_zero.mpr ho.ne')]
    linear_combination e₂

structure Data (X : Type*) [TopologicalSpace X] where
  H : X → ℝ
  a : X → ℝ
  b : X → ℝ
  c : X → ℝ
  m : X → ℝ
  n : X → ℝ
  o : X → ℝ
  ch : Continuous H
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  cm : Continuous m
  cn : Continuous n
  co : Continuous o
  bp : ∀ x, 0 < b x
  mp : ∀ x, 0 ≤ m x
  np : ∀ x, 0 ≤ n x
  op : ∀ x, 0 < o x
  area : ∀ x, 0 < 4*a x*b x-(a x+b x-c x)^2

namespace Data
variable {X : Type*} [TopologicalSpace X] (D : Data X)
def x (p : X) := √(D.b p)
def y (p : X) := (D.a p+D.b p-D.c p)/(2*D.x p)
def z (p : X) := √(D.a p-D.y p^2)
lemma xp (p : X) : 0 < D.x p := sqrt_pos_of_pos (D.bp p)
lemma xs (p : X) : D.b p=D.x p^2 := (sq_sqrt (D.bp p).le).symm
lemma xy (p : X) : 2*D.x p*D.y p=D.a p+D.b p-D.c p :=
  mul_div_cancel₀ _ (mul_pos (by norm_num) (D.xp p)).ne'
lemma valid (p : X) : 0 < D.a p-D.y p^2 := by
  have e := D.area p
  rw [← D.xy p,D.xs p] at e
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*D.x p^2 by positivity)
  linarith only [e]
lemma za (p : X) : D.a p=D.y p^2+D.z p^2 := by
  rw [z,sq_sqrt (D.valid p).le];ring
lemma zc (p : X) : D.c p=(D.x p-D.y p)^2+D.z p^2 := by
  linarith only [D.xs p,D.za p,D.xy p]
lemma cx : Continuous D.x := D.cb.sqrt
lemma cy : Continuous D.y := ((D.ca.add D.cb).sub D.cc).div (continuous_const.mul D.cx)
  (fun p => (mul_pos (by norm_num) (D.xp p)).ne')

def realize : Compact.Family X where
  a := D.x
  b := D.y
  c := D.z
  H := D.H
  m := fun p => D.m p/D.o p
  n := fun p => D.n p/D.o p
  acont := D.cx
  bcont := D.cy
  ccont := (D.ca.sub (D.cy.pow 2)).sqrt
  hcont := D.ch
  mcont := D.cm.div D.co (fun p => (D.op p).ne')
  ncont := D.cn.div D.co (fun p => (D.op p).ne')
  apos := D.xp
  cpos := fun p => sqrt_pos_of_pos (D.valid p)
  mnonneg := fun p => div_nonneg (D.mp p) (D.op p).le
  nnonneg := fun p => div_nonneg (D.np p) (D.op p).le

def poly (p : X) : V → V := system (D.H p) (D.a p) (D.b p) (D.c p) (D.m p) (D.n p) (D.o p)

theorem bounded [CompactSpace X] :
    ∃ B : ℝ, ∀ p : X, ∀ s : V, sector s → D.poly p s=0 → ‖s‖ < B := by
  obtain ⟨B,hB⟩ := D.realize.uniform_bound
  refine ⟨B+1,?_⟩
  intro p s hs he
  obtain ⟨hu,h1,h2⟩ := to_gauge (D.za p) (D.xs p) (D.zc p) (D.op p) he
  exact lt_of_le_of_lt (hB p s ⟨hu,hs.1,hs.2.1,hs.2.2,h1,h2⟩) (by linarith)

#print axioms bounded
end Data
end Plummer.Triangle
end

-- Segment.lean
/-! Straight arcs in squared sides and mass parameters. The zero count
is transported only on arcs without roots on sector faces. -/
noncomputable section
open Set Filter Topology
open Plummer.Continuation
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def lin (x y t : ℝ) := (1-t)*x+t*y
def line (x y : ℝ) (t : ℂ) := (1-t)*x+t*y
lemma lin_pos {x y t : ℝ} (ht : t ∈ I) (hx : 0 < x) (hy : 0 < y) : 0 < lin x y t := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h];simpa [lin] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)
lemma lin_le {x y t : ℝ} (ht : t ∈ I) (h : x ≤ y) : x ≤ lin x y t := by
  unfold lin;linarith only [mul_nonneg ht.1 (sub_nonneg.mpr h)]
lemma lin_same (x t : ℝ) : lin x x t=x := by unfold lin;ring
lemma line_eq (x y t : ℝ) : line x y (t:ℂ) = (lin x y t:ℂ) := by unfold line lin;push_cast;rfl

def Admissible (d e : Triangle) := ∀ t ∈ I,
  0 < 4*lin d.a e.a t*lin d.b e.b t-(lin d.a e.a t+lin d.b e.b t-lin d.c e.c t)^2

variable {d e : Triangle}

def mix (h : Admissible d e) (t : I) : Triangle :=
  ⟨lin d.H e.H t,lin d.a e.a t,lin d.b e.b t,lin d.c e.c t,
   lin d.m e.m t,lin d.n e.n t,lin d.o e.o t,lin_pos t.2 d.hp e.hp,lin_pos t.2 d.ap e.ap,
   lin_pos t.2 d.bp e.bp,lin_pos t.2 d.cp e.cp,lin_pos t.2 d.mp e.mp,
   lin_pos t.2 d.np e.np,lin_pos t.2 d.op e.op,h _ t.2⟩

def segment (h : Admissible d e) : Data I where
  H t := (mix h t).H
  a t := (mix h t).a
  b t := (mix h t).b
  c t := (mix h t).c
  m t := (mix h t).m
  n t := (mix h t).n
  o t := (mix h t).o
  ch := by dsimp only [mix,lin];fun_prop
  ca := by dsimp only [mix,lin];fun_prop
  cb := by dsimp only [mix,lin];fun_prop
  cc := by dsimp only [mix,lin];fun_prop
  cm := by dsimp only [mix,lin];fun_prop
  cn := by dsimp only [mix,lin];fun_prop
  co := by dsimp only [mix,lin];fun_prop
  bp t := (mix h t).bp
  mp t := (mix h t).mp.le
  np t := (mix h t).np.le
  op t := (mix h t).op
  area t := (mix h t).area

def arc (d e : Triangle) (z : ℂ × V) : V :=
  system (line d.H e.H z.1) (line d.a e.a z.1) (line d.b e.b z.1)
    (line d.c e.c z.1) (line d.m e.m z.1) (line d.n e.n z.1) (line d.o e.o z.1) z.2

lemma arc_smooth (d e : Triangle) : ContDiff ℂ 2 (arc d e) := by
  unfold arc system quad line
  dsimp only
  fun_prop

lemma arc_eq (h : Admissible d e) (t : I) : slice (arc d e) t = (mix h t).sys := by
  funext z
  simp only [slice,arc,line_eq,mix,sys]

lemma arc_zero (d e : Triangle) : slice (arc d e) 0=d.sys := by
  funext z;simp [slice,arc,sys,line]
lemma arc_one (d e : Triangle) : slice (arc d e) 1=e.sys := by
  funext z;simp [slice,arc,sys,line]
lemma sys_smooth (d : Triangle) : ContDiff ℂ 2 d.sys := by
  rw [← arc_zero d d];exact slice_smooth (arc_smooth _ _) _

def Controlled (d : Triangle) :=
  ∀ᶠ B in atTop, BoundedAt B d ∧ Stops 8 (cap B) d.sys

lemma control_across (h : Admissible d e) (hi : ∀ t, Safe (mix h t))
    (he : Controlled e) : Controlled d := by
  obtain ⟨C,hC⟩ := (segment h).bounded
  filter_upwards [he,eventually_ge_atTop C] with B hB hb
  have hd (t : I) : BoundedAt B (mix h t) :=
    fun z hs hz => (hC t z hs hz).trans_le hb
  have hc : Clear (cap B) (arc d e) := by
    intro t ht
    rw [arc_eq h ⟨t,ht⟩]
    exact inward (hi _) (hd _)
  have bh : BoundedAt B d := by
    intro z hs hz
    apply hd ⟨0,zeroI⟩ z hs
    rw [← arc_eq,arc_zero];exact hz
  have he' := hB.2
  rw [← arc_one d e] at he'
  have ht := transport (arc_smooth d e) (cap_compact B) hc 1 0 oneI zeroI he'
  rw [arc_zero] at ht
  exact ⟨bh,ht⟩

theorem count_of_control (h : Controlled d) (hs : d.Safe) : AtMostSeven d.sectorRoots := by
  obtain ⟨B,hB,hg⟩ := h.exists
  have hi := inward hs hB
  exact real_bound hB (finish d.sys_smooth hi (isolated hi) hg)

#print axioms control_across
#print axioms count_of_control
end Plummer.Triangle
end

-- Deform.lean
/-! Two arcs suffice. First move the squared sides linearly towards the
equilateral triangle of the same diameter. The diameter stays constant.
Then vary only equilateral data. The count may also be read backwards. -/
noncomputable section
open Set Filter Topology
open Plummer.Continuation
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def equi (d : Triangle) : Triangle :=
  ⟨d.H,d.diam,d.diam,d.diam,d.m,d.n,d.o,d.hp,d.diam_pos,d.diam_pos,d.diam_pos,
    d.mp,d.np,d.op,by nlinarith only [sq_pos_of_pos d.diam_pos]⟩

lemma equi_equal (d : Triangle) : d.equi.equalSides := ⟨rfl,rfl⟩

lemma area_interp (d : Triangle) : d.Admissible d.equi := by
  intro t ht
  dsimp only [equi,lin]
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have hp := d.diam_pos
  have hp' := add_pos (add_pos d.ap d.bp) d.cp
  have hq := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h1) h0) hp.le) hp'.le
  have hw := mul_nonneg (sq_nonneg (1-t)) d.area.le
  rcases h0.eq_or_lt with h|h
  · rw [← h];simpa using d.area
  · linarith only [hw,hq,mul_pos (sq_pos_of_pos h) (sq_pos_of_pos hp)]

lemma lin_max {t : ℝ} (ht : t ∈ I) (a b s : ℝ) :
    max (lin a s t) (lin b s t) = lin (max a b) s t := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right]
    exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)) le_rfl
  · rw [max_eq_left h,max_eq_left]
    exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)) le_rfl

lemma diam_constant (d : Triangle) (t : I) :
    (mix d.area_interp t).diam = d.diam := by
  change max (lin d.a d.diam t) (max (lin d.b d.diam t) (lin d.c d.diam t))=d.diam
  rw [lin_max t.2,lin_max t.2];exact lin_same _ _

lemma shape_control {d : Triangle} (h : ¬d.strong) (hh : Controlled d.equi) : Controlled d := by
  apply control_across d.area_interp _ hh
  intro t
  right
  unfold strong
  rw [diam_constant]
  dsimp only [mix,equi]
  simp only [lin_same]
  exact h

lemma equi_control {d e : Triangle} (hd : d.equalSides) (he : e.equalSides)
    (hh : Controlled e) : Controlled d := by
  have ha : Admissible d e := by
    intro t ht
    rw [← hd.2,← he.2,← hd.1,← he.1]
    nlinarith only [sq_pos_of_pos (lin_pos ht d.ap e.ap)]
  apply control_across ha _ hh
  intro t
  left
  dsimp only [equalSides,mix]
  rw [hd.1,he.1,hd.2,he.2]
  exact ⟨rfl,rfl⟩

theorem from_equilateral {e : Triangle} (he : e.equalSides) (hh : Controlled e)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : Triangle} {p q r : E} (g : d.Fits p q r) :
    AtMostSeven (d.eqAt d.H p q r) := by
  by_cases hs : d.strong
  · intro f hf inj
    have h := unique g le_rfl hs (hf 0) (hf 1)
    exact (show (0:Fin 8) ≠ 1 by decide) (inj h)
  · have h := shape_control hs (equi_control d.equi_equal he hh)
    exact physical_count g (count_of_control h (Or.inr hs))

#print axioms from_equilateral
end Plummer.Triangle
end

-- SupportLimit.lean
/-! Algebra at zero parameter. A,B,C are the barycentric coordinates.
Only the first two equations lose a mass. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

def J (v w : ℂ) := 1 + 4*v^2 + 4*w^2 + 4*v*w
lemma symm (v w : ℂ) : J v w = J w v := by unfold J;ring

lemma distance_real {v w : ℂ} (hv : v.im=0) (hw : w.im=0) : J v w ≠ 0 := by
  have h : (0:ℝ) < 1+4*v.re^2+4*w.re^2+4*v.re*w.re := by
    nlinarith [sq_nonneg (v.re+w.re),sq_nonneg v.re,sq_nonneg w.re]
  intro he
  have e := congrArg Complex.re he
  simp only [J,pow_two,Complex.add_re,Complex.mul_re,Complex.mul_im,hv,hw,Complex.one_re,
    Complex.zero_re] at e
  norm_num at e
  nlinarith only [h,e]

structure Support (A B C : ℂ) : Prop where
  sum : A+B+C=1
  left : A*J B C=0
  right : B*J C A=0

namespace Support
variable {A B C : ℂ} (p : Support A B C)
include p

lemma swap : Support B A C := by
  refine ⟨by linear_combination p.sum,?_,?_⟩
  · rw [symm A C];exact p.right
  · rw [symm C B];exact p.left

lemma seven : ∃ i : Fin 7, (A,B)=Start.slots i := by
  apply Start.seven_slots
  · rw [Start.r₁,show 1-A-B=C by linear_combination -p.sum,
      show 1+B-A=2*B+C by linear_combination -p.sum]
    have e := p.left
    unfold J at e
    linear_combination e
  · rw [Start.r₂,show 1-A-B=C by linear_combination -p.sum,
      show B-A-1= -2*A-C by linear_combination p.sum]
    have e := p.right
    unfold J at e
    linear_combination e

lemma eq_or : A=0 ∨ B=0 ∨ A=B := by
  rcases mul_eq_zero.mp p.left with h|h
  · exact Or.inl h
  rcases mul_eq_zero.mp p.right with g|g
  · exact Or.inr (Or.inl g)
  right;right;unfold J at h g
  linear_combination (g-h)/4-(A-B)*p.sum

lemma im_sum : A.im+B.im+C.im=0 := by simpa using congrArg Complex.im p.sum

lemma a_real (ha : A.im=0) : A=0 := by
  by_contra ne
  have hb : B.im=0 := by
    rcases p.eq_or with h|h|h
    · exact False.elim (ne h)
    · simp [h]
    · rw [← h,ha]
  have hc : C.im=0 := by linarith only [p.im_sum,ha,hb]
  exact distance_real hb hc ((mul_eq_zero.mp p.left).resolve_left ne)

lemma c_real (hc : C.im=0) : C=1 := by
  have ha : A.im=0 := by
    rcases p.eq_or with h|h|h
    · simp [h]
    · have e : B.im=0 := by simp [h]
      linarith only [p.im_sum,hc,e]
    · have e : A.im=B.im := congrArg Complex.im h
      linarith only [p.im_sum,hc,e]
  have hb : B.im=0 := by linarith only [p.im_sum,ha,hc]
  simpa [p.a_real ha,p.swap.a_real hb] using p.sum

lemma nzC : C≠0 := by
  intro he
  have h := p.c_real (by simp [he])
  simp [he] at h

lemma inactive (h : A=0) : J B C≠0 := by
  intro he
  by_cases hb : B=0
  · have e : C=1 := by simpa [h,hb] using p.sum
    norm_num [J,hb,e] at he
  have g := (mul_eq_zero.mp p.right).resolve_left hb
  unfold J at g he
  apply hb
  linear_combination (he-g)/4-(B-A)*p.sum+h

lemma nzR : J A B≠0 := by
  intro e
  have ac : A=0 ∨ A=C := by
    rcases mul_eq_zero.mp p.left with h|h
    · exact Or.inl h
    right
    unfold J at e h
    linear_combination (e-h)/4-(A-C)*p.sum
  have bc : B=0 ∨ B=C := by
    rcases mul_eq_zero.mp p.right with h|h
    · exact Or.inl h
    right
    unfold J at e h
    linear_combination (e-h)/4-(B-C)*p.sum
  have hc : C.im=0 := by
    have aa : A.im=0 ∨ A.im=C.im := by rcases ac with h|h <;> simp [h]
    have bb : B.im=0 ∨ B.im=C.im := by rcases bc with h|h <;> simp [h]
    rcases aa with h|h <;> rcases bb with g|g <;> linarith only [h,g,p.im_sum]
  apply distance_real (v:=A) (w:=B) _ _ e
  · rcases ac with h|h <;> simp [h,hc]
  · rcases bc with h|h <;> simp [h,hc]

#print axioms seven
end Support
end Plummer.Seed
end

-- SeedFiber.lean
/-! The limiting five-variable system. The extra coordinates are the
ratios ε/s₁ and ε/s₂. They give regular charts simultaneously for all
choices of active coordinates. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation Plummer.Triangle
abbrev W := V × ℂ × ℂ
abbrev Par := ℂ × Params

def R1 (s : V) := J (s.2.1^3) (s.2.2^3)
def R2 (s : V) := J (s.2.2^3) (s.1^3)
def R3 (s : V) := J (s.1^3) (s.2.1^3)
def K (s : V) := s.2.2^2*R3 s

def lift (z : Par × W) : W :=
  let e := z.1.1
  let s := z.2.1
  let t := z.2.2.1
  let u := z.2.2.2
  let p := affine z.1.2 s
  ((Compact.U s-1-e^2*p.1,
    R1 s-t^2*(K s+p.2.1),
    R2 s-u^2*(K s+p.2.2)),
    s.1*t-e,s.2.1*u-e)

def base (w : W) : W :=
  ((Compact.U w.1-1,R1 w.1-w.2.1^2*K w.1,R2 w.1-w.2.2^2*K w.1),
    w.1.1*w.2.1,w.1.2.1*w.2.2)
lemma base_eq : (fun w => lift (0,w))=base := by
  funext w;simp [lift,base,affine_zero]

structure Fiber (w : W) : Prop where
  sum : Compact.U w.1=1
  r₁ : R1 w.1=w.2.1^2*K w.1
  r₂ : R2 w.1=w.2.2^2*K w.1
  l₁ : w.1.1*w.2.1=0
  l₂ : w.1.2.1*w.2.2=0

lemma fiber_of_zero {w : W} (he : base w=0) : Fiber w := by
  change base w=(((0:ℂ),0,0),(0:ℂ),(0:ℂ)) at he
  simp only [base,Prod.mk.injEq,sub_eq_zero] at he
  exact ⟨he.1.1,he.1.2.1,he.1.2.2,he.2.1,he.2.2⟩

lemma active {s t j k : ℂ} (h : j=t^2*k) (e : s*t=0) : s^3*j=0 := by
  rcases mul_eq_zero.mp e with ht|ht <;> simp [h,ht]

lemma Fiber.support {w : W} (h : Fiber w) :
    Support (w.1.1^3) (w.1.2.1^3) (w.1.2.2^3) :=
  ⟨h.sum,active h.r₁ h.l₁,active h.r₂ h.l₂⟩

lemma knz {s : V} (h : Support (s.1^3) (s.2.1^3) (s.2.2^3)) : K s ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (fun he => h.nzC (by simp [he]))) h.nzR

lemma root_one {x : ℂ} (hx : inSector x) (hc : x^3=1) : x=1 := by
  by_contra hn
  have hp := sector_re hx (by intro he;simp [he] at hc)
  have he : x^2+x+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hc
  have e := congrArg Complex.im he
  simp only [Complex.add_im,pow_two,Complex.mul_im,Complex.one_im,Complex.zero_im] at e
  have i : x.im=0 := (mul_eq_zero.mp
    (show (2*x.re+1)*x.im=0 by linear_combination e)).resolve_left (by positivity)
  have r := congrArg Complex.re he
  simp only [Complex.add_re,pow_two,Complex.mul_re,Complex.one_re,Complex.zero_re,i] at r
  nlinarith

lemma same_cube {x y : ℂ} (hx : inSector x) (hy : inSector y) (hc : x^3=y^3)
    (he : (x^3).im=0 → x^3=0 ∨ x^3=1) : x=y := by
  by_cases hi : (x^3).im=0
  · rcases he hi with h|h
    · exact (pow_eq_zero h).trans (pow_eq_zero (hc.symm.trans h)).symm
    · exact (root_one hx h).trans (root_one hy (hc.symm.trans h)).symm
  exact Start.unique_cube hx hy hc hi

def good (w : W) := sector w.1 ∧ inSector w.2.1 ∧ inSector w.2.2
def pair (w : W) := (w.1.1^3,w.1.2.1^3)

lemma inject {w z : W} (hw : Fiber w) (hz : Fiber z) (sw : good w) (sz : good z)
    (he : pair w=pair z) : w=z := by
  have h := hw.support
  have h₁ : w.1.1^3=z.1.1^3 := congrArg Prod.fst he
  have h₂ : w.1.2.1^3=z.1.2.1^3 := congrArg Prod.snd he
  have h₃ : w.1.2.2^3=z.1.2.2^3 := by
    linear_combination h.sum-hz.support.sum-h₁-h₂
  have sx : w.1=z.1 := Prod.ext
    (same_cube sw.1.1 sz.1.1 h₁ (fun k => Or.inl (h.a_real k))) (Prod.ext
    (same_cube sw.1.2.1 sz.1.2.1 h₂ (fun k => Or.inl (h.swap.a_real k)))
    (same_cube sw.1.2.2 sz.1.2.2 h₃ (fun k => Or.inr (h.c_real k))))
  have hk := knz (s:=w.1) h
  have l : w.2.1^2=z.2.1^2 := by
    apply mul_right_cancel₀ hk;rw [← hw.r₁,sx,hz.r₁]
  have r : w.2.2^2=z.2.2^2 := by
    apply mul_right_cancel₀ hk;rw [← hw.r₂,sx,hz.r₂]
  exact Prod.ext sx (Prod.ext (Start.unique_square sw.2.1 sz.2.1 l)
    (Start.unique_square sw.2.2 sz.2.2 r))

theorem seven_limit {L : Set W} (hs : ∀ w ∈ L, good w) : ¬Many 8 L base := by
  rintro ⟨f,inj,hf,h⟩
  have hz (i : Fin 8) := fiber_of_zero (h i)
  choose k hk using fun i => (hz i).support.seven
  have hj : Function.Injective k := by
    intro i j he
    apply inj
    apply inject (hz i) (hz j) (hs _ (hf i)) (hs _ (hf j))
    exact (hk i).trans (by rw [he];exact (hk j).symm)
  have h8 := Fintype.card_le_of_injective _ hj
  norm_num at h8

#print axioms seven_limit
end Plummer.Seed
end

-- SeedJacobian.lean
/-! Kernel calculation for the augmented system at zero parameter.
Only a nonzero cube requires the corresponding distance derivative. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation

def D (a b u v : ℂ) := 8*a*u+8*b*v+4*(u*b+a*v)
def d3 (x u : ℂ) := 3*x^2*u
def dK (s v : V) :=
  2*s.2.2*v.2.2*R3 s+s.2.2^2*D (s.1^3) (s.2.1^3) (d3 s.1 v.1) (d3 s.2.1 v.2.1)
def dR1 (s v : V) := D (s.2.1^3) (s.2.2^3) (d3 s.2.1 v.2.1) (d3 s.2.2 v.2.2)
def dR2 (s v : V) := D (s.2.2^3) (s.1^3) (d3 s.2.2 v.2.2) (d3 s.1 v.1)
def jac (w v : W) : W :=
  ((d3 w.1.1 v.1.1+d3 w.1.2.1 v.1.2.1+d3 w.1.2.2 v.1.2.2,
    dR1 w.1 v.1-(2*w.2.1*v.2.1*K w.1+w.2.1^2*dK w.1 v.1),
    dR2 w.1 v.1-(2*w.2.2*v.2.2*K w.1+w.2.2^2*dK w.1 v.1)),
    v.1.1*w.2.1+w.1.1*v.2.1,v.1.2.1*w.2.2+w.1.2.1*v.2.2)

lemma active_kernel {A B C U V' T : ℂ} (h : Support A B C)
    (hs : U+V'+T=0) (l : A=0 → U=0) (r : B=0 → V'=0)
    (f : A≠0 → D B C V' T=0) (g : B≠0 → D C A T U=0) :
    U=0 ∧ V'=0 ∧ T=0 := by
  have ht : T=0 := by
    by_cases a : A=0
    · have hu := l a
      by_cases b : B=0
      · linear_combination hs-hu-r b
      have e := g b
      unfold D at e
      rw [a,hu] at e
      apply mul_left_cancel₀ h.nzC
      linear_combination e/8
    · by_cases b : B=0
      · have e := f a
        unfold D at e
        rw [b,r b] at e
        apply mul_left_cancel₀ h.nzC
        linear_combination e/8
      have e := f a
      have j := g b
      unfold D at e j
      have d : V'=U := by
        linear_combination (e-j)/4 - (V'-U)*h.sum - (B-A)*hs
      apply mul_left_cancel₀ h.nzC
      linear_combination (e - (4*B+2*C)*hs - (4*B+2*C)*d)/6
  have hv : V'=0 := by
    by_cases a : A=0
    · linear_combination hs-(l a)-ht
    by_cases b : B=0
    · exact r b
    have e := f a
    have j := g b
    unfold D at e j
    have d : V'=U := by linear_combination (e-j)/4 - (V'-U)*h.sum - (B-A)*hs
    linear_combination (hs-ht+d)/2
  exact ⟨by linear_combination hs-ht-hv,hv,ht⟩

lemma dcube {s v : ℂ} (h : s^3=0) : d3 s v=0 := by simp [d3,pow_eq_zero h]

lemma dactive {s t a u K L : ℂ} (h : s*t=0)
    (e : a=2*t*u*K+t^2*L) (hs : s^3≠0) : a=0 := by
  have ht := (mul_eq_zero.mp h).resolve_left (fun z => hs (by simp [z]))
  simp [e,ht]

lemma pair_zero {s t v u k : ℂ} (h : s*t=0) (ht : s=0 → t≠0)
    (hk : k≠0) (d : d3 s v=0) (e : v*t+s*u=0) (f : 0=2*t*u*k) :
    v=0 ∧ u=0 := by
  by_cases hn : s=0
  · have hp := ht hn
    have en : v*t=0 := by simpa [hn] using e
    exact ⟨(mul_eq_zero.mp en).resolve_right hp, (mul_eq_zero.mp
      ((mul_eq_zero.mp f.symm).resolve_right hk)).resolve_left (mul_ne_zero (by norm_num) hp)⟩
  · have he := (mul_eq_zero.mp h).resolve_left hn
    have hu : s*u=0 := by simpa [he] using e
    exact ⟨(mul_eq_zero.mp d).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)),
      (mul_eq_zero.mp hu).resolve_left hn⟩

lemma jac_kernel {w v : W} (h : Fiber w) (he : jac w v=0) : v=0 := by
  change jac w v=(((0:ℂ),0,0),(0:ℂ),(0:ℂ)) at he
  simp only [jac,Prod.mk.injEq,sub_eq_zero] at he
  obtain ⟨⟨hs,h1,h2⟩,e1,e2⟩ := he
  have hp := h.support
  obtain ⟨a,b,c⟩ := active_kernel hp hs dcube dcube
    (dactive h.l₁ h1) (dactive h.l₂ h2)
  have hz : v.1.2.2=0 := (mul_eq_zero.mp c).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (fun z => hp.nzC (by simp [z]))))
  have k : dK w.1 v.1=0 := by simp [dK,hz,a,b,D]
  have x : dR1 w.1 v.1=0 := by simp [dR1,a,b,c,D]
  have y : dR2 w.1 v.1=0 := by simp [dR2,a,b,c,D]
  rw [k,x,mul_zero,add_zero] at h1
  rw [k,y,mul_zero,add_zero] at h2
  have t1 : w.1.1=0 → w.2.1≠0 := by
    intro e g
    have hx := h.r₁
    rw [g,zero_pow (by decide),zero_mul] at hx
    exact hp.inactive (by simp [e]) hx
  have t2 : w.1.2.1=0 → w.2.2≠0 := by
    intro e g
    have hx := h.r₂
    rw [g,zero_pow (by decide),zero_mul] at hx
    exact hp.swap.inactive (by simp [e]) ((symm _ _).trans hx)
  obtain ⟨aa,bb⟩ := pair_zero h.l₁ t1 (knz hp) a e1 h1
  obtain ⟨cc,dd⟩ := pair_zero h.l₂ t2 (knz hp) b e2 h2
  exact Prod.ext (Prod.ext aa (Prod.ext cc hz)) (Prod.ext bb dd)

#print axioms jac_kernel
end Plummer.Seed
end

-- SeedLocal.lean
/-! Directional differentiation of the augmented map. The nonsingular
five-variable limiting fiber gives a stable upper bound on every
fixed compact subset of the five closed sectors. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation

lemma lift_smooth : ContDiff ℂ 1 lift := by
  unfold lift affine act Compact.U K R1 R2 R3 J
  dsimp only
  fun_prop

lemma base_smooth : ContDiff ℂ 1 base := by
  rw [← base_eq];exact lift_smooth.comp (contDiff_const.prod contDiff_id)

lemma linear_d (x v : ℂ) : HasDerivAt (fun t : ℂ => x+t*v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℂ)).mul_const v).const_add x)

lemma dthree (x v : ℂ) : HasDerivAt (fun t : ℂ => (x+t*v)^3) (d3 x v) 0 := by
  simpa [d3] using ((linear_d x v).pow 3)

lemma dtwo (x v : ℂ) : HasDerivAt (fun t : ℂ => (x+t*v)^2) (2*x*v) 0 := by
  simpa using ((linear_d x v).pow 2)

lemma dj {a b : ℂ → ℂ} {u v : ℂ} (ha : HasDerivAt a u 0) (hb : HasDerivAt b v 0) :
    HasDerivAt (fun t => J (a t) (b t)) (D (a 0) (b 0) u v) 0 := by
  unfold J D
  convert (((hasDerivAt_const (0:ℂ) (1:ℂ)).add ((ha.pow 2).const_mul 4)).add
    ((hb.pow 2).const_mul 4)).add ((ha.const_mul 4).mul hb) using 1
  norm_num
  ring

lemma deriv_base (w v : W) :
    HasDerivAt (fun t : ℂ => base (w+t • v)) (jac w v) 0 := by
  have h1 := dthree w.1.1 v.1.1
  have h2 := dthree w.1.2.1 v.1.2.1
  have h3 := dthree w.1.2.2 v.1.2.2
  have h4 := linear_d w.2.1 v.2.1
  have h5 := linear_d w.2.2 v.2.2
  have hz := ((h1.add h2).add h3).sub_const 1
  have hk := (dtwo w.1.2.2 v.1.2.2).mul (dj h1 h2)
  have ha := (dj h2 h3).sub ((dtwo w.2.1 v.2.1).mul hk)
  have hb := (dj h3 h1).sub ((dtwo w.2.2 v.2.2).mul hk)
  have hc := (linear_d w.1.1 v.1.1).mul h4
  have hd := (linear_d w.1.2.1 v.1.2.1).mul h5
  simpa only [base,jac,Compact.U,K,dK,R1,R2,R3,dR1,dR2,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_mul,add_zero] using
    ((hz.prod (ha.prod hb)).prod (hc.prod hd))

theorem base_simple {w : W} (h : base w=0) : Simple base w := by
  intro v hv
  have he : HasDerivAt (fun t : ℂ => w+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add w)
  have hd : HasFDerivAt base (fderiv ℂ base w) (w+(0:ℂ) • v) := by
    rw [zero_smul,add_zero]
    exact (base_smooth.differentiable le_rfl w).hasFDerivAt
  have hx := (deriv_base w v).unique (hd.comp_hasDerivAt 0 he)
  exact jac_kernel (fiber_of_zero h) (hx.trans hv)

theorem no_eight_near {L : Set W} (hc : IsCompact L) (hs : ∀ w ∈ L, good w) :
    ∀ᶠ p in 𝓝 (0:Par), ¬ Many 8 L (fun w => lift (p,w)) := by
  apply closed_count (p:=(0:Par)) lift_smooth hc
  · intro w _ he
    change (fun w => lift (0,w)) w=0 at he
    rw [base_eq] at he ⊢
    exact base_simple he
  · rw [base_eq]; exact seven_limit hs

#print axioms base_simple
#print axioms no_eight_near
end Plummer.Seed
end

-- SeedPerturb.lean
/-! An affine perturbation of the original equations is multiplied by
ε². For fixed ε > 0 this still ranges over a neighborhood of zero.
Uniformly controlling the two quotients keeps the lifted zeros compact. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

open Plummer.Continuation Plummer.Triangle

def original (e : ℂ) := system 1 4 4 4 (e^2) (e^2) 1
def residual (p : Par) := shifted (original p.1) (p.1^2 • p.2)
def den₁ (p : Params) (z : V) := K z + (affine p z).2.1
def den₂ (p : Params) (z : V) := K z + (affine p z).2.2

lemma affine_scale (a : ℂ) (p : Params) (x : V) : affine (a • p) x = a • affine p x := by
  simp only [affine,act,Prod.smul_fst,Prod.smul_snd]
  module
lemma quad4 (x y : ℂ) : quad 1 4 4 4 x y=J x y := by unfold quad J;ring

lemma records {p : Par} {z : V} (h : residual p z=0) :
    Compact.U z-1-p.1^2*(affine p.2 z).1=0 ∧
    z.1^2*R1 z=p.1^2*den₁ p.2 z ∧ z.2.1^2*R2 z=p.1^2*den₂ p.2 z := by
  rw [residual,shifted,affine_scale,original,sub_eq_zero] at h
  simp only [system,quad4,one_mul,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h
  dsimp only [den₁,den₂,K,Compact.U,R1,R2,R3]
  exact ⟨sub_eq_zero.mpr h.1,by linear_combination h.2.1,by linear_combination h.2.2⟩

lemma residual_cont : Continuous (fun z : Par × V => residual z.1 z.2) := by
  unfold residual shifted original system quad affine act
  dsimp only
  fun_prop
lemma den₁_cont : Continuous (fun z : Par × V => den₁ z.1.2 z.2) := by
  unfold den₁ K R3 J affine act;fun_prop
lemma den₂_cont : Continuous (fun z : Par × V => den₂ z.1.2 z.2) := by
  unfold den₂ K R3 J affine act;fun_prop

lemma knz_at {z : V} (h : residual 0 z=0) : K z ≠ 0 := by
  have he := records h
  simp [affine_zero,sub_eq_zero] at he
  apply knz (s:=z)
  refine ⟨he.1,?_,?_⟩
  · change z.1^3*R1 z=0
    rcases he.2.1 with e|e <;> simp [e]
  · change z.2.1^3*R2 z=0
    rcases he.2.2 with e|e <;> simp [e]

def ratio (p : Par) (z : V) :=
  ‖R1 z‖ / ‖den₁ p.2 z‖ + ‖R2 z‖ / ‖den₂ p.2 z‖

lemma den_zero {z : V} (h : residual 0 z=0) : den₁ 0 z ≠ 0 ∧ den₂ 0 z ≠ 0 := by
  simpa [den₁,den₂,affine_zero] using knz_at h

lemma ratio_cont' (z : Par × V) (h1 : den₁ z.1.2 z.2 ≠ 0) (h2 : den₂ z.1.2 z.2 ≠ 0) :
    ContinuousAt (fun v : Par × V => ratio v.1 v.2) z := by
  have a : Continuous (fun v : Par × V => ‖R1 v.2‖) := by unfold R1 J;fun_prop
  have b : Continuous (fun v : Par × V => ‖R2 v.2‖) := by unfold R2 J;fun_prop
  have d1 := den₁_cont.norm.continuousAt (x:=z)
  have d2 := den₂_cont.norm.continuousAt (x:=z)
  have u := (a.continuousAt (x:=z)).div d1 (norm_ne_zero_iff.mpr h1)
  have v := (b.continuousAt (x:=z)).div d2 (norm_ne_zero_iff.mpr h2)
  exact u.add v

lemma ratio_cont {z : V} (h : residual 0 z=0) :
    ContinuousAt (fun v : Par × V => ratio v.1 v.2) (0,z) :=
  ratio_cont' (0,z) (den_zero h).1 (den_zero h).2

theorem ratios_bounded (B : ℝ) : ∃ L : ℝ, 0 < L ∧
    ∀ᶠ p in 𝓝 (0:Par), ∀ z ∈ cap B, residual p z=0 →
      den₁ p.2 z ≠ 0 ∧ den₂ p.2 z ≠ 0 ∧ ratio p z < L := by
  let Z := cap B ∩ {z | residual 0 z=0}
  have h0 : Continuous (fun z : V => ((0:Par),z)) := by fun_prop
  have h1 := residual_cont.comp h0
  simp only [Function.comp_def] at h1
  have hc : IsCompact Z := (cap_compact B).inter_right (isClosed_eq h1 continuous_const)
  have hg : ContinuousOn (fun z => ratio 0 z) Z := by
    intro z hz
    have h := (ratio_cont hz.2).comp (x:=z) (h0.continuousAt (x:=z))
    simp only [Function.comp_def] at h
    exact h.continuousWithinAt
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f:=fun z => ratio 0 z) hg
  let L := |M|+1
  refine ⟨L,by dsimp only [L];positivity,?_⟩
  apply (cap_compact B).eventually_forall_of_forall_eventually
  intro z hz
  by_cases he : residual 0 z=0
  · obtain ⟨h1,h2⟩ := den_zero he
    have hl : ratio 0 z < L := by
      have hv := hM z ⟨hz,he⟩
      rw [Real.norm_eq_abs] at hv
      dsimp only [L]
      linarith only [hv,le_abs_self (ratio 0 z),le_abs_self M]
    filter_upwards [den₁_cont.continuousAt.eventually_ne (x:=((0:Par),z)) h1,
      den₂_cont.continuousAt.eventually_ne (x:=((0:Par),z)) h2,
      (ratio_cont he).eventually (gt_mem_nhds hl)] with v h₁ h₂ h₃
    exact fun _ => ⟨h₁,h₂,h₃⟩
  · filter_upwards [residual_cont.continuousAt.eventually_ne (x:=((0:Par),z)) he] with v hv
    exact fun h => False.elim (hv h)

#print axioms ratios_bounded
end Plummer.Seed
end

-- SeedLift.lean
/-! Uniform count at small positive ε on a prescribed compact cap. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation Plummer.Triangle Real

def piece (L : ℝ) := {y : ℂ | ‖y‖ ≤ √L ∧ inSector y}
def box (B L : ℝ) := cap B ×ˢ (piece L ×ˢ piece L)

lemma piece_compact (L : ℝ) : IsCompact (piece L) := by
  have hc : IsClosed {z : ℂ | inSector z} := Compact.sector_closed continuous_id
  have h : piece L=Metric.closedBall (0:ℂ) (√L) ∩ {z | inSector z} := by
    ext z;simp [piece,Metric.mem_closedBall]
  rw [h];exact (isCompact_closedBall _ _).inter_right hc

lemma box_compact (B L : ℝ) : IsCompact (box B L) :=
  (cap_compact B).prod ((piece_compact L).prod (piece_compact L))

lemma in_piece {e L : ℝ} {s r k : ℂ} (hp : 0 < e) (hs : inSector s)
    (hk : k≠0) (he : s^2*r=(e:ℂ)^2*k) (hb : ‖r‖/‖k‖<L) :
    ((e:ℂ)/s) ∈ piece L ∧ s*((e:ℂ)/s)=e ∧ r=((e:ℂ)/s)^2*k := by
  have hn : s ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide),zero_mul] at he
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')) hk he.symm
  have hq : r=((e:ℂ)/s)^2*k := by
    rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 hn),mul_comm]
    exact he
  refine ⟨⟨?_,?_⟩,mul_div_cancel₀ _ hn,hq⟩
  · rw [hq,norm_mul,norm_pow,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hk)] at hb
    exact Real.le_sqrt_of_sq_le hb.le
  · rw [inSector,div_eq_mul_inv (e:ℂ) s,Complex.arg_real_mul _ hp,← abs_le,Complex.abs_arg_inv]
    exact abs_le.mpr hs

theorem small_count (B : ℝ) :
    ∀ᶠ p in 𝓝 (0:Par), ∀ e : ℝ, p.1=(e:ℂ) → 0 < e → ¬Many 8 (cap B) (residual p) := by
  obtain ⟨L,_,hL⟩ := ratios_bounded B
  have hs : ∀ w ∈ box B L, good w :=
    fun _ hw => ⟨hw.1.2,hw.2.1.2,hw.2.2.2⟩
  filter_upwards [hL,no_eight_near (box_compact B L) hs] with p hp hn
  rintro e he hep ⟨f,inj,hf,hz⟩
  let w (i : Fin 8) : W := (f i,p.1/(f i).1,p.1/(f i).2.1)
  have each (i : Fin 8) : w i ∈ box B L ∧ lift (p,w i)=0 := by
    obtain ⟨hl,hr,hb⟩ := hp _ (hf i) (hz i)
    obtain ⟨h0,h1,h2⟩ := records (hz i)
    have b1 : ‖R1 (f i)‖/‖den₁ p.2 (f i)‖ < L :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hb
    have b2 : ‖R2 (f i)‖/‖den₂ p.2 (f i)‖ < L :=
      lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hb
    rw [he] at h1 h2
    obtain ⟨a,b,c⟩ := in_piece hep (hf i).2.1 hl h1 b1
    obtain ⟨d,g,j⟩ := in_piece hep (hf i).2.2.1 hr h2 b2
    refine ⟨⟨hf i,by dsimp only [w];rw [he];exact ⟨a,d⟩⟩,?_⟩
    change lift (p,w i)=(((0:ℂ),0,0),(0:ℂ),(0:ℂ))
    dsimp only [lift,w]
    rw [h0,he]
    exact Prod.ext (Prod.ext rfl (Prod.ext (sub_eq_zero.mpr c) (sub_eq_zero.mpr j)))
      (Prod.ext (sub_eq_zero.mpr b) (sub_eq_zero.mpr g))
  exact hn ⟨w,fun _ _ h => inj (congrArg Prod.fst h),fun i => (each i).1,fun i => (each i).2⟩

#print axioms small_count
end Plummer.Seed
end

-- SeedEntry.lean
/-! Select a positive starting parameter. Every sufficiently small
affine perturbation has fewer than eight zeros in any fixed cap. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation Plummer.Triangle Metric

def data : Data I where
  H _ := 1
  a _ := 4
  b _ := 4
  c _ := 4
  m t := (t:ℝ)^2
  n t := (t:ℝ)^2
  o _ := 1
  ch := continuous_const
  ca := continuous_const
  cb := continuous_const
  cc := continuous_const
  cm := by fun_prop
  cn := by fun_prop
  co := continuous_const
  bp _ := by norm_num
  mp _ := sq_nonneg _
  np _ := sq_nonneg _
  op _ := by norm_num
  area _ := by norm_num

def triangle (e : ℝ) (h : 0 < e) : Triangle :=
  ⟨1,4,4,4,e^2,e^2,1,by norm_num,by norm_num,by norm_num,by norm_num,
   sq_pos_of_pos h,sq_pos_of_pos h,by norm_num,by norm_num⟩

lemma sys_eq (e : ℝ) (h : 0 < e) : (triangle e h).sys = original e := by
  simp only [sys,triangle,original,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow]
lemma data_eq (e : I) : data.poly e=original (e:ℝ) := by
  simp only [Data.poly,data,original,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow]

lemma epsilon (B : ℝ) : ∃ e : ℝ, e ∈ I ∧ 0 < e ∧
    ∀ᶠ q in 𝓝 (0:Params), ¬Many 8 (cap B) (shifted (original e) q) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (small_count B)
  let e := min (δ/2) 1
  have ep : 0 < e := lt_min (by positivity) (by norm_num)
  have ee : e ∈ I := ⟨ep.le,min_le_right _ _⟩
  have el : e<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨e,ee,ep,?_⟩
  let embed := fun q : Params => ((e:ℂ),((e:ℂ)^2)⁻¹ • q)
  have hc : Continuous embed := by dsimp only [embed];fun_prop
  have he : embed 0 ∈ ball (0:Par) δ := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    simp only [embed,smul_zero,norm_zero,Complex.norm_eq_abs,Complex.abs_of_nonneg ep.le]
    exact max_lt el hd
  have hn : (e:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ep.ne')
  filter_upwards [hc.continuousAt.preimage_mem_nhds (x:=0) (isOpen_ball.mem_nhds he)] with q hq
  have hh := hδ (y:=embed q) hq e rfl ep
  simpa only [embed,residual,smul_inv_smul₀ hn] using hh

lemma no_far {d : Triangle} {C : ℝ} (h : BoundedAt C d) (B : ℝ) :
    ∀ᶠ q in 𝓝 (0:Params), ∀ z ∈ cap B, shifted d.sys q z=0 → ‖z‖ < C := by
  apply (cap_compact B).eventually_forall_of_forall_eventually
  intro z hz
  by_cases he : d.sys z=0
  · have hg : ∀ᶠ a : Params × V in 𝓝 (0,z), ‖a.2‖ < C :=
      (continuous_snd.norm.continuousAt).eventually (gt_mem_nhds (h z hz.2 he))
    exact hg.mono fun _ ha _ => ha
  · have hn : shifted d.sys 0 z≠0 := by rw [at_zero];exact he
    have hc := (smooth_shifted (d.sys_smooth)).continuous
    filter_upwards [hc.continuousAt.eventually_ne (x:=((0:Params),z)) hn] with v hv
    exact fun g => False.elim (hv g)

theorem initial : ∃ d : Triangle, d.equalSides ∧ Controlled d := by
  obtain ⟨C,hC⟩ := data.bounded
  obtain ⟨e,he,hp,hq⟩ := epsilon C
  let d := triangle e hp
  have heq : d.sys = original e := sys_eq e hp
  have hb : BoundedAt C d := by
    intro z hs hz
    apply hC ⟨e,he⟩ z hs
    rw [data_eq];rwa [heq] at hz
  refine ⟨d,⟨rfl,rfl⟩,?_⟩
  filter_upwards [eventually_ge_atTop C] with B hB
  refine ⟨fun z hs hz => (hb z hs hz).trans_le hB,?_⟩
  rw [← heq] at hq
  filter_upwards [hq,no_far hb B] with p hc ht
  rintro _ ⟨w,inj,hw,hz⟩
  exact hc ⟨w,inj,fun i => ⟨(ht _ (hw i) (hz i)).le,(hw i).2⟩,hz⟩

#print axioms initial
end Plummer.Seed
end

-- Theorem.lean
/-! The physical upper bound. All masses and the common positive
radius are explicit arguments. Noncollinearity is mathlib's affine
notion in the ambient real inner product space. -/
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q r : E} {h M N O : ℝ}

lemma gram_pos (g : ¬Collinear ℝ ({p,q,r} : Set E)) :
    0 < 4*‖q-r‖^2*‖r-p‖^2-(‖q-r‖^2+‖r-p‖^2-‖p-q‖^2)^2 := by
  have bp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne₁₃_of_not_collinear g)))
  let v := p-r
  let u := q-r
  let t := ⟪u,v⟫
  have vn : 0 < ‖v‖^2 := bp
  have nz : ‖v‖^2 • u - t • v ≠ 0 := by
    intro he
    have eu : u=(t/‖v‖^2) • v := by
      apply smul_right_injective E vn.ne'
      dsimp only
      rw [smul_smul,mul_div_cancel₀ _ vn.ne']
      exact sub_eq_zero.mp he
    apply g
    rw [collinear_iff_of_mem (show r ∈ ({p,q,r}:Set E) by simp)]
    refine ⟨v,?_⟩
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with h|h|h
    · exact ⟨1,by rw [vadd_eq_add,one_smul];simpa [v] using h⟩
    · refine ⟨t/‖v‖^2,?_⟩
      rw [vadd_eq_add,← eu];simpa [u] using h
    · exact ⟨0,by simpa [vadd_eq_add] using h⟩
  have hp := sq_pos_of_pos (norm_pos_iff.mpr nz)
  rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right] at hp
  have hq : ‖p-q‖^2=‖u‖^2-2*⟪u,v⟫+‖v‖^2 := by
    rw [← norm_sub_sq_real]
    dsimp only [u,v];rw [sub_sub_sub_cancel_right,norm_sub_rev]
  rw [hq,norm_sub_rev r p]
  change 0 < 4*‖u‖^2*‖v‖^2-(‖u‖^2+‖v‖^2-(‖u‖^2-2*⟪u,v⟫+‖v‖^2))^2
  dsimp only [t] at hp
  apply pos_of_mul_pos_right _ vn.le
  linarith only [hp]

lemma upper_balanced (g : ¬Collinear ℝ ({p,q,r} : Set E))
    (hp : 0 < h) (mp : 0 < M) (np : 0 < N) (op : 0 < O) :
    Triangle.AtMostSeven (balanced (h^2) M N O p q r) := by
  obtain ⟨m,hm,em⟩ := mass_onto mp
  obtain ⟨n,hn,en⟩ := mass_onto np
  obtain ⟨o,ho,eo⟩ := mass_onto op
  let d : Triangle := ⟨h^2,‖q-r‖^2,‖r-p‖^2,‖p-q‖^2,m,n,o,
    sq_pos_of_pos hp,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne₂₃_of_not_collinear g))),
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne₁₃_of_not_collinear g).symm)),
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne₁₂_of_not_collinear g))),
    hm,hn,ho,gram_pos g⟩
  obtain ⟨e,he,hc⟩ := Seed.initial
  rw [← em,← en,← eo]
  exact Triangle.from_equilateral he hc (show d.Fits p q r from ⟨rfl,rfl,rfl⟩)

def netForce (h M N O : ℝ) (p q r x : E) : E :=
  (M / (‖p-x‖^2+h^2)^(3/2:ℝ)) • (p-x) +
  (N / (‖q-x‖^2+h^2)^(3/2:ℝ)) • (q-x) +
  (O / (‖r-x‖^2+h^2)^(3/2:ℝ)) • (r-x)

def equilibria (h M N O : ℝ) (p q r : E) : Set E :=
  {x | netForce h M N O p q r x = 0}

lemma term_eq (hp : 0 < h) (M : ℝ) (p x : E) :
    (M / (‖p-x‖^2+h^2)^(3/2:ℝ)) • (p-x) = -(factor (h^2) M (x-p) • (x-p)) := by
  have hl : 0 < h^2+‖x-p‖^2 := by positivity
  rw [norm_sub_rev p x,add_comm _ (h^2),show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add hl,Real.rpow_one,← Real.sqrt_eq_rpow,factor,power32,← smul_neg,neg_sub]

lemma mem_equilibria (hp : 0 < h) (x : E) :
    x ∈ equilibria h M N O p q r ↔ balanced (h^2) M N O p q r x := by
  change netForce _ _ _ _ _ _ _ _ = 0 ↔ _
  rw [netForce,term_eq hp,term_eq hp,term_eq hp,← neg_add,← neg_add,neg_eq_zero]
  rfl

lemma finite_seven {X : Type*} [Nonempty X] {S : Set X}
    (h : Triangle.AtMostSeven (fun x => x ∈ S)) : S.encard ≤ 7 := by
  by_contra! hn
  have he : (univ : Set (Fin 8)).encard ≤ S.encard := by
    rw [← Finset.coe_univ,encard_coe_eq_coe_finsetCard,Finset.card_univ,Fintype.card_fin]
    have ht := (ENat.add_one_le_iff (m:=7) (by simp)).mpr hn
    norm_num at ht ⊢
    exact ht
  obtain ⟨f,hf,hj⟩ := finite_univ.exists_injOn_of_encard_le he
  exact h f (fun i => hf (mem_univ i)) (fun i j hij => hj (mem_univ i) (mem_univ j) hij)

/-- PC-91484. The extended cardinal counts distinct points and assigns
infinity to any infinite set. There is no nondegeneracy hypothesis. -/
theorem at_most_seven (g : ¬Collinear ℝ ({p,q,r} : Set E))
    (hp : 0 < h) (mp : 0 < M) (np : 0 < N) (op : 0 < O) :
    (equilibria h M N O p q r).encard ≤ 7 := by
  apply finite_seven
  intro f hf
  exact upper_balanced g hp mp np op f (fun i => (mem_equilibria hp _).mp (hf i))

#print axioms at_most_seven
end Plummer
end

-- PC91484.lean
/-! The original three-dimensional statement and equality case.
The radius and all three masses equal one in the example. -/
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

abbrev R3 := EuclideanSpace ℝ (Fin 3)
def P : R3 := ![2,0,0]
def Q : R3 := ![-1,√3,0]
def R₀ : R3 := ![-1,-√3,0]

lemma norm3 (x : R3) (h : x 0^2+x 1^2+x 2^2=4) : ‖x‖=2 := by
  have e : ‖x‖^2=4 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
    simpa only [Real.norm_eq_abs,sq_abs] using h
  nlinarith [norm_nonneg x]

theorem example_noncollinear : ¬Collinear ℝ ({P,Q,R₀} : Set R3) := by
  intro h
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (show P ∈ ({P,Q,R₀}:Set R3) by simp)).mp h
  obtain ⟨a,ha⟩ := hv Q (by simp)
  obtain ⟨b,hb⟩ := hv R₀ (by simp)
  have h1 : (-1:ℝ)=a*v 0+2 := congrArg (fun x : R3 => x 0) ha
  have h2 : (-1:ℝ)=b*v 0+2 := congrArg (fun x : R3 => x 0) hb
  have hn : v 0≠0 := by intro he;rw [he] at h1;linarith
  have eq : a=b := mul_right_cancel₀ hn (by linarith)
  rw [eq,← hb] at ha
  have hh : √(3:ℝ)= -√3 := congrArg (fun x : R3 => x 1) ha
  linarith [sqrt3pos]

lemma unit_term (v : R3) : factor 1 1 v • v=pull v := by
  have h : 0 ≤ 1+‖v‖^2 := by positivity
  rw [factor,pull,weight,core,power32,pow_succ (√(1+‖v‖^2)) 2,sq_sqrt h]

theorem example_exact : (equilibria 1 1 1 1 P Q R₀).encard=7 := by
  apply le_antisymm (at_most_seven example_noncollinear one_pos one_pos one_pos one_pos)
  have hp : ‖P‖=2 := norm3 P (by norm_num [P])
  have hq : ‖Q‖=2 := norm3 Q (by norm_num [Q,sqrt3sq])
  have hr : ‖R₀‖=2 := norm3 R₀ (by norm_num [R₀,neg_sq,sqrt3sq])
  have he : P+Q+R₀=0 := by
    ext i;fin_cases i <;> norm_num [P,Q,R₀]
  obtain ⟨S,hS,hx⟩ := Sharp.seven_for_triangle P Q R₀ hp hq hr he
  have hsub : (↑S:Set R3) ⊆ equilibria 1 1 1 1 P Q R₀ := by
    intro x h
    rw [mem_equilibria (by norm_num : (0:ℝ)<1),one_pow,balanced,unit_term,unit_term,unit_term]
    exact hx x h
  have hl := encard_mono hsub
  rw [encard_coe_eq_coe_finsetCard,hS] at hl
  exact_mod_cast hl

theorem PC91484 :
    (∀ (p q r : EuclideanSpace ℝ (Fin 3)) (h M N O : ℝ),
      ¬Collinear ℝ ({p,q,r} : Set (EuclideanSpace ℝ (Fin 3))) →
      0 < h → 0 < M → 0 < N → 0 < O →
      (equilibria h M N O p q r).encard ≤ 7) ∧
    (¬Collinear ℝ ({P,Q,R₀} : Set R3) ∧ (equilibria 1 1 1 1 P Q R₀).encard=7) :=
  ⟨fun _ _ _ _ _ _ _ g hp mp np op => at_most_seven g hp mp np op,
    example_noncollinear,example_exact⟩

#print axioms example_exact
#print axioms PC91484
end Plummer
end

-- Statement.lean
/-! The final statement, with the force written out in full. The two sets
use ordinary Euclidean norms. Set.encard counts an infinite set as ⊤. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private lemma physical_set (p q r : EuclideanSpace ℝ (Fin 3)) (h m n o : ℝ) :
    {x : EuclideanSpace ℝ (Fin 3) |
      (m / (‖x-p‖^2 + h^2)^(3/2:ℝ)) • (p-x) +
      (n / (‖x-q‖^2 + h^2)^(3/2:ℝ)) • (q-x) +
      (o / (‖x-r‖^2 + h^2)^(3/2:ℝ)) • (r-x) = 0} =
    Plummer.equilibria h m n o p q r := by
  ext x
  simp only [Set.mem_setOf_eq,Plummer.equilibria,Plummer.netForce]
  rw [norm_sub_rev x p,norm_sub_rev x q,norm_sub_rev x r]

/-- The sharp upper bound for three noncollinear fixed Plummer sources.
The first part counts each real equilibrium once. The second gives a
configuration realizing seven for unit masses and unit core radius. -/
theorem three_plummer_spheres :
    (∀ (p q r : EuclideanSpace ℝ (Fin 3)) (h m n o : ℝ),
      ¬ Collinear ℝ ({p,q,r} : Set (EuclideanSpace ℝ (Fin 3))) →
      0 < h → 0 < m → 0 < n → 0 < o →
      {x : EuclideanSpace ℝ (Fin 3) |
        (m / (‖x-p‖^2 + h^2)^(3/2:ℝ)) • (p-x) +
        (n / (‖x-q‖^2 + h^2)^(3/2:ℝ)) • (q-x) +
        (o / (‖x-r‖^2 + h^2)^(3/2:ℝ)) • (r-x) = 0}.encard ≤ 7) ∧
    (∃ p q r : EuclideanSpace ℝ (Fin 3),
      ¬ Collinear ℝ ({p,q,r} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      {x : EuclideanSpace ℝ (Fin 3) |
        (1 / (‖x-p‖^2 + 1)^(3/2:ℝ)) • (p-x) +
        (1 / (‖x-q‖^2 + 1)^(3/2:ℝ)) • (q-x) +
        (1 / (‖x-r‖^2 + 1)^(3/2:ℝ)) • (r-x) = 0}.encard = 7) := by
  constructor
  · intro p q r h m n o g hp mp np op
    rw [physical_set]
    exact Plummer.at_most_seven g hp mp np op
  · refine ⟨Plummer.P,Plummer.Q,Plummer.R₀,Plummer.example_noncollinear,?_⟩
    have he := physical_set Plummer.P Plummer.Q Plummer.R₀ 1 1 1 1
    rw [one_pow] at he
    rw [he]
    exact Plummer.example_exact

#print axioms three_plummer_spheres
end
