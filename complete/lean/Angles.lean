import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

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
