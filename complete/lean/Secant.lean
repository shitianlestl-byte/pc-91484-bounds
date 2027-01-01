import Mass
import Mathlib.Analysis.InnerProductSpace.PiL2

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
