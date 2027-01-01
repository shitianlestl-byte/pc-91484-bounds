import Mass
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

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
