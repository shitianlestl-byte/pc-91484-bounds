import GlobalBoundary
import Mathlib.Tactic.Module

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
