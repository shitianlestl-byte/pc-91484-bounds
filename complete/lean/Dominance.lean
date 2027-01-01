import Secant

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
