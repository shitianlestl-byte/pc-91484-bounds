import Dominance
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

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
