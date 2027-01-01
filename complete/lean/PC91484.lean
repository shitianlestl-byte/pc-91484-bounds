import Theorem
import Seven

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
