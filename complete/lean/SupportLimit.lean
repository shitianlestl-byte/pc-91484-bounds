import Start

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
