import Sharp
import Mathlib.Analysis.Complex.Basic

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
