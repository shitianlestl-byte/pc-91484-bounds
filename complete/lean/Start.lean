import Escape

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
