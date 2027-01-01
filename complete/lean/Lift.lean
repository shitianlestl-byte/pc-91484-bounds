import Phase

/-! Derivation of the angle frame from normalized boundary equations.
The squared distances are represented by their conjugates.
The unknowns b₁,b₂,b₃ are proportional to the two-thirds powers of the masses.
-/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 800000

def zeta (q t : ℝ) : ℂ := ⟨q^2+t, 2*q⟩

/-- The coordinates have been translated, rotated and scaled to P=(i,0).
The imaginary parts of the two nonreal barycentric coordinates are ±1/(e+x).
The two real equations are the remaining barycentric identities (4). -/
structure Lift where
  r : ℝ
  d : ℝ
  e : ℝ
  x : ℝ
  t : ℝ
  T : ℝ
  s₁ : ℂ
  s₂ : ℂ
  s₃ : ℂ
  K : ℂ
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ
  hr : 0 < r
  sep : 0 < e + x
  gap : t < T
  one : s₁^3 = -(r : ℂ)
  bound : s₁.arg = π/3
  sec₂ : inSector s₂
  sec₃ : inSector s₃
  im₂ : (s₂^3).im = 1/(e+x)
  im₃ : (s₃^3).im = -(1/(e+x))
  re₂ : (s₂^3).re = (r*d + (1+r)*x)/(e+x)
  re₃ : (s₃^3).re = ((1+r)*e-r*d)/(e+x)
  nz : K ≠ 0
  m₁ : 0 < b₁
  m₂ : 0 < b₂
  m₃ : 0 < b₃
  eq₁ : s₁^2 * conj (zeta d T) = (b₁ : ℂ)*K
  eq₂ : s₂^2 * conj (zeta e t) = (b₂ : ℂ)*K
  eq₃ : s₃^2 * conj (zeta (-x) t) = (b₃ : ℂ)*K

namespace Lift
variable (p : Lift)
def a := (p.s₂^3).arg
def b := -(p.s₃^3).arg
lemma nz₁ : p.s₁ ≠ 0 ∧ zeta p.d p.T ≠ 0 := aux_neq p.m₁ p.nz p.eq₁
lemma nz₂ : p.s₂ ≠ 0 ∧ zeta p.e p.t ≠ 0 := aux_neq p.m₂ p.nz p.eq₂
lemma nz₃ : p.s₃ ≠ 0 ∧ zeta (-p.x) p.t ≠ 0 := aux_neq p.m₃ p.nz p.eq₃
lemma ipos : 0 < (p.s₂^3).im := by rw [p.im₂]; exact one_div_pos.mpr p.sep
lemma ineg : (p.s₃^3).im < 0 := by rw [p.im₃]; exact neg_neg_of_pos (one_div_pos.mpr p.sep)
lemma apos : 0 < p.a := by
  unfold a
  rcases (Complex.arg_nonneg_iff.mpr p.ipos.le).eq_or_lt with he|he
  · have h := (Complex.arg_eq_zero_iff.mp he.symm).2
    linarith [p.ipos]
  · exact he
lemma api : p.a < π := Complex.arg_lt_pi_iff.mpr (Or.inr p.ipos.ne')
lemma bpos : 0 < p.b := neg_pos.mpr (Complex.arg_neg_iff.mpr p.ineg)
lemma bpi : p.b < π := by unfold b; linarith [Complex.neg_pi_lt_arg (p.s₃^3)]
lemma ang₂ : p.a = 3*p.s₂.arg := cube_arg p.nz₂.1 p.sec₂ p.ipos.ne'
lemma ang₃ : p.b = -(3*p.s₃.arg) := by
  unfold b; rw [cube_arg p.nz₃.1 p.sec₃ p.ineg.ne]
lemma A : ct p.a = p.r*p.d + (1+p.r)*p.x := by
  unfold a
  rw [cot_arg (pow_ne_zero 3 p.nz₂.1),p.im₂,p.re₂]
  rw [div_div_div_cancel_right₀ p.sep.ne']; ring
lemma B : ct p.b = (1+p.r)*p.e-p.r*p.d := by
  have h : ∀ x, ct (-x) = -ct x := by intro x; rw [ct,ct,cos_neg,sin_neg,div_neg_eq_neg_div]
  unfold b
  rw [h,cot_arg (pow_ne_zero 3 p.nz₃.1),p.im₃,p.re₃,div_neg_eq_neg_div,neg_neg,
    div_div_div_cancel_right₀ p.sep.ne']; ring
lemma hab : p.a+p.b < π := by
  have eq : ct (π-p.b) = - ct p.b := by rw [ct,ct,cos_pi_sub,sin_pi_sub,neg_div]
  have h : ct p.a > ct (π-p.b) := by
    rw [p.A,eq,p.B]
    nlinarith only [p.sep,mul_pos p.hr p.sep]
  linarith [angle_order p.api (show 0 < π-p.b by linarith [p.bpi]) h]

def frame : Frame where
  r := p.r
  d := p.d
  e := p.e
  x := p.x
  t := p.t
  T := p.T
  a := p.a
  b := p.b
  u := (zeta p.e p.t).arg
  v := -(zeta (-p.x) p.t).arg
  w := (zeta p.d p.T).arg
  n₁ := Complex.abs (zeta p.d p.T)
  n₂ := Complex.abs (zeta p.e p.t)
  n₃ := Complex.abs (zeta (-p.x) p.t)
  hr := p.hr
  sep := p.sep
  gap := p.gap
  ha := p.apos
  hb := p.bpos
  hab := p.hab
  hA := p.A
  hB := p.B
  ray₁ := zray p.d p.T _ p.nz₁.2 rfl
  ray₂ := zray p.e p.t _ p.nz₂.2 rfl
  ray₃ := by simpa using (zray (-p.x) p.t _ p.nz₃.2 rfl).reflect
  huv := by
    have hh := phase_diff p.nz₂.1 p.nz₃.1 p.nz₂.2 p.nz₃.2 p.m₂ p.m₃ p.eq₂ p.eq₃
    have hi := Complex.arg_mem_Ioc (zeta p.e p.t)
    have hj := Complex.arg_mem_Ioc (zeta (-p.x) p.t)
    apply angleWrap (by linarith [hi.1, hj.2]) (by linarith [hi.2,hj.1])
      (by linarith [p.apos,p.bpos]) (by linarith [p.hab,pi_pos])
    rw [← sub_eq_add_neg,show 2*(p.a+p.b)/3=2*(p.s₂.arg-p.s₃.arg) by
      rw [p.ang₂,p.ang₃]; ring]
    exact hh
  hwu := by
    have hh := phase_diff p.nz₁.1 p.nz₂.1 p.nz₁.2 p.nz₂.2 p.m₁ p.m₂ p.eq₁ p.eq₂
    have hi := Complex.arg_mem_Ioc (zeta p.d p.T)
    have hj := Complex.arg_mem_Ioc (zeta p.e p.t)
    apply angleWrap (by linarith [hi.1,hj.2]) (by linarith [hi.2,hj.1])
      (by linarith [p.api]) (by linarith [p.apos,pi_pos])
    rw [show 2*(π-p.a)/3=2*(p.s₁.arg-p.s₂.arg) by rw [p.ang₂,p.bound]; ring]
    exact hh

end Lift
end Plummer
