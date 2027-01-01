import Horizon
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A compactification by polynomial equations. This gives a uniform
bound on all sector roots over any compact family of normalized triangles.
Our gauge is p₁=(a,0), p₂=(b,c), p₃=(0,0). -/
noncomputable section
open Real Set Metric
namespace Plummer.Compact
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

abbrev Triple := ℂ × ℂ × ℂ

lemma sector_iff (z : ℂ) : inSector z ↔ ‖z‖ ≤ 2*z.re := by
  by_cases hz : z = 0
  · subst z
    simp only [inSector,Complex.arg_zero,norm_zero,Complex.zero_re,mul_zero,le_refl,iff_true]
    constructor <;> linarith [pi_pos]
  rw [inSector,← abs_le,Complex.norm_eq_abs]
  have h1 : |z.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩
  have h2 := Complex.abs.pos hz
  constructor
  · intro h
    have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg)
      (show π/3 ≤ π by linarith [pi_pos]) h
    rw [cos_abs,cos_pi_div_three,Complex.cos_arg hz] at hc
    linarith only [(le_div_iff₀ h2).mp hc]
  · intro h
    by_contra! hh
    have hc := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/3) h1 hh
    rw [cos_abs,cos_pi_div_three,Complex.cos_arg hz] at hc
    linarith only [h,(div_lt_iff h2).mp hc]

lemma sector_closed {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) :
    IsClosed {x | inSector (f x)} := by
  simp_rw [sector_iff]
  exact isClosed_le hf.norm (continuous_const.mul (Complex.continuous_re.comp hf))

variable {X : Type*} [TopologicalSpace X]

structure Family (X : Type*) [TopologicalSpace X] where
  a : X → ℝ
  b : X → ℝ
  c : X → ℝ
  H : X → ℝ
  m : X → ℝ
  n : X → ℝ
  acont : Continuous a
  bcont : Continuous b
  ccont : Continuous c
  hcont : Continuous H
  mcont : Continuous m
  ncont : Continuous n
  apos : ∀ p, 0 < a p
  cpos : ∀ p, 0 < c p
  mnonneg : ∀ p, 0 ≤ m p
  nnonneg : ∀ p, 0 ≤ n p

def U (q : Triple) : ℂ := q.1^3+q.2.1^3+q.2.2^3
lemma U_cont : Continuous U := by unfold U; fun_prop

namespace Family
variable (d : Family X)

def W₁ (p : X) (q : Triple) : ℂ := d.a p * q.1^3 + d.b p * q.2.1^3
def W₂ (p : X) (q : Triple) : ℂ := d.c p * q.2.1^3
def Q (p : X) (q : Triple) : ℂ := d.W₁ p q ^2 + d.W₂ p q ^2
def A₁ (p : X) (q : Triple) : ℂ := q.1^2 - d.m p * q.2.2^2
def A₂ (p : X) (q : Triple) : ℂ := q.2.1^2 - d.n p * q.2.2^2
def B₁ (p : X) (q : Triple) : ℂ :=
  q.1^2 * (2*d.a p*d.W₁ p q - U q *((d.a p:ℂ)^2+d.H p)) +
  d.m p*q.2.2^2*U q*d.H p
def B₂ (p : X) (q : Triple) : ℂ :=
  q.2.1^2 * (2*(d.b p*d.W₁ p q+d.c p*d.W₂ p q) -
    U q *((d.b p:ℂ)^2+(d.c p:ℂ)^2+d.H p)) + d.n p*q.2.2^2*U q*d.H p

def sat : Set (X × Triple) := {v |
    ‖v.2‖ = 1 ∧ inSector v.2.1 ∧ inSector v.2.2.1 ∧ inSector v.2.2.2 ∧
    d.A₁ v.1 v.2 * d.Q v.1 v.2 = U v.2 * d.B₁ v.1 v.2 ∧
    d.A₂ v.1 v.2 * d.Q v.1 v.2 = U v.2 * d.B₂ v.1 v.2 ∧
    d.A₁ v.1 v.2 * d.B₂ v.1 v.2 = d.A₂ v.1 v.2 * d.B₁ v.1 v.2 }

lemma sat_closed : IsClosed d.sat := by
  have h1 := d.acont
  have h2 := d.bcont
  have h3 := d.ccont
  have h4 := d.hcont
  have h5 := d.mcont
  have h6 := d.ncont
  unfold sat
  simp only [Set.setOf_and]
  refine (isClosed_eq (by fun_prop) continuous_const).inter
    ((sector_closed (by fun_prop)).inter ((sector_closed (by fun_prop)).inter
    ((sector_closed (by fun_prop)).inter ((isClosed_eq ?_ ?_).inter
    ((isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_))))))
  all_goals
    simp only [A₁,A₂,B₁,B₂,Q,W₁,W₂,U]
    fun_prop

lemma sat_compact [CompactSpace X] : IsCompact d.sat := by
  apply ((isCompact_univ (X:=X)).prod (isCompact_sphere (0:Triple) 1)).of_isClosed_subset d.sat_closed
  intro x hx
  exact ⟨mem_univ _, by simpa only [Metric.mem_sphere,dist_zero_right] using hx.1⟩

lemma U_ne {p : X} {q : Triple} (hz : (p,q) ∈ d.sat) : U q ≠ 0 := by
  intro hu
  obtain ⟨hn,h1,h2,h3,he,hf,hg⟩ := hz
  have nn : q.1 ≠ 0 ∨ q.2.1 ≠ 0 ∨ q.2.2 ≠ 0 := by
    by_contra! h
    have hq : q = 0 := Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    change ‖q‖ = 1 at hn
    simp [hq] at hn
  change d.A₁ p q * d.Q p q = U q * d.B₁ p q at he
  change d.A₂ p q * d.Q p q = U q * d.B₂ p q at hf
  rw [hu,zero_mul] at he hf
  change d.A₁ p q * d.B₂ p q = d.A₂ p q * d.B₁ p q at hg
  simp only [B₁,B₂,hu,zero_mul,mul_zero,add_zero,sub_zero] at hg
  exact no_horizon (a:=d.a p) (b:=d.b p) (c:=d.c p) (X:=d.W₁ p q) (Y:=d.W₂ p q)
    (d.apos p) (d.cpos p) (d.mnonneg p) (d.nnonneg p)
    h1 h2 h3 nn hu rfl rfl he hf hg

lemma reciprocal_bound [CompactSpace X] : ∃ C : ℝ, ∀ z ∈ d.sat, ‖1 / U z.2‖ ≤ C := by
  apply d.sat_compact.exists_bound_of_continuousOn
  exact continuousOn_const.div (U_cont.comp continuous_snd).continuousOn
    (by rintro ⟨p,q⟩ h;exact d.U_ne h)

end Family
end Plummer.Compact
