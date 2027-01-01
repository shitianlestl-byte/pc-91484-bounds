import Compact

/-! Uniform boundedness for zeros in the sector, including the limit
of two vanishing masses. This is the compactness lemma in the gauge
p₁=(a,0), p₂=(b,c), p₃=(0,0). -/
noncomputable section
open Real
namespace Plummer.Compact
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

lemma U_scale (r : ℝ) (s : Triple) : U (r • s) = (r:ℂ)^3 * U s := by
  simp only [U,Prod.smul_fst,Prod.smul_snd,Complex.real_smul];ring

lemma sector_scale {s : ℂ} (hs : inSector s) {r : ℝ} (hr : 0 < r) :
    inSector (r • s) := by
  rw [Complex.real_smul,inSector,Complex.arg_real_mul _ hr]
  exact hs

lemma change_scale {X Y q w a b m H : ℂ} (r : ℂ)
    (h : q^2*((X-a)^2+(Y-b)^2+H)=m*w^2*(X^2+Y^2+H)) :
    (r*q)^2*((r^3*X-r^3*a)^2+(r^3*Y-r^3*b)^2+H*(r^3)^2) =
    m*(r*w)^2*((r^3*X)^2+(r^3*Y)^2+H*(r^3)^2) := by
  linear_combination r^8*h

namespace Family
variable {X : Type*} [TopologicalSpace X] (d : Family X)

def root (p : X) (s : Triple) : Prop :=
  U s = 1 ∧ inSector s.1 ∧ inSector s.2.1 ∧ inSector s.2.2 ∧
  s.1^2*((d.W₁ p s-d.a p)^2+d.W₂ p s^2+d.H p)=
    d.m p*s.2.2^2*(d.Q p s+d.H p) ∧
  s.2.1^2*((d.W₁ p s-d.b p)^2+(d.W₂ p s-d.c p)^2+d.H p)=
    d.n p*s.2.2^2*(d.Q p s+d.H p)

lemma W₁_scale (r : ℝ) (s : Triple) (p : X) :
    d.W₁ p (r • s) = (r:ℂ)^3 * d.W₁ p s := by
  simp only [W₁,Prod.smul_fst,Prod.smul_snd,Complex.real_smul];ring

lemma W₂_scale (r : ℝ) (s : Triple) (p : X) :
    d.W₂ p (r • s) = (r:ℂ)^3 * d.W₂ p s := by
  simp only [W₂,Prod.smul_fst,Prod.smul_snd,Complex.real_smul];ring

lemma root_ne {p : X} {s : Triple} (hs : d.root p s) : s ≠ 0 := by
  intro he
  have hz := hs.1
  simp [he,U] at hz

lemma scaled_root {p : X} {s : Triple} (hr : d.root p s) :
    (p,‖s‖⁻¹ • s) ∈ d.sat := by
  have nz := norm_pos_iff.mpr (d.root_ne hr)
  let r := ‖s‖⁻¹
  have hp : 0 < r := inv_pos.mpr nz
  obtain ⟨hu,h1,h2,h3,eq1,eq2⟩ := hr
  have hq : ‖r • s‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hp.le]
    exact inv_mul_cancel₀ nz.ne'
  have hu' : U (r • s) = (r:ℂ)^3 := by rw [U_scale,hu,mul_one]
  have hn : U (r • s) ≠ 0 := by rw [hu']; exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hp.ne')
  have e1 : d.A₁ p (r • s) * d.Q p (r • s) = U (r • s)*d.B₁ p (r • s) := by
    have he := scaled_equation (change_scale (r:ℂ)
      (X:=d.W₁ p s) (Y:=d.W₂ p s) (q:=s.1) (w:=s.2.2)
      (a:=d.a p) (b:=0) (H:=d.H p) (m:=d.m p) (by simpa only [sub_zero,Q] using eq1))
    simp only [B₁,A₁,Q,d.W₁_scale,d.W₂_scale,hu',Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
    linear_combination he
  have e2 : d.A₂ p (r • s) * d.Q p (r • s) = U (r • s)*d.B₂ p (r • s) := by
    have he := scaled_equation (change_scale (r:ℂ)
      (X:=d.W₁ p s) (Y:=d.W₂ p s) (q:=s.2.1) (w:=s.2.2)
      (a:=d.b p) (b:=d.c p) (H:=d.H p) (m:=d.n p) eq2)
    simp only [B₂,A₂,Q,d.W₁_scale,d.W₂_scale,hu',Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
    linear_combination he
  exact ⟨hq,sector_scale h1 hp,sector_scale h2 hp,sector_scale h3 hp,
    e1,e2,eliminate_beta hn e1 e2⟩

theorem uniform_bound [CompactSpace X] :
    ∃ C : ℝ, ∀ p : X, ∀ s : Triple, d.root p s → ‖s‖ ≤ C := by
  obtain ⟨B,hB⟩ := d.reciprocal_bound
  refine ⟨max 1 B,?_⟩
  intro p s hs
  have h := hB _ (d.scaled_root hs)
  change ‖1 / U (‖s‖⁻¹ • s)‖ ≤ B at h
  rw [U_scale,hs.1,mul_one,Complex.ofReal_inv,inv_pow,one_div,inv_inv,
    norm_pow,Complex.norm_eq_abs,Complex.abs_of_nonneg (norm_nonneg s)] at h
  rcases le_or_gt ‖s‖ 1 with h₁|h₁
  · exact le_max_of_le_left h₁
  apply le_max_of_le_right
  have h₂ : 1 ≤ ‖s‖^2 := by nlinarith
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right h₂ (norm_nonneg s)]
    : ‖s‖ ≤ ‖s‖^3) h

#print axioms uniform_bound
end Family
end Plummer.Compact
