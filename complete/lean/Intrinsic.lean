import Triangle

/-! No vanishing multiplier. All claims in this file are in squared
side coordinates, including the support and circumcenter calculations. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1700000

lemma circum {a b c H : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < H) (ar : 0 < 4*a*b-(a+b-c)^2)
    {u v w : ℂ} (hs : u+v+w=1)
    (e₁ : R H a b c v w = 0)
    (e₂ : R H b c a w u = 0)
    (e₃ : R H c a b u v = 0) : False := by
  rw [show w=1-u-v by linear_combination hs] at e₁ e₂
  unfold R at e₁ e₂ e₃
  let k : ℂ := (a:ℂ)+b-c
  let Δ : ℂ := 4*(a:ℂ)*b-k^2
  have h₁ : 2*(b:ℂ)*u+k*v=b := by dsimp only [k]; linear_combination e₃-e₁
  have h₂ : k*u+2*(a:ℂ)*v=a := by dsimp only [k]; linear_combination e₃-e₂
  have h₃ : 2*(H:ℂ)+b*u+a*v=0 := by
    dsimp only [k] at h₁ h₂
    linear_combination 2*e₃-u*h₁-v*h₂
  have hu : Δ*u=(a:ℂ)*(2*b-k) := by
    dsimp only [Δ];linear_combination 2*(a:ℂ)*h₁-k*h₂
  have hv : Δ*v=(b:ℂ)*(2*a-k) := by
    dsimp only [Δ];linear_combination 2*(b:ℂ)*h₂-k*h₁
  have hp : 0 < H * (4*a*b-(a+b-c)^2)+a*b*c := by positivity
  apply Complex.ofReal_ne_zero.mpr hp.ne'
  push_cast
  dsimp only [Δ,k] at hu hv
  linear_combination ((4*(a:ℂ)*b-((a:ℂ)+b-c)^2)*h₃-(b:ℂ)*hu-(a:ℂ)*hv)/2

namespace Root
variable {d : Triangle} (q : Root d)

lemma nz_left (hk : q.K=0) (hs : q.s=0) : False := by
  have e₂ := q.e₂
  have e₃ := q.e₃
  simp only [R,hs,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_mul,add_zero,
    hk] at e₂ e₃
  apply two_support d.ap d.hp (x:=q.t^3) (y:=q.u^3) (by simpa [hs] using q.sum)
  · linear_combination q.t*e₂
  · linear_combination q.u*e₃

theorem nz : q.K ≠ 0 := by
  intro hk
  have ns := pow_ne_zero 2 (fun z => q.nz_left hk z)
  have nt := pow_ne_zero 2 (fun z => q.cycle.nz_left hk z)
  have nu := pow_ne_zero 2 (fun z => q.cycle.cycle.nz_left hk z)
  have e₁ := q.e₁
  have e₂ := q.e₂
  have e₃ := q.e₃
  rw [hk,mul_zero] at e₁ e₂ e₃
  exact circum d.ap d.bp d.cp d.hp d.area q.sum
    ((mul_eq_zero.mp e₁).resolve_left ns) ((mul_eq_zero.mp e₂).resolve_left nt)
    ((mul_eq_zero.mp e₃).resolve_left nu)

lemma ns : q.s ≠ 0 := by
  intro h
  have e := q.e₁
  rw [h,zero_pow (by decide),zero_mul] at e
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr d.mp.ne') q.nz e.symm

lemma nt : q.t ≠ 0 := q.cycle.ns
lemma nu : q.u ≠ 0 := q.cycle.cycle.ns

end Root

lemma point_real {a b c H : ℝ} (hb : 0 < b) (hh : 0 < H)
    (ar : 0 < 4*b*c-(b+c-a)^2)
    {v w : ℂ} (hv : v.im=0) (hw : w.im=0) :
    ∃ r : ℝ, 0 < r ∧ R H a b c v w = (r:ℂ) := by
  refine ⟨H+c*v.re^2+b*w.re^2+(b+c-a)*v.re*w.re,?_,?_⟩
  · apply pos_of_mul_pos_right _ (show 0 ≤ 4*b by positivity)
    linarith only [mul_pos (show 0 < 4*b by positivity) hh, mul_nonneg ar.le (sq_nonneg v.re),
      sq_nonneg (2*b*w.re+(b+c-a)*v.re)]
  · have h₁ : (v.re:ℂ) = v := Complex.ext rfl (by simpa using hv.symm)
    have h₂ : (w.re:ℂ) = w := Complex.ext rfl (by simpa using hw.symm)
    unfold R
    push_cast
    rw [h₁,h₂]

#print axioms Root.nz
end Plummer.Triangle
