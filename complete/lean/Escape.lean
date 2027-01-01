import Phase

/-! The algebra at infinity. In this module p₃=(0,0), p₁=(a,0), p₂=(b,c),
with a,c positive. All variables qᵢ are limiting coordinates scaled by
the maximum modulus. The lemma does not assume that the limiting masses
are nonzero, apart from the normalization b₃=1. -/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1200000

lemma sector_re {z : ℂ} (h : inSector z) (hn : z ≠ 0) : 0 < z.re := by
  have hc := cos_pos_of_mem_Ioo (show z.arg ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [h.1,pi_pos],by linarith [h.2,pi_pos]⟩)
  rw [Complex.cos_arg hn] at hc
  have := (lt_div_iff (Complex.abs.pos hn)).mp hc
  simpa using this

lemma same_ray {z w : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hz : inSector z) (hw : inSector w) (e : z^2 = (b:ℂ)*w^2) :
    z = (√b:ℂ)*w := by
  have ee : z^2 = ((√b:ℂ)*w)^2 := by
    rw [e,mul_pow,← Complex.ofReal_pow,sq_sqrt hb]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ee with he|he
  · exact he
  by_cases hn : (√b:ℂ)*w = 0
  · rw [he,hn,neg_zero]
  have hw' : w ≠ 0 := right_ne_zero_of_mul hn
  have hz' : z ≠ 0 := he ▸ neg_ne_zero.mpr hn
  have hp := mul_nonneg (sqrt_nonneg b) (sector_re hw hw').le
  have hx := sector_re hz hz'
  rw [he,Complex.neg_re,Complex.re_ofReal_mul] at hx
  exact (not_lt_of_ge (neg_nonpos.mpr hp) hx).elim

lemma coefficient {q₁ q₂ q₃ : ℂ} {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (s₁ : inSector q₁) (s₂ : inSector q₂) (s₃ : inSector q₃)
    (nonzero : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0)
    (sum : q₁^3+q₂^3+q₃^3=0) :
    q₁^2 - (m:ℂ)*q₃^2 ≠ 0 ∨ q₂^2 - (n:ℂ)*q₃^2 ≠ 0 := by
  by_contra! h
  have e₁ := same_ray hm s₁ s₃ (sub_eq_zero.mp h.1)
  have e₂ := same_ray hn s₂ s₃ (sub_eq_zero.mp h.2)
  have hh : q₃ ≠ 0 := by
    intro hh
    simp [e₁,e₂,hh] at nonzero
  have ha : (√m)^3+(√n)^3+1 > (0:ℝ) := by positivity
  have hv := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (pow_ne_zero 3 hh)
  apply hv
  rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_pow]
  rw [e₁,e₂] at sum
  linear_combination sum

lemma null_line {z : ℂ} {a b : ℝ} (h : 0 < a^2+b^2)
    (e : ((a:ℂ)*z)^2+((b:ℂ)*z)^2 = 0) : z = 0 := by
  by_contra hc
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') (pow_ne_zero 2 hc)
  rw [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
  linear_combination e

lemma null_support {q₁ q₂ q₃ X Y : ℂ} {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (nonzero : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0)
    (sum : q₁^3+q₂^3+q₃^3=0)
    (hx : X=(a:ℂ)*q₁^3+(b:ℂ)*q₂^3) (hy : Y=(c:ℂ)*q₂^3)
    (hnull : X^2+Y^2=0) : q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₃ ≠ 0 := by
  have h12 : ¬ (q₁ = 0 ∧ q₂ = 0) := by
    rintro ⟨h1,h2⟩
    simp [h1,h2] at sum
    simp [h1,h2,sum] at nonzero
  rw [hx,hy] at hnull
  have h1 : q₁ ≠ 0 := by
    intro hn
    simp only [hn,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,zero_add] at hnull
    have h2 := null_line (show 0 < b^2+c^2 by positivity) hnull
    exact h12 ⟨hn,pow_eq_zero h2⟩
  have h2 : q₂ ≠ 0 := by
    intro hn
    have h : ((a:ℂ)*q₁^3)^2+(((0:ℝ):ℂ)*q₁^3)^2=0 := by simpa [hn] using hnull
    exact h1 (pow_eq_zero (null_line (by positivity : 0 < a^2+0^2) h))
  refine ⟨h1,h2,?_⟩
  intro h3
  have e : q₁^3 = -q₂^3 := by
    rw [h3,zero_pow (by decide : (3:ℕ) ≠ 0),add_zero] at sum
    exact eq_neg_of_add_eq_zero_left sum
  rw [e] at hnull
  have h : (((b-a:ℝ):ℂ)*q₂^3)^2+((c:ℂ)*q₂^3)^2=0 := by
    rw [Complex.ofReal_sub]; linear_combination hnull
  exact h2 (pow_eq_zero (null_line (by positivity : 0 < (b-a)^2+c^2) h))

theorem impossible_limit {q₁ q₂ q₃ X Y β τ : ℂ} {a b c m n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (s₁ : inSector q₁) (s₂ : inSector q₂) (s₃ : inSector q₃)
    (nonzero : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0)
    (sum : q₁^3+q₂^3+q₃^3=0)
    (hx : X=(a:ℂ)*q₁^3+(b:ℂ)*q₂^3) (hy : Y=(c:ℂ)*q₂^3)
    (hnull : X^2+Y^2=0)
    (e₁ : q₁^2*(β-2*(a:ℂ)*X)=(m:ℂ)*τ)
    (e₂ : q₂^2*(β-2*((b:ℂ)*X+(c:ℂ)*Y))=(n:ℂ)*τ)
    (e₃ : q₃^2*β=τ) : False := by
  obtain ⟨h1,h2,h3⟩ := null_support ha hc nonzero sum hx hy hnull
  have hp : (m:ℂ)*q₁+(n:ℂ)*q₂+q₃ ≠ 0 := by
    intro hh
    have h := congrArg Complex.re hh
    simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.zero_re] at h
    linarith only [h,mul_nonneg hm (sector_re s₁ h1).le,
      mul_nonneg hn (sector_re s₂ h2).le,sector_re s₃ h3]
  have hτ : τ = 0 := by
    have eq : ((m:ℂ)*q₁+(n:ℂ)*q₂+q₃)*τ=0 := by
      linear_combination β*sum - q₁*e₁ - q₂*e₂ - q₃*e₃ + 2*X*hx + 2*Y*hy - 2*hnull
    exact (mul_eq_zero.mp eq).resolve_left hp
  rw [hτ] at e₃
  have hβ := (mul_eq_zero.mp e₃).resolve_left (pow_ne_zero 2 h3)
  rw [hτ,hβ,mul_zero] at e₁
  have hX : X = 0 := by
    have hq := (mul_eq_zero.mp e₁).resolve_left (pow_ne_zero 2 h1)
    by_contra hne
    exact (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')) hne)
      (by linear_combination -hq)
  rw [hX,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,hy] at hnull
  exact pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
    (pow_ne_zero 3 h2)) hnull

#print axioms coefficient
#print axioms impossible_limit
end Plummer
