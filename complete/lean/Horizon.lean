import Escape

/-!
Polynomial elimination of the potentially unbounded scalar beta.
It is enough to exclude solutions of three polynomial identities at
u = 0, where u is the inverse cube of the largest coordinate modulus.
For affine input the two equations have the form Aᵢ W² = u Bᵢ.
The third identity is obtained by eliminating W² when u is nonzero.
-/
noncomputable section
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 900000

lemma eliminate_beta {A B C D U W : ℂ} (h : U ≠ 0)
    (e₁ : A * W = U * C) (e₂ : B * W = U * D) : A * D = B * C := by
  apply mul_left_cancel₀ h
  linear_combination B*e₁ - A*e₂

lemma beta_exists {A B C D : ℂ} (nz : A ≠ 0 ∨ B ≠ 0) (h : A*D = B*C) :
    ∃ β : ℂ, A*β=C ∧ B*β=D := by
  rcases nz with hn|hn
  · refine ⟨C/A,mul_div_cancel₀ _ hn,?_⟩
    rw [← mul_div_assoc,← h,mul_div_cancel_left₀ _ hn]
  · refine ⟨D/B,?_,mul_div_cancel₀ _ hn⟩
    rw [← mul_div_assoc,h,mul_div_cancel_left₀ _ hn]

theorem no_horizon {q₁ q₂ q₃ X Y : ℂ} {a b c m n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (s₁ : inSector q₁) (s₂ : inSector q₂) (s₃ : inSector q₃)
    (nonzero : q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0)
    (sum : q₁^3+q₂^3+q₃^3=0)
    (hx : X=(a:ℂ)*q₁^3+(b:ℂ)*q₂^3) (hy : Y=(c:ℂ)*q₂^3)
    (h1 : (q₁^2-(m:ℂ)*q₃^2)*(X^2+Y^2)=0)
    (h2 : (q₂^2-(n:ℂ)*q₃^2)*(X^2+Y^2)=0)
    (cross : (q₁^2-(m:ℂ)*q₃^2)*(q₂^2*(2*((b:ℂ)*X+(c:ℂ)*Y))) =
      (q₂^2-(n:ℂ)*q₃^2)*(q₁^2*(2*(a:ℂ)*X))) : False := by
  have h := coefficient hm hn s₁ s₂ s₃ nonzero sum
  obtain ⟨β,e₁,e₂⟩ := beta_exists h cross
  have hz : X^2+Y^2=0 := by
    rcases h with e|e
    · exact (mul_eq_zero.mp h1).resolve_left e
    · exact (mul_eq_zero.mp h2).resolve_left e
  exact impossible_limit (β := β) (τ := q₃^2*β) ha hc hm hn s₁ s₂ s₃ nonzero sum
    hx hy hz (by linear_combination e₁) (by linear_combination e₂) rfl

/-- A scaled equation before the limit, with p₃ at the origin,
P=(X/u,Y/u), and pᵢ=(a,b). Both sides have been multiplied by u². -/
theorem scaled_equation {X Y u q w a b m H : ℂ}
    (h : q^2*((X-u*a)^2+(Y-u*b)^2+H*u^2)=m*w^2*(X^2+Y^2+H*u^2)) :
    (q^2-m*w^2)*(X^2+Y^2)=
      u*(q^2*(2*(a*X+b*Y)-u*(a^2+b^2+H))+m*w^2*u*H) := by
  linear_combination h

#print axioms eliminate_beta
#print axioms scaled_equation
#print axioms no_horizon
end Plummer
