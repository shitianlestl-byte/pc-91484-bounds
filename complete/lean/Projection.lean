import Eliminant
import Intrinsic

/-! Every closed-sector root projects to one of finitely many ratios.
The eliminant has a nonzero constant coefficient for all allowed data. -/
noncomputable section
namespace Plummer.Elimination
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open Polynomial

lemma res_at_zero {H a b c m n o : ℂ} (hh : H ≠ 0) (hc : c ≠ 0) (ho : o ≠ 0)
    (hs : H+c ≠ 0) (ht : 4*H+c ≠ 0) : res H a b c m n o 0 ≠ 0 := by
  let p := Q1 H a b c m o 0
  let u := p.red (Q2 H a b c 0) o
  have ha : p.a ≠ 0 := by simpa [p,Q1] using (mul_ne_zero ho hs)
  have h1 : p.N (0,1) ≠ 0 := by simpa [p,Quad.N,Q1] using (mul_ne_zero ho hh)
  have h2 : p.N u ≠ 0 := by
    dsimp only [u,p]; rw [norm_at_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ho) (pow_ne_zero _ hc)) hs) ht
  have e : p.red (Q3 H a b c 0) (n*0^2) = (0,0) := by simp [Quad.red]
  change p.N (p.combine u (p.red (Q3 H a b c 0) (n*0^2))) ≠ 0
  rw [e,p.combine_zero,Quad.cube,p.N_mul,p.N_mul,p.N_mul,p.N_mul]
  exact mul_ne_zero (mul_ne_zero ha (mul_ne_zero (mul_ne_zero ha h1) h1))
    (mul_ne_zero (mul_ne_zero ha (mul_ne_zero (mul_ne_zero ha h2) h2)) h2)

lemma project {H a b c m n o s y z K : ℂ} (hn : s ≠ 0)
    (hs : s^3+(s*y)^3+(s*z)^3=1)
    (e₁ : s^2*(H+c*((s*y)^3)^2+b*((s*z)^3)^2+(b+c-a)*(s*y)^3*(s*z)^3)=m*K)
    (e₂ : (s*y)^2*(H+a*((s*z)^3)^2+c*(s^3)^2+(c+a-b)*(s*z)^3*s^3)=n*K)
    (e₃ : (s*z)^2*(H+b*(s^3)^2+a*((s*y)^3)^2+(a+b-c)*s^3*(s*y)^3)=o*K) :
    res H a b c m n o z=0 := by
  apply Quad.eliminate _ _ _ _ _ (y:=y)
  · apply mul_left_cancel₀ (pow_ne_zero 8 hn)
    dsimp only [Q1,Quad.eval]
    linear_combination o*e₁-m*e₃ + s^2*(o-m*z^2)*H*(s^3*(1+y^3+z^3)+1)*hs
  · apply mul_left_cancel₀ (pow_ne_zero 8 hn)
    dsimp only [Q2,Q3,Quad.eval]
    linear_combination o*e₂-n*e₃ + s^2*(o*y^2-n*z^2)*H*(s^3*(1+y^3+z^3)+1)*hs

end Plummer.Elimination

noncomputable section
namespace Plummer.Triangle
open Elimination Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {d : Triangle}

def projection (d : Triangle) : ℂ[X] := polynomial (d.H:ℂ) d.a d.b d.c d.m d.n d.o

lemma projection_ne (d : Triangle) : d.projection ≠ 0 := by
  have hp := d.hp
  have cp := d.cp
  have hz : (d.H:ℂ)+d.c ≠ 0 := by exact_mod_cast (show d.H+d.c ≠ 0 by positivity)
  have hz' : 4*(d.H:ℂ)+d.c ≠ 0 := by exact_mod_cast (show 4*d.H+d.c ≠ 0 by positivity)
  have e : d.projection.eval 0 ≠ 0 := by
    rw [projection,eval_polynomial]
    exact res_at_zero (Complex.ofReal_ne_zero.mpr d.hp.ne') (Complex.ofReal_ne_zero.mpr d.cp.ne')
      (Complex.ofReal_ne_zero.mpr d.op.ne') hz hz'
  exact fun h => e (by rw [h,eval_zero])

lemma Root.projected (q : Root d) : q.u/q.s ∈ d.projection.roots := by
  rw [mem_roots d.projection_ne,IsRoot,projection,eval_polynomial]
  apply project (K:=q.K) q.ns (y:=q.t/q.s)
  all_goals rw [mul_div_cancel₀ _ q.ns,mul_div_cancel₀ _ q.ns]
  · exact q.sum
  · exact q.e₁
  · exact q.e₂
  · exact q.e₃

#print axioms Root.projected
end Plummer.Triangle
