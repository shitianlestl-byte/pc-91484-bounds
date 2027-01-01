import Projection
import RealLift

/-! Finiteness without invoking a projective intersection theorem.
Two ratio eliminants leave only a cubic choice of scale. -/
noncomputable section
open Set Polynomial
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1400000

def choices (w : ℂ) : Set ℂ := {z | z^3=w}

lemma finite_choices (w : ℂ) : (choices w).Finite := by
  let p : ℂ[X] := X^3-C w
  have hn : p ≠ 0 := by
    intro he
    have e₀ := congrArg (eval (0:ℂ)) he
    have e₁ := congrArg (eval (1:ℂ)) he
    simp [p] at e₀ e₁
    simp [e₀] at e₁
  apply (p.roots.toFinset.finite_toSet).subset
  intro z hz
  have he : z^3=w := hz
  simp [Multiset.mem_toFinset,mem_roots hn,IsRoot]
  simp [p,he]

def allowed (d : Triangle) := (↑d.projection.roots.toFinset : Set ℂ)
lemma finite_allowed (d : Triangle) : d.allowed.Finite := Finset.finite_toSet _
lemma Root.allowed {d : Triangle} (q : Root d) : q.u/q.s ∈ d.allowed :=
  Multiset.mem_toFinset.mpr q.projected

def scaleCube (a b : ℂ) := (1+(b⁻¹)^3+a^3)⁻¹
def liftTriple (a b z : ℂ) : Compact.Triple := (z,b⁻¹*z,a*z)

lemma by_scaling {s t u a b : ℂ} (hs : s≠0) (_ht : t≠0)
    (hz : s^3+t^3+u^3=1) (ha : u/s=a) (hb : s/t=b) :
    s ∈ choices (scaleCube a b) ∧ liftTriple a b s=(s,t,u) := by
  have h1 : b⁻¹*s=t := by rw [← hb,inv_div,div_mul_cancel₀ _ hs]
  have h2 : a*s=u := by rw [← ha,div_mul_cancel₀ _ hs]
  have he : (1+(b⁻¹)^3+a^3)*s^3=1 := by
    rw [add_mul,add_mul,one_mul,← mul_pow,← mul_pow,h1,h2,hz]
  exact ⟨(inv_eq_of_mul_eq_one_right he).symm,by rw [liftTriple,h1,h2]⟩

theorem finite_fiber (d : Triangle) : (range (@coords d)).Finite := by
  let S := ⋃ a ∈ d.allowed, ⋃ b ∈ d.cycle.allowed,
    (liftTriple a b) '' (choices (scaleCube a b))
  have hs : S.Finite := d.finite_allowed.biUnion fun a _ =>
    d.cycle.finite_allowed.biUnion fun b _ => (finite_choices _).image _
  apply hs.subset
  rintro _ ⟨q,rfl⟩
  obtain ⟨hh,eq⟩ := by_scaling q.ns q.nt q.sum rfl rfl
  exact mem_iUnion₂.mpr ⟨_,q.allowed,mem_iUnion₂.mpr ⟨_,q.cycle.allowed,q.s,hh,eq⟩⟩

#print axioms finite_fiber
end Plummer.Triangle
