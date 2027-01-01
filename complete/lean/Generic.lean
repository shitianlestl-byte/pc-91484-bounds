import Perturb

/-! A nonzero kernel direction has at least one nonzero coordinate.
Normalizing it to one recovers the corresponding column of the
perturbing matrix. The equation itself fixes the affine offset. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open FiniteDimensional

def embed (z : Chart) : ComplexChart := (z.1,z.2)
def bad (F : Family) : Set Params :=
  range (chart1 F ∘ embed) ∪ range (chart2 F ∘ embed) ∪ range (chart3 F ∘ embed)

lemma small_range {f : ComplexChart → Params} (hf : ContDiff ℂ 1 f) :
    dimH (range (f ∘ embed)) < finrank ℝ Params := by
  have he : ContDiff ℝ 1 embed :=
    ((Complex.ofRealCLM.contDiff).comp contDiff_fst).prod contDiff_snd
  apply lt_of_le_of_lt (((hf.restrict_scalars ℝ).comp he).dimH_range_le)
  have hd : finrank ℝ Chart < finrank ℝ Params := by
    norm_num [Chart,Smaller,Params,Mat,V,finrank_prod,Complex.finrank_real_complex,finrank_self]
  exact_mod_cast hd

lemma outside_regular {F : Family} {p : Params} (hp : p ∉ bad F) : Regular F p := by
  intro t x he v hv
  have h : image F t x p.1 = p := by
    rw [val,sub_eq_zero,affine] at he
    simp [image,he]
  by_contra nz
  have hh : ∃ w : V, slope F (t,x) w = act p.1 w ∧ (w.1=1 ∨ w.2.1=1 ∨ w.2.2=1) := by
    by_cases ha : v.1=0
    · by_cases hb : v.2.1=0
      · have hc : v.2.2 ≠ 0 := fun e => nz (Prod.ext ha (Prod.ext hb e))
        exact ⟨_,slope_scale hv v.2.2⁻¹,Or.inr (Or.inr (inv_mul_cancel₀ hc))⟩
      · exact ⟨_,slope_scale hv v.2.1⁻¹,Or.inr (Or.inl (inv_mul_cancel₀ hb))⟩
    · exact ⟨_,slope_scale hv v.1⁻¹,Or.inl (inv_mul_cancel₀ ha)⟩
  apply hp
  obtain ⟨⟨a,b,c⟩,e,he⟩ := hh
  change a=1 ∨ b=1 ∨ c=1 at he
  rcases he with rfl|rfl|rfl
  · refine Or.inl (Or.inl ⟨(t,x,(b,c),p.1.2.1,p.1.2.2),?_⟩)
    have g : slope F (t,x) (1,b,c) - b • p.1.2.1 - c • p.1.2.2 = p.1.1 := by
      rw [e,act];simp only [one_smul];module
    dsimp only [Function.comp_apply,chart1,embed]
    rw [g];exact h
  · refine Or.inl (Or.inr ⟨(t,x,(a,c),p.1.1,p.1.2.2),?_⟩)
    have g : slope F (t,x) (a,1,c) - a • p.1.1 - c • p.1.2.2 = p.1.2.1 := by
      rw [e,act];simp only [one_smul];module
    dsimp only [Function.comp_apply,chart2,embed]
    rw [g];exact h
  · refine Or.inr ⟨(t,x,(a,b),p.1.1,p.1.2.1),?_⟩
    have g : slope F (t,x) (a,b,1) - a • p.1.1 - b • p.1.2.1 = p.1.2.2 := by
      rw [e,act];simp only [one_smul];module
    dsimp only [Function.comp_apply,chart3,embed]
    rw [g];exact h

theorem regular_dense {F : Family} (h : ContDiff ℂ 2 F) : Dense {p | Regular F p} := by
  have hh : dimH (bad F) < finrank ℝ Params := by
    obtain ⟨h₁,h₂,h₃⟩ := charts_smooth h
    rw [bad,dimH_union,dimH_union,max_lt_iff,max_lt_iff]
    exact ⟨⟨small_range h₁,small_range h₂⟩,small_range h₃⟩
  exact Dense.mono (fun _ hp => outside_regular hp) (dense_compl_of_dimH_lt_finrank hh)

#print axioms regular_dense
end Plummer.Continuation
