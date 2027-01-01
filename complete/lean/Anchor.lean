import Transport
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Even a singular zero contributes. A scalar linear perturbation
fixing the given zero makes it regular outside a finite exceptional set.
Nearby affine perturbations then have a zero in any prescribed neighborhood. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

def diag (a : ℂ) : Mat := ((a,0,0),(0,a,0),(0,0,a))
def anchor (x : V) (a : ℂ) : Params := (diag a,-(a • x))

lemma act_diag (a : ℂ) (x : V) : act (diag a) x = a • x := by
  ext <;> simp [act,diag,mul_comm]
lemma anchor_zero (x : V) : anchor x 0=0 := by simp [anchor,diag]
lemma anchor_fix (x : V) (a : ℂ) : affine (anchor x a) x = 0 := by
  simp [anchor,affine,act_diag]

variable {K : Set V} {x : V} {f : V → V}

lemma anchored {S : Set Params} (hs : S ∈ 𝓝 (0:Params)) (h : ContDiff ℂ 2 f)
    (he : f x=0) :
    ∃ p ∈ S, shifted f p x=0 ∧ Simple (shifted f p) x := by
  have hc : Continuous (anchor x) := by unfold anchor diag;fun_prop
  have hn : anchor x ⁻¹' S ∈ 𝓝 (0:ℂ) :=
    hc.continuousAt.preimage_mem_nhds (by rw [anchor_zero];exact hs)
  let T := (fderiv ℂ f x).toLinearMap
  obtain ⟨a,ha,ne⟩ := (infinite_of_mem_nhds _ hn).exists_not_mem_finite
    (Module.End.finite_hasEigenvalue T)
  refine ⟨anchor x a,ha,by rw [shifted,he,anchor_fix,sub_zero],?_⟩
  have hf := (h.differentiable (by norm_num) x).hasFDerivAt
  have hd : HasFDerivAt (affine (anchor x a)) (op (diag a)) x :=
    (op (diag a)).hasFDerivAt.add_const (-(a • x))
  have hg : HasFDerivAt (shifted f (anchor x a)) (fderiv ℂ f x - op (diag a)) x := hf.sub hd
  intro v hv
  rw [hg.fderiv,ContinuousLinearMap.sub_apply,op_apply,act_diag,sub_eq_zero] at hv
  by_contra nv
  exact ne (Module.End.hasEigenvalue_of_hasEigenvector
    (show Module.End.HasEigenvector T a v from ⟨Module.End.mem_eigenspace_iff.mpr hv,nv⟩))

def constantFamily (f : V → V) (z : ℂ × V) : V := f z.2

theorem no_stop_one (h : ContDiff ℂ 2 f) (hx : K ∈ 𝓝 x) (he : f x=0) :
    ¬Stops 1 K f := by
  intro h₀
  let S := {p : Params | RegularOn K (shifted f p) → ¬Many 1 K (shifted f p)}
  have hs : S ∈ 𝓝 (0:Params) := h₀
  obtain ⟨p,hp,eq,hs'⟩ := anchored (interior_mem_nhds.mpr hs) h he
  have hh := local_root (p:=p) ((smooth_shifted h).of_le (by norm_num)) hs'
  have h₁ : ∀ᶠ q in 𝓝 p, ∃ y ∈ K, shifted f q y=0 := local_exists hh eq hx
  have h₂ : ∀ᶠ q in 𝓝 p, q ∈ S := mem_interior_iff_mem_nhds.mp hp
  have hf : ContDiff ℂ 2 (constantFamily f) := h.comp contDiff_snd
  obtain ⟨q,hq,⟨y,hy,hf'⟩,hsq⟩ := regular_near hf (h₁.and h₂)
  have hr : RegularOn K (shifted f q) := fun z _ hz => regular_simple (t:=0) hf hq hz
  exact hsq hr ⟨fun _ => y,fun i j _ => Subsingleton.elim i j,fun _ => hy,fun _ => hf'⟩

#print axioms no_stop_one
end Plummer.Continuation
