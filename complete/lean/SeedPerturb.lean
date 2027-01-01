import SeedLocal

/-! An affine perturbation of the original equations is multiplied by
ε². For fixed ε > 0 this still ranges over a neighborhood of zero.
Uniformly controlling the two quotients keeps the lifted zeros compact. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

open Plummer.Continuation Plummer.Triangle

def original (e : ℂ) := system 1 4 4 4 (e^2) (e^2) 1
def residual (p : Par) := shifted (original p.1) (p.1^2 • p.2)
def den₁ (p : Params) (z : V) := K z + (affine p z).2.1
def den₂ (p : Params) (z : V) := K z + (affine p z).2.2

lemma affine_scale (a : ℂ) (p : Params) (x : V) : affine (a • p) x = a • affine p x := by
  simp only [affine,act,Prod.smul_fst,Prod.smul_snd]
  module
lemma quad4 (x y : ℂ) : quad 1 4 4 4 x y=J x y := by unfold quad J;ring

lemma records {p : Par} {z : V} (h : residual p z=0) :
    Compact.U z-1-p.1^2*(affine p.2 z).1=0 ∧
    z.1^2*R1 z=p.1^2*den₁ p.2 z ∧ z.2.1^2*R2 z=p.1^2*den₂ p.2 z := by
  rw [residual,shifted,affine_scale,original,sub_eq_zero] at h
  simp only [system,quad4,one_mul,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h
  dsimp only [den₁,den₂,K,Compact.U,R1,R2,R3]
  exact ⟨sub_eq_zero.mpr h.1,by linear_combination h.2.1,by linear_combination h.2.2⟩

lemma residual_cont : Continuous (fun z : Par × V => residual z.1 z.2) := by
  unfold residual shifted original system quad affine act
  dsimp only
  fun_prop
lemma den₁_cont : Continuous (fun z : Par × V => den₁ z.1.2 z.2) := by
  unfold den₁ K R3 J affine act;fun_prop
lemma den₂_cont : Continuous (fun z : Par × V => den₂ z.1.2 z.2) := by
  unfold den₂ K R3 J affine act;fun_prop

lemma knz_at {z : V} (h : residual 0 z=0) : K z ≠ 0 := by
  have he := records h
  simp [affine_zero,sub_eq_zero] at he
  apply knz (s:=z)
  refine ⟨he.1,?_,?_⟩
  · change z.1^3*R1 z=0
    rcases he.2.1 with e|e <;> simp [e]
  · change z.2.1^3*R2 z=0
    rcases he.2.2 with e|e <;> simp [e]

def ratio (p : Par) (z : V) :=
  ‖R1 z‖ / ‖den₁ p.2 z‖ + ‖R2 z‖ / ‖den₂ p.2 z‖

lemma den_zero {z : V} (h : residual 0 z=0) : den₁ 0 z ≠ 0 ∧ den₂ 0 z ≠ 0 := by
  simpa [den₁,den₂,affine_zero] using knz_at h

lemma ratio_cont' (z : Par × V) (h1 : den₁ z.1.2 z.2 ≠ 0) (h2 : den₂ z.1.2 z.2 ≠ 0) :
    ContinuousAt (fun v : Par × V => ratio v.1 v.2) z := by
  have a : Continuous (fun v : Par × V => ‖R1 v.2‖) := by unfold R1 J;fun_prop
  have b : Continuous (fun v : Par × V => ‖R2 v.2‖) := by unfold R2 J;fun_prop
  have d1 := den₁_cont.norm.continuousAt (x:=z)
  have d2 := den₂_cont.norm.continuousAt (x:=z)
  have u := (a.continuousAt (x:=z)).div d1 (norm_ne_zero_iff.mpr h1)
  have v := (b.continuousAt (x:=z)).div d2 (norm_ne_zero_iff.mpr h2)
  exact u.add v

lemma ratio_cont {z : V} (h : residual 0 z=0) :
    ContinuousAt (fun v : Par × V => ratio v.1 v.2) (0,z) :=
  ratio_cont' (0,z) (den_zero h).1 (den_zero h).2

theorem ratios_bounded (B : ℝ) : ∃ L : ℝ, 0 < L ∧
    ∀ᶠ p in 𝓝 (0:Par), ∀ z ∈ cap B, residual p z=0 →
      den₁ p.2 z ≠ 0 ∧ den₂ p.2 z ≠ 0 ∧ ratio p z < L := by
  let Z := cap B ∩ {z | residual 0 z=0}
  have h0 : Continuous (fun z : V => ((0:Par),z)) := by fun_prop
  have h1 := residual_cont.comp h0
  simp only [Function.comp_def] at h1
  have hc : IsCompact Z := (cap_compact B).inter_right (isClosed_eq h1 continuous_const)
  have hg : ContinuousOn (fun z => ratio 0 z) Z := by
    intro z hz
    have h := (ratio_cont hz.2).comp (x:=z) (h0.continuousAt (x:=z))
    simp only [Function.comp_def] at h
    exact h.continuousWithinAt
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f:=fun z => ratio 0 z) hg
  let L := |M|+1
  refine ⟨L,by dsimp only [L];positivity,?_⟩
  apply (cap_compact B).eventually_forall_of_forall_eventually
  intro z hz
  by_cases he : residual 0 z=0
  · obtain ⟨h1,h2⟩ := den_zero he
    have hl : ratio 0 z < L := by
      have hv := hM z ⟨hz,he⟩
      rw [Real.norm_eq_abs] at hv
      dsimp only [L]
      linarith only [hv,le_abs_self (ratio 0 z),le_abs_self M]
    filter_upwards [den₁_cont.continuousAt.eventually_ne (x:=((0:Par),z)) h1,
      den₂_cont.continuousAt.eventually_ne (x:=((0:Par),z)) h2,
      (ratio_cont he).eventually (gt_mem_nhds hl)] with v h₁ h₂ h₃
    exact fun _ => ⟨h₁,h₂,h₃⟩
  · filter_upwards [residual_cont.continuousAt.eventually_ne (x:=((0:Par),z)) he] with v hv
    exact fun h => False.elim (hv h)

#print axioms ratios_bounded
end Plummer.Seed
