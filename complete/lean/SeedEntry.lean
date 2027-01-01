import SeedLift
import Deform

/-! Select a positive starting parameter. Every sufficiently small
affine perturbation has fewer than eight zeros in any fixed cap. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation Plummer.Triangle Metric

def data : Data I where
  H _ := 1
  a _ := 4
  b _ := 4
  c _ := 4
  m t := (t:ℝ)^2
  n t := (t:ℝ)^2
  o _ := 1
  ch := continuous_const
  ca := continuous_const
  cb := continuous_const
  cc := continuous_const
  cm := by fun_prop
  cn := by fun_prop
  co := continuous_const
  bp _ := by norm_num
  mp _ := sq_nonneg _
  np _ := sq_nonneg _
  op _ := by norm_num
  area _ := by norm_num

def triangle (e : ℝ) (h : 0 < e) : Triangle :=
  ⟨1,4,4,4,e^2,e^2,1,by norm_num,by norm_num,by norm_num,by norm_num,
   sq_pos_of_pos h,sq_pos_of_pos h,by norm_num,by norm_num⟩

lemma sys_eq (e : ℝ) (h : 0 < e) : (triangle e h).sys = original e := by
  simp only [sys,triangle,original,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow]
lemma data_eq (e : I) : data.poly e=original (e:ℝ) := by
  simp only [Data.poly,data,original,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow]

lemma epsilon (B : ℝ) : ∃ e : ℝ, e ∈ I ∧ 0 < e ∧
    ∀ᶠ q in 𝓝 (0:Params), ¬Many 8 (cap B) (shifted (original e) q) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (small_count B)
  let e := min (δ/2) 1
  have ep : 0 < e := lt_min (by positivity) (by norm_num)
  have ee : e ∈ I := ⟨ep.le,min_le_right _ _⟩
  have el : e<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨e,ee,ep,?_⟩
  let embed := fun q : Params => ((e:ℂ),((e:ℂ)^2)⁻¹ • q)
  have hc : Continuous embed := by dsimp only [embed];fun_prop
  have he : embed 0 ∈ ball (0:Par) δ := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    simp only [embed,smul_zero,norm_zero,Complex.norm_eq_abs,Complex.abs_of_nonneg ep.le]
    exact max_lt el hd
  have hn : (e:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ep.ne')
  filter_upwards [hc.continuousAt.preimage_mem_nhds (x:=0) (isOpen_ball.mem_nhds he)] with q hq
  have hh := hδ (y:=embed q) hq e rfl ep
  simpa only [embed,residual,smul_inv_smul₀ hn] using hh

lemma no_far {d : Triangle} {C : ℝ} (h : BoundedAt C d) (B : ℝ) :
    ∀ᶠ q in 𝓝 (0:Params), ∀ z ∈ cap B, shifted d.sys q z=0 → ‖z‖ < C := by
  apply (cap_compact B).eventually_forall_of_forall_eventually
  intro z hz
  by_cases he : d.sys z=0
  · have hg : ∀ᶠ a : Params × V in 𝓝 (0,z), ‖a.2‖ < C :=
      (continuous_snd.norm.continuousAt).eventually (gt_mem_nhds (h z hz.2 he))
    exact hg.mono fun _ ha _ => ha
  · have hn : shifted d.sys 0 z≠0 := by rw [at_zero];exact he
    have hc := (smooth_shifted (d.sys_smooth)).continuous
    filter_upwards [hc.continuousAt.eventually_ne (x:=((0:Params),z)) hn] with v hv
    exact fun g => False.elim (hv g)

theorem initial : ∃ d : Triangle, d.equalSides ∧ Controlled d := by
  obtain ⟨C,hC⟩ := data.bounded
  obtain ⟨e,he,hp,hq⟩ := epsilon C
  let d := triangle e hp
  have heq : d.sys = original e := sys_eq e hp
  have hb : BoundedAt C d := by
    intro z hs hz
    apply hC ⟨e,he⟩ z hs
    rw [data_eq];rwa [heq] at hz
  refine ⟨d,⟨rfl,rfl⟩,?_⟩
  filter_upwards [eventually_ge_atTop C] with B hB
  refine ⟨fun z hs hz => (hb z hs hz).trans_le hB,?_⟩
  rw [← heq] at hq
  filter_upwards [hq,no_far hb B] with p hc ht
  rintro _ ⟨w,inj,hw,hz⟩
  exact hc ⟨w,inj,fun i => ⟨(ht _ (hw i) (hz i)).le,(hw i).2⟩,hz⟩

#print axioms initial
end Plummer.Seed
