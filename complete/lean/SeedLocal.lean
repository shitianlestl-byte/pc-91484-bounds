import SeedJacobian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Directional differentiation of the augmented map. The nonsingular
five-variable limiting fiber gives a stable upper bound on every
fixed compact subset of the five closed sectors. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation

lemma lift_smooth : ContDiff ℂ 1 lift := by
  unfold lift affine act Compact.U K R1 R2 R3 J
  dsimp only
  fun_prop

lemma base_smooth : ContDiff ℂ 1 base := by
  rw [← base_eq];exact lift_smooth.comp (contDiff_const.prod contDiff_id)

lemma linear_d (x v : ℂ) : HasDerivAt (fun t : ℂ => x+t*v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℂ)).mul_const v).const_add x)

lemma dthree (x v : ℂ) : HasDerivAt (fun t : ℂ => (x+t*v)^3) (d3 x v) 0 := by
  simpa [d3] using ((linear_d x v).pow 3)

lemma dtwo (x v : ℂ) : HasDerivAt (fun t : ℂ => (x+t*v)^2) (2*x*v) 0 := by
  simpa using ((linear_d x v).pow 2)

lemma dj {a b : ℂ → ℂ} {u v : ℂ} (ha : HasDerivAt a u 0) (hb : HasDerivAt b v 0) :
    HasDerivAt (fun t => J (a t) (b t)) (D (a 0) (b 0) u v) 0 := by
  unfold J D
  convert (((hasDerivAt_const (0:ℂ) (1:ℂ)).add ((ha.pow 2).const_mul 4)).add
    ((hb.pow 2).const_mul 4)).add ((ha.const_mul 4).mul hb) using 1
  norm_num
  ring

lemma deriv_base (w v : W) :
    HasDerivAt (fun t : ℂ => base (w+t • v)) (jac w v) 0 := by
  have h1 := dthree w.1.1 v.1.1
  have h2 := dthree w.1.2.1 v.1.2.1
  have h3 := dthree w.1.2.2 v.1.2.2
  have h4 := linear_d w.2.1 v.2.1
  have h5 := linear_d w.2.2 v.2.2
  have hz := ((h1.add h2).add h3).sub_const 1
  have hk := (dtwo w.1.2.2 v.1.2.2).mul (dj h1 h2)
  have ha := (dj h2 h3).sub ((dtwo w.2.1 v.2.1).mul hk)
  have hb := (dj h3 h1).sub ((dtwo w.2.2 v.2.2).mul hk)
  have hc := (linear_d w.1.1 v.1.1).mul h4
  have hd := (linear_d w.1.2.1 v.1.2.1).mul h5
  simpa only [base,jac,Compact.U,K,dK,R1,R2,R3,dR1,dR2,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_mul,add_zero] using
    ((hz.prod (ha.prod hb)).prod (hc.prod hd))

theorem base_simple {w : W} (h : base w=0) : Simple base w := by
  intro v hv
  have he : HasDerivAt (fun t : ℂ => w+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add w)
  have hd : HasFDerivAt base (fderiv ℂ base w) (w+(0:ℂ) • v) := by
    rw [zero_smul,add_zero]
    exact (base_smooth.differentiable le_rfl w).hasFDerivAt
  have hx := (deriv_base w v).unique (hd.comp_hasDerivAt 0 he)
  exact jac_kernel (fiber_of_zero h) (hx.trans hv)

theorem no_eight_near {L : Set W} (hc : IsCompact L) (hs : ∀ w ∈ L, good w) :
    ∀ᶠ p in 𝓝 (0:Par), ¬ Many 8 L (fun w => lift (p,w)) := by
  apply closed_count (p:=(0:Par)) lift_smooth hc
  · intro w _ he
    change (fun w => lift (0,w)) w=0 at he
    rw [base_eq] at he ⊢
    exact base_simple he
  · rw [base_eq]; exact seven_limit hs

#print axioms base_simple
#print axioms no_eight_near
end Plummer.Seed
