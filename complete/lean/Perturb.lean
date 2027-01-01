import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An elementary substitute for degree in complex dimension three.
A holomorphic one-parameter family admits arbitrarily small affine
perturbations regular at every zero for every *real* parameter.
The bad coefficients are covered by three images of real dimension
23 in a space of dimension 24. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

attribute [fun_prop] ContDiff
attribute [fun_prop] contDiff_const contDiff_id ContDiff.comp ContDiff.fst ContDiff.snd
  ContDiff.prod ContDiff.add ContDiff.sub ContDiff.neg ContDiff.mul ContDiff.smul ContDiff.pow
  ContDiff.div_const ContDiff.clm_apply

abbrev V := ℂ × ℂ × ℂ
abbrev Mat := V × V × V
abbrev Params := Mat × V
abbrev Smaller := V × (ℂ × ℂ) × V × V
abbrev Chart := ℝ × Smaller
abbrev ComplexChart := ℂ × Smaller
abbrev Family := ℂ × V → V

def act (a : Mat) (x : V) : V := x.1 • a.1 + x.2.1 • a.2.1 + x.2.2 • a.2.2
def affine (p : Params) (x : V) : V := act p.1 x + p.2
def val (F : Family) (p : Params) (t : ℂ) (x : V) := F (t,x) - affine p x

lemma act_zero (x : V) : act 0 x = 0 := by simp [act]
lemma affine_zero (x : V) : affine 0 x = 0 := by simp [affine,act_zero]
lemma val_zero (F : Family) (t : ℂ) (x : V) : val F 0 t x = F (t,x) := by
  rw [val,affine_zero,sub_zero]
lemma val_add (F : Family) (p q : Params) (t : ℂ) (x : V) :
    val F (p+q) t x = val F p t x - affine q x := by
  simp only [val,affine,act,Prod.fst_add,Prod.snd_add]
  module

def op (a : Mat) : V →L[ℂ] V :=
  { toFun:=act a
    map_add':= by intro x y;simp only [act,Prod.fst_add,Prod.snd_add];module
    map_smul':= by intro c x;simp only [act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      RingHom.id_apply];module
    cont:=by unfold act;fun_prop }

lemma op_apply (a : Mat) (x : V) : op a x=act a x := rfl
lemma smooth_aff : ContDiff ℂ 2 (fun x : Params × V => affine x.1 x.2) := by
  unfold affine act;fun_prop

def slope (F : Family) (q : ℂ × V) (v : V) := fderiv ℂ F q (0,v)
def Regular (F : Family) (p : Params) : Prop :=
  ∀ (t : ℝ) (x : V), val F p t x=0 → ∀ v, slope F (t,x) v=act p.1 v → v=0

lemma slope_smooth {F : Family} (h : ContDiff ℂ 2 F) :
    ContDiff ℝ 1 (fun q : (ℂ × V) × V => slope F q.1 q.2) := by
  apply ContDiff.restrict_scalars ℝ (𝕜':=ℂ)
  have h' : ContDiff ℂ 1 (fderiv ℂ F) := h.fderiv_right (by norm_num)
  exact (h'.comp contDiff_fst).clm_apply (contDiff_const.prod contDiff_snd)

lemma slope_scale {F : Family} {q : ℂ × V} {a : Mat} {v : V}
    (h : slope F q v=act a v) (c : ℂ) : slope F q (c • v)=act a (c • v) := by
  change fderiv ℂ F q (0,c • v)=op a (c • v)
  rw [show ((0:ℂ),c • v)=c • ((0:ℂ),v) by simp,map_smul,map_smul]
  exact congrArg (fun z : V => c • z) h

def image (F : Family) (t : ℂ) (x : V) (a : Mat) : Params := (a,F (t,x)-act a x)
def chart1 (F : Family) (z : ComplexChart) : Params :=
  let t := z.1
  let x := z.2.1
  let b := z.2.2.1.1
  let c := z.2.2.1.2
  let v := z.2.2.2.1
  let w := z.2.2.2.2
  image F t x (slope F (t,x) (1,b,c)-b • v-c • w,v,w)
def chart2 (F : Family) (z : ComplexChart) : Params :=
  let t := z.1
  let x := z.2.1
  let b := z.2.2.1.1
  let c := z.2.2.1.2
  let v := z.2.2.2.1
  let w := z.2.2.2.2
  image F t x (v,slope F (t,x) (b,1,c)-b • v-c • w,w)
def chart3 (F : Family) (z : ComplexChart) : Params :=
  let t := z.1
  let x := z.2.1
  let b := z.2.2.1.1
  let c := z.2.2.1.2
  let v := z.2.2.2.1
  let w := z.2.2.2.2
  image F t x (v,w,slope F (t,x) (b,c,1)-b • v-c • w)

lemma charts_smooth {F : ℂ × V → V} (h : ContDiff ℂ 2 F) :
    ContDiff ℂ 1 (chart1 F) ∧ ContDiff ℂ 1 (chart2 F) ∧ ContDiff ℂ 1 (chart3 F) := by
  have sf := h.of_le (show (1 : ℕ∞) ≤ 2 by norm_num)
  have sd : ContDiff ℂ 1 (fderiv ℂ F) := h.fderiv_right (by norm_num)
  unfold chart1 chart2 chart3 image act slope
  dsimp only
  generalize fderiv ℂ F = D at sd ⊢
  refine ⟨?_,?_,?_⟩ <;> fun_prop

end Plummer.Continuation
