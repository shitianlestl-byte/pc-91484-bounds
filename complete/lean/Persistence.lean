import Anchor

/-! Local persistence of every isolated zero under small affine
perturbations. Combined with transport, this replaces positivity of
local Brouwer degree for the polynomial family used here. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open Metric
def straight (f : V → V) (p : Params) (z : ℂ × V) : V :=
  f z.2 - z.1 • affine p z.2

variable {f : V → V} {K : Set V} {x : V} {n : ℕ}

lemma straight_smooth (h : ContDiff ℂ 2 f) (p : Params) :
    ContDiff ℂ 2 (straight f p) := by
  unfold straight affine act
  fun_prop

lemma straight_clear (h : ContDiff ℂ 2 f) (hk : IsCompact K) (hi : Inward K f) :
    ∀ᶠ p in 𝓝 (0:Params), Clear K (straight f p) := by
  have hK : IsCompact (I ×ˢ (K \ interior K)) := isCompact_Icc.prod (hk.diff isOpen_interior)
  have hc : Continuous (fun z : Params × ℝ × V => straight f z.1 (z.2.1,z.2.2)) := by
    have hf := h.continuous
    unfold straight affine act;fun_prop
  have hn : ∀ᶠ p in 𝓝 (0:Params), ∀ u ∈ (I ×ˢ (K \ interior K)),
      straight f p (u.1,u.2) ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro u hu
    apply hc.continuousAt.eventually_ne
    change straight f 0 (u.1,u.2) ≠ 0
    simp only [straight,affine_zero,smul_zero,sub_zero]
    exact fun he => hu.2.2 (mem_interior_iff_mem_nhds.mpr (hi _ hu.2.1 he))
  filter_upwards [hn] with p hp
  intro t ht y hy he
  by_contra hh
  exact hp (t,y) ⟨ht,hy,fun hw => hh (mem_interior_iff_mem_nhds.mp hw)⟩ he

lemma zero_persists (h : ContDiff ℂ 2 f) (hk : IsCompact K) (hi : Inward K f)
    (hx : K ∈ 𝓝 x) (he : f x=0) :
    ∀ᶠ p in 𝓝 (0:Params), ∃ y ∈ K, shifted f p y = 0 := by
  filter_upwards [straight_clear h hk hi] with p hc
  by_contra hn
  push_neg at hn
  have z : slice (straight f p) 0=f := by funext y;simp [slice,straight]
  have o : slice (straight f p) 1=shifted f p := by funext y;simp [slice,straight,shifted]
  have hf := straight_smooth h p
  have hs := slice_smooth hf 1
  have hh : Stops 1 K (slice (straight f p) 1) := by
    apply start_stop hs hk
    · rw [o]; exact fun y hy eq => False.elim (hn y hy eq)
    · rw [o]
      rintro ⟨w,_,hw,eq⟩
      exact hn (w 0) (hw 0) (eq 0)
  have ht := transport hf hk hc 1 0 oneI zeroI hh
  rw [z] at ht
  exact no_stop_one h hx he ht

def Isolated (K : Set V) (f : V → V) :=
  ∀ x ∈ K, f x=0 → ∀ᶠ y in 𝓝 x, f y=0 → y=x

lemma isolated_of_finite (hi : Inward K f) (hf : {x ∈ K | f x=0}.Finite) : Isolated K f := by
  intro x hx ex
  have hn : ({y ∈ K | f y=0} \ {x})ᶜ ∈ 𝓝 x :=
    ((hf.diff {x}).isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [hn,hi x hx ex] with y h yk
  intro ey
  by_contra hne
  exact h ⟨⟨yk,ey⟩,hne⟩

lemma isolated_persists (h : ContDiff ℂ 2 f) (hs : ∀ᶠ y in 𝓝 x, f y=0 → y=x)
    (he : f x=0) (W : Set V) (hw : W ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 (0:Params), ∃ y ∈ W, shifted f p y = 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show {y | f y=0 → y=x} ∩ W ∈ 𝓝 x from inter_mem hs hw)
  have hx := closedBall_mem_nhds x hr
  have hi : Inward (closedBall x r) f := by
    intro y hy ey
    rw [(hb hy).1 ey];exact hx
  filter_upwards [zero_persists h (isCompact_closedBall x r) hi hx he] with p hp
  obtain ⟨y,hy,eq⟩ := hp
  exact ⟨y,(hb hy).2,eq⟩

theorem finish (h : ContDiff ℂ 2 f) (hi : Inward K f) (hf : Isolated K f)
    (h₀ : Stops n K f) : ¬Many n K f := by
  intro hm
  have hi' := hi
  have hm' := hm
  rw [← at_zero f] at hi' hm'
  have hp : ∀ᶠ p in 𝓝 (0:Params), Many n K (shifted f p) := by
    apply persist_many (G:=shifted f) hi' hm'
    intro x hx he
    rw [at_zero] at he
    exact isolated_persists h (hf _ hx he) he
  have hg : ContDiff ℂ 2 (constantFamily f) := h.comp contDiff_snd
  obtain ⟨p,hp',ht,hn⟩ := regular_near hg (hp.and h₀)
  exact hn (fun _ _ he => regular_simple (t:=0) hg hp' he) ht

#print axioms isolated_persists
#print axioms finish
end Plummer.Continuation
