import ArcCount

/-! Transport a bound for all nearby regular affine perturbations.
Singular fibers along the original arc do not require a choice of a
continuous branch. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

def RegularOn (K : Set V) (f : V → V) := ∀ x ∈ K, f x=0 → Simple f x
def Stops (n : ℕ) (K : Set V) (f : V → V) :=
  ∀ᶠ p in 𝓝 (0:Params), RegularOn K (shifted f p) → ¬Many n K (shifted f p)

variable {F : Family} {K : Set V} {n : ℕ}

lemma slice_smooth (h : ContDiff ℂ 2 F) (t : ℝ) : ContDiff ℂ 2 (slice F t) :=
  h.comp (contDiff_const.prod contDiff_id)

lemma smooth_shifted {f : V → V} (h : ContDiff ℂ 2 f) :
    ContDiff ℂ 2 (fun z : Params × V => shifted f z.1 z.2) :=
  (h.comp contDiff_snd).sub smooth_aff

lemma shift_open {f : V → V} (h : ContDiff ℂ 2 f) {p : Params}
    (hr : RegularOn K (shifted f p)) (hi : Inward K (shifted f p))
    (hm : Many n K (shifted f p)) :
    ∀ᶠ q in 𝓝 p, Many n K (shifted f q) :=
  open_count (p:=p) ((smooth_shifted h).of_le (by norm_num)) hr hi hm

lemma regular_near (h : ContDiff ℂ 2 F) {p : Params} {P : Params → Prop}
    (he : ∀ᶠ q in 𝓝 p, P q) : ∃ q, Regular F q ∧ P q := by
  obtain ⟨q,hq,h'⟩ := (regular_dense h).inter_nhds_nonempty he
  exact ⟨q,hq,h'⟩

theorem transport (h : ContDiff ℂ 2 F) (hk : IsCompact K) (hi : Clear K F)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (h₀ : Stops n K (slice F a)) :
    Stops n K (slice F b) := by
  have h' := (clear_near h hk hi).and h₀
  filter_upwards [h'.eventually_nhds] with p hp
  intro hr hm
  have hi' : Inward K (shifted (slice F b) p) := hp.self_of_nhds.1 b hb
  have hh := shift_open (slice_smooth h b) hr hi' hm
  obtain ⟨q,hq,⟨hc,hf⟩,h₁⟩ := regular_near h (hp.and hh)
  have reg : RegularOn K (shifted (slice F a) q) := fun _ _ he => regular_simple h hq he
  exact hf reg (arc_count h hk hq hc b a hb ha h₁)

lemma at_zero (f : V → V) : shifted f 0 = f := by
  ext x <;> simp [shifted,affine_zero]

theorem start_stop {f : V → V} (h : ContDiff ℂ 2 f) (hk : IsCompact K)
    (hr : RegularOn K f) (hm : ¬Many n K f) : Stops n K f := by
  have hg := (smooth_shifted h).of_le (show (1:ℕ∞) ≤ 2 by norm_num)
  rw [← at_zero f] at hr hm
  exact (closed_count (p:=(0:Params)) hg hk hr hm).mono (fun _ hn _ => hn)

#print axioms transport
end Plummer.Continuation
