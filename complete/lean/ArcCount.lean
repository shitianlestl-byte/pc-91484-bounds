import CountLocal

/-! Constancy of the existence of an n-tuple of distinct zeros
along a regular real arc. The parameter has a holomorphic extension. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

abbrev I := Icc (0:ℝ) 1
lemma zeroI : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
lemma oneI : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one

lemma interval_const (P : ℝ → Prop)
    (ho : ∀ t ∈ I, P t → ∀ᶠ u in 𝓝 t, P u)
    (hc : ∀ t ∈ I, ¬P t → ∀ᶠ u in 𝓝 t, ¬P u)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (h : P a) : P b := by
  let A := {t | P t}
  have hs : I ⊆ interior A ∪ interior Aᶜ := by
    intro t ht
    by_cases hp : P t
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (ho t ht hp))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr (hc t ht hp))
  have hd : Disjoint (interior A) (interior Aᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  have hz : I ⊆ interior A := isPreconnected_Icc.subset_left_of_subset_union
    isOpen_interior isOpen_interior hd hs ⟨a,ha,mem_interior_iff_mem_nhds.mpr (ho a ha h)⟩
  exact interior_subset (hz hb)

variable {F : Family} {K : Set V} {n : ℕ} {p : Params}

def shifted (f : V → V) (p : Params) (x : V) := f x - affine p x
def slice (F : Family) (t : ℝ) (x : V) := F (t,x)
def Clear (K : Set V) (F : Family) := ∀ t ∈ I, Inward K (slice F t)
def matrixFamily (F : Family) (p : Params) (z : ℂ × V) := F z - affine p z.2

lemma smooth_matrix (h : ContDiff ℂ 2 F) (p : Params) : ContDiff ℂ 2 (matrixFamily F p) :=
  h.sub (smooth_aff.comp (contDiff_const.prod contDiff_snd))

lemma full_cont {F : ℂ × V → V} (h : ContDiff ℂ 2 F) :
    Continuous (fun z : Params × ℝ × V => val F z.1 z.2.1 z.2.2) := by
  have hh := h.continuous
  unfold val affine act;fun_prop

theorem arc_count (h : ContDiff ℂ 2 F) (hk : IsCompact K) (hr : Regular F p)
    (hi : Clear K (matrixFamily F p)) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I)
    (hm : Many n K (val F p a)) : Many n K (val F p b) := by
  have hg := (smooth_matrix h p).of_le (show (1:ℕ∞) ≤ 2 by norm_num)
  have rt (t : ℝ) (x : V) (_ : x ∈ K) (hx : val F p t x=0) :=
    regular_simple h hr hx
  apply interval_const (fun t => Many n K (val F p t)) _ _ a b ha hb hm
  · intro t ht hw
    have hw' := open_count (p:=(t:ℂ)) hg (rt t) (hi t ht) hw
    exact (Complex.continuous_ofReal.tendsto t).eventually hw'
  · intro t _ hw
    have hw' := closed_count (p:=(t:ℂ)) hg hk (rt t) hw
    exact (Complex.continuous_ofReal.tendsto t).eventually hw'

theorem clear_near (h : ContDiff ℂ 2 F) (hk : IsCompact K) (hi : Clear K F) :
    ∀ᶠ p in 𝓝 (0:Params), Clear K (matrixFamily F p) := by
  have hK : IsCompact (I ×ˢ (K \ interior K)) := isCompact_Icc.prod (hk.diff isOpen_interior)
  have hn : ∀ᶠ p in 𝓝 (0:Params), ∀ u ∈ (I ×ˢ (K \ interior K)),
      val F p u.1 u.2 ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro u hu
    apply (full_cont h).continuousAt.eventually_ne
    change val F 0 u.1 u.2 ≠ 0
    rw [val_zero]
    exact fun he => hu.2.2 (mem_interior_iff_mem_nhds.mpr (hi u.1 hu.1 _ hu.2.1 he))
  filter_upwards [hn] with p hp
  intro t ht x hx he
  by_contra hh
  exact hp (t,x) ⟨ht,hx,fun hw => hh (mem_interior_iff_mem_nhds.mp hw)⟩ he

#print axioms arc_count
end Plummer.Continuation
