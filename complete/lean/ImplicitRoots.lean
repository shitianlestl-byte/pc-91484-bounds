import Generic

/-! Local inversion in a product, with the parameter carried along. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
def Simple (f : V → V) (x : V) : Prop := ∀ v, fderiv ℂ f x v=0 → v=0
def extend (G : E × V → V) (z : E × V) := (z.1,G z)
def IsLocal {Z : Type*} [TopologicalSpace Z] (f : Z → Z) (z : Z) :=
  (∃ U ∈ 𝓝 z, InjOn f U) ∧ map f (𝓝 z) = 𝓝 (f z)

theorem inverse_of_kernel {f : E → E} {x : E} (h : ContDiff ℂ 1 f)
    (hk : ∀ v, fderiv ℂ f x v=0 → v=0) : IsLocal f x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let L := fderiv ℂ f x
  have h₁ : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr hk
  have h₂ : LinearMap.range L.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp h₁))
  let A : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective L h₁ h₂
  have hf : HasStrictFDerivAt f (A : E →L[ℂ] E) x := h.contDiffAt.hasStrictFDerivAt le_rfl
  let e := hf.toPartialHomeomorph f
  exact ⟨⟨e.source,e.open_source.mem_nhds hf.mem_toPartialHomeomorph_source,e.injOn⟩,
    hf.map_nhds_eq_of_equiv⟩

omit [FiniteDimensional ℂ E] in
lemma partial_deriv {G : E × V → V} (h : ContDiff ℂ 1 G) (p : E) (x v : V) :
    fderiv ℂ (fun y => G (p,y)) x v=fderiv ℂ G (p,x) (0,v) := by
  have he := ((h.differentiable le_rfl (p,x)).hasFDerivAt.comp x
    (hasFDerivAt_prod_mk_right (𝕜:=ℂ) p x)).fderiv
  exact DFunLike.congr_fun he v

lemma local_root [FiniteDimensional ℂ V] {G : E × V → V} {p : E} {x : V} (h : ContDiff ℂ 1 G)
    (hs : Simple (fun y => G (p,y)) x) : IsLocal (extend G) (p,x) := by
  apply inverse_of_kernel (contDiff_fst.prod h)
  rintro ⟨a,v⟩ hv
  have L := (hasFDerivAt_fst.prod (h.differentiable le_rfl (p,x)).hasFDerivAt).fderiv
  rw [L] at hv
  change (a,fderiv ℂ G (p,x) (a,v))=0 at hv
  have ha : a=0 := congrArg Prod.fst hv
  subst a
  have eq : fderiv ℂ G (p,x) (0,v)=0 := congrArg Prod.snd hv
  rw [← partial_deriv h] at eq
  rw [hs v eq];rfl

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedSpace ℂ V] in
lemma local_exists {G : E × V → V} {p : E} {x : V} (h : IsLocal (extend G) (p,x))
    (he : G (p,x)=0) {W : Set V} (hw : W ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 p, ∃ y ∈ W, G (q,y)=0 := by
  have he' : extend G (p,x)=(p,0) := Prod.ext rfl he
  have hW : (extend G) '' (Prod.snd ⁻¹' W) ∈ 𝓝 (p,(0:V)) := by
    rw [← he',← h.2]
    exact image_mem_map (continuousAt_snd.preimage_mem_nhds hw)
  have ht : Tendsto (fun q : E => (q,(0:V))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prod_mk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (eventually_mem_set.mpr hW)] with q hq
  obtain ⟨⟨a,y⟩,hy,eq⟩ := hq
  have ea : a=q := congrArg Prod.fst eq
  subst a
  exact ⟨y,hy,congrArg Prod.snd eq⟩

end

lemma regular_simple {F : Family} {p : Params} (h : ContDiff ℂ 2 F)
    (hr : Regular F p) {t : ℝ} {x : V} (he : val F p t x=0) : Simple (val F p t) x := by
  have hf := h.of_le (show (1:ℕ∞) ≤ 2 by norm_num)
  have hs := ((hf.differentiable le_rfl (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prod_mk_right (𝕜:=ℂ) (t:ℂ) x))
  have ha : HasFDerivAt (affine p) (op p.1) x := (op p.1).hasFDerivAt.add_const p.2
  intro v hv
  have eq := (hs.sub ha).fderiv
  change fderiv ℂ (fun y => (F ∘ Prod.mk (t:ℂ)) y - affine p y) x v = 0 at hv
  rw [eq] at hv
  exact hr t x he v (sub_eq_zero.mp hv)

#print axioms local_root
end Plummer.Continuation
