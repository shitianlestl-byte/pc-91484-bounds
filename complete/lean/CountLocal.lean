import ImplicitRoots

/-! Counting distinct zeros on a compact set. For a smooth family the
condition of having at least n distinct zeros is open at a regular
fiber without boundary zeros, and closed at any regular fiber. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Plummer.Continuation
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open Metric

variable {V : Type*} [NormedAddCommGroup V]

def Many (n : ℕ) (K : Set V) (f : V → V) : Prop :=
  ∃ w : Fin n → V, Function.Injective w ∧ (∀ i, w i ∈ K) ∧ ∀ i, f (w i) = 0
def Inward (K : Set V) (f : V → V) : Prop := ∀ x ∈ K, f x = 0 → K ∈ 𝓝 x

variable {n : ℕ} {K : Set V}

lemma nearby_injective {w : Fin n → V} (h : Function.Injective w) :
    ∀ᶠ z in 𝓝 w, Function.Injective z := by
  have he : ∀ᶠ z in 𝓝 w, ∀ i j, i ≠ j → z i ≠ z j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h' : i=j
    · exact Eventually.of_forall (fun _ hij => False.elim (hij h'))
    have hc : Continuous (fun z : Fin n → V => z i-z j) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (x:=w)
      (sub_ne_zero.mpr (h.ne h'))] with z hz
    exact fun _ => sub_ne_zero.mp hz
  filter_upwards [he] with z hz
  exact fun i j hij => by_contra fun h' => hz i j h' hij

lemma persist_many {X : Type*} [TopologicalSpace X] {G : X → V → V} {p : X}
    (hi : Inward K (G p)) (hm : Many n K (G p))
    (h : ∀ x ∈ K, G p x=0 → ∀ W ∈ 𝓝 x, ∀ᶠ q in 𝓝 p, ∃ y ∈ W, G q y=0) :
    ∀ᶠ q in 𝓝 p, Many n K (G q) := by
  obtain ⟨w,inj,hw,he⟩ := hm
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (nearby_injective inj)
  have he' : ∀ᶠ q in 𝓝 p, ∀ i, ∃ y ∈ (ball (w i) δ ∩ K), G q y=0 := by
    apply eventually_all.mpr
    exact fun i => h _ (hw i) (he i) _ (inter_mem (ball_mem_nhds _ hδ) (hi _ (hw i) (he i)))
  filter_upwards [he'] with q hq
  choose z hz hval using hq
  exact ⟨z,hs ((dist_pi_lt_iff hδ).mpr (fun i => (hz i).1)),fun i => (hz i).2,hval⟩

variable [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : E × V → V} {p : E}

lemma open_count (h : ContDiff ℂ 1 G)
    (hr : ∀ x ∈ K, G (p,x)=0 → Simple (fun y => G (p,y)) x)
    (hi : Inward K (fun y => G (p,y))) (hm : Many n K (fun y => G (p,y))) :
    ∀ᶠ q in 𝓝 p, Many n K (fun y => G (q,y)) :=
  persist_many (G:=fun q y => G (q,y)) hi hm fun x hx he _ hw =>
    local_exists (local_root h (hr x hx he)) he hw

lemma closed_count (h : ContDiff ℂ 1 G) (hk : IsCompact K)
    (hr : ∀ x ∈ K, G (p,x)=0 → Simple (fun y => G (p,y)) x)
    (hm : ¬ Many n K (fun y => G (p,y))) :
    ∀ᶠ q in 𝓝 p, ¬Many n K (fun y => G (q,y)) := by
  let Z := {w : Fin n → V | ∀ i, w i ∈ K}
  have hc : IsCompact Z := isCompact_pi_infinite (fun _ => hk)
  have hn : ∀ᶠ q in 𝓝 p, ∀ w ∈ Z, ¬(Function.Injective w ∧ ∀ i, G (q,w i)=0) := by
    apply hc.eventually_forall_of_forall_eventually
    intro w hw
    by_cases he : ∀ i, G (p,w i)=0
    · have h' : ¬Function.Injective w := fun hi => hm ⟨w,hi,hw,he⟩
      unfold Function.Injective at h'
      push_neg at h'
      obtain ⟨i,j,eq,ne⟩ := h'
      obtain ⟨U,hU,hg⟩ := (local_root h (hr _ (hw i) (he i))).1
      have ht (k : Fin n) : Continuous (fun z : E × (Fin n → V) => (z.1,z.2 k)) := by fun_prop
      have hU' : U ∈ 𝓝 (p,w j) := by rw [← eq];exact hU
      have a : ∀ᶠ z : E × (Fin n → V) in 𝓝 (p,w), (z.1,z.2 i) ∈ U :=
        (ht i).continuousAt.preimage_mem_nhds hU
      have b : ∀ᶠ z : E × (Fin n → V) in 𝓝 (p,w), (z.1,z.2 j) ∈ U :=
        (ht j).continuousAt.preimage_mem_nhds hU'
      filter_upwards [a,b] with z za zb
      rintro ⟨inj,ez⟩
      have hh : (z.1,z.2 i)=(z.1,z.2 j) := hg za zb
        (Prod.ext rfl ((ez i).trans (ez j).symm))
      exact ne (inj (congrArg Prod.snd hh))
    · push_neg at he
      obtain ⟨i,hi⟩ := he
      have ht : Continuous (fun z : E × (Fin n → V) => G (z.1,z.2 i)) :=
        h.continuous.comp (by fun_prop : Continuous (fun z : E × (Fin n → V) => (z.1,z.2 i)))
      filter_upwards [ht.continuousAt.eventually_ne (x:=(p,w)) hi] with z hz
      exact fun hz' => hz (hz'.2 i)
  filter_upwards [hn] with q hq
  rintro ⟨w,hinj,hw,he⟩
  exact hq w hw ⟨hinj,he⟩

#print axioms closed_count
end Plummer.Continuation
