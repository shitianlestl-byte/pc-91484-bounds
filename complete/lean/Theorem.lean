import SeedEntry
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The physical upper bound. All masses and the common positive
radius are explicit arguments. Noncollinearity is mathlib's affine
notion in the ambient real inner product space. -/
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q r : E} {h M N O : ℝ}

lemma gram_pos (g : ¬Collinear ℝ ({p,q,r} : Set E)) :
    0 < 4*‖q-r‖^2*‖r-p‖^2-(‖q-r‖^2+‖r-p‖^2-‖p-q‖^2)^2 := by
  have bp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne₁₃_of_not_collinear g)))
  let v := p-r
  let u := q-r
  let t := ⟪u,v⟫
  have vn : 0 < ‖v‖^2 := bp
  have nz : ‖v‖^2 • u - t • v ≠ 0 := by
    intro he
    have eu : u=(t/‖v‖^2) • v := by
      apply smul_right_injective E vn.ne'
      dsimp only
      rw [smul_smul,mul_div_cancel₀ _ vn.ne']
      exact sub_eq_zero.mp he
    apply g
    rw [collinear_iff_of_mem (show r ∈ ({p,q,r}:Set E) by simp)]
    refine ⟨v,?_⟩
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with h|h|h
    · exact ⟨1,by rw [vadd_eq_add,one_smul];simpa [v] using h⟩
    · refine ⟨t/‖v‖^2,?_⟩
      rw [vadd_eq_add,← eu];simpa [u] using h
    · exact ⟨0,by simpa [vadd_eq_add] using h⟩
  have hp := sq_pos_of_pos (norm_pos_iff.mpr nz)
  rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right] at hp
  have hq : ‖p-q‖^2=‖u‖^2-2*⟪u,v⟫+‖v‖^2 := by
    rw [← norm_sub_sq_real]
    dsimp only [u,v];rw [sub_sub_sub_cancel_right,norm_sub_rev]
  rw [hq,norm_sub_rev r p]
  change 0 < 4*‖u‖^2*‖v‖^2-(‖u‖^2+‖v‖^2-(‖u‖^2-2*⟪u,v⟫+‖v‖^2))^2
  dsimp only [t] at hp
  apply pos_of_mul_pos_right _ vn.le
  linarith only [hp]

lemma upper_balanced (g : ¬Collinear ℝ ({p,q,r} : Set E))
    (hp : 0 < h) (mp : 0 < M) (np : 0 < N) (op : 0 < O) :
    Triangle.AtMostSeven (balanced (h^2) M N O p q r) := by
  obtain ⟨m,hm,em⟩ := mass_onto mp
  obtain ⟨n,hn,en⟩ := mass_onto np
  obtain ⟨o,ho,eo⟩ := mass_onto op
  let d : Triangle := ⟨h^2,‖q-r‖^2,‖r-p‖^2,‖p-q‖^2,m,n,o,
    sq_pos_of_pos hp,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne₂₃_of_not_collinear g))),
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne₁₃_of_not_collinear g).symm)),
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne₁₂_of_not_collinear g))),
    hm,hn,ho,gram_pos g⟩
  obtain ⟨e,he,hc⟩ := Seed.initial
  rw [← em,← en,← eo]
  exact Triangle.from_equilateral he hc (show d.Fits p q r from ⟨rfl,rfl,rfl⟩)

def netForce (h M N O : ℝ) (p q r x : E) : E :=
  (M / (‖p-x‖^2+h^2)^(3/2:ℝ)) • (p-x) +
  (N / (‖q-x‖^2+h^2)^(3/2:ℝ)) • (q-x) +
  (O / (‖r-x‖^2+h^2)^(3/2:ℝ)) • (r-x)

def equilibria (h M N O : ℝ) (p q r : E) : Set E :=
  {x | netForce h M N O p q r x = 0}

lemma term_eq (hp : 0 < h) (M : ℝ) (p x : E) :
    (M / (‖p-x‖^2+h^2)^(3/2:ℝ)) • (p-x) = -(factor (h^2) M (x-p) • (x-p)) := by
  have hl : 0 < h^2+‖x-p‖^2 := by positivity
  rw [norm_sub_rev p x,add_comm _ (h^2),show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add hl,Real.rpow_one,← Real.sqrt_eq_rpow,factor,power32,← smul_neg,neg_sub]

lemma mem_equilibria (hp : 0 < h) (x : E) :
    x ∈ equilibria h M N O p q r ↔ balanced (h^2) M N O p q r x := by
  change netForce _ _ _ _ _ _ _ _ = 0 ↔ _
  rw [netForce,term_eq hp,term_eq hp,term_eq hp,← neg_add,← neg_add,neg_eq_zero]
  rfl

lemma finite_seven {X : Type*} [Nonempty X] {S : Set X}
    (h : Triangle.AtMostSeven (fun x => x ∈ S)) : S.encard ≤ 7 := by
  by_contra! hn
  have he : (univ : Set (Fin 8)).encard ≤ S.encard := by
    rw [← Finset.coe_univ,encard_coe_eq_coe_finsetCard,Finset.card_univ,Fintype.card_fin]
    have ht := (ENat.add_one_le_iff (m:=7) (by simp)).mpr hn
    norm_num at ht ⊢
    exact ht
  obtain ⟨f,hf,hj⟩ := finite_univ.exists_injOn_of_encard_le he
  exact h f (fun i => hf (mem_univ i)) (fun i j hij => hj (mem_univ i) (mem_univ j) hij)

/-- PC-91484. The extended cardinal counts distinct points and assigns
infinity to any infinite set. There is no nondegeneracy hypothesis. -/
theorem at_most_seven (g : ¬Collinear ℝ ({p,q,r} : Set E))
    (hp : 0 < h) (mp : 0 < M) (np : 0 < N) (op : 0 < O) :
    (equilibria h M N O p q r).encard ≤ 7 := by
  apply finite_seven
  intro f hf
  exact upper_balanced g hp mp np op f (fun i => (mem_equilibria hp _).mp (hf i))

#print axioms at_most_seven
end Plummer
