import SeedPerturb

/-! Uniform count at small positive ε on a prescribed compact cap. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation Plummer.Triangle Real

def piece (L : ℝ) := {y : ℂ | ‖y‖ ≤ √L ∧ inSector y}
def box (B L : ℝ) := cap B ×ˢ (piece L ×ˢ piece L)

lemma piece_compact (L : ℝ) : IsCompact (piece L) := by
  have hc : IsClosed {z : ℂ | inSector z} := Compact.sector_closed continuous_id
  have h : piece L=Metric.closedBall (0:ℂ) (√L) ∩ {z | inSector z} := by
    ext z;simp [piece,Metric.mem_closedBall]
  rw [h];exact (isCompact_closedBall _ _).inter_right hc

lemma box_compact (B L : ℝ) : IsCompact (box B L) :=
  (cap_compact B).prod ((piece_compact L).prod (piece_compact L))

lemma in_piece {e L : ℝ} {s r k : ℂ} (hp : 0 < e) (hs : inSector s)
    (hk : k≠0) (he : s^2*r=(e:ℂ)^2*k) (hb : ‖r‖/‖k‖<L) :
    ((e:ℂ)/s) ∈ piece L ∧ s*((e:ℂ)/s)=e ∧ r=((e:ℂ)/s)^2*k := by
  have hn : s ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide),zero_mul] at he
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')) hk he.symm
  have hq : r=((e:ℂ)/s)^2*k := by
    rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 hn),mul_comm]
    exact he
  refine ⟨⟨?_,?_⟩,mul_div_cancel₀ _ hn,hq⟩
  · rw [hq,norm_mul,norm_pow,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hk)] at hb
    exact Real.le_sqrt_of_sq_le hb.le
  · rw [inSector,div_eq_mul_inv (e:ℂ) s,Complex.arg_real_mul _ hp,← abs_le,Complex.abs_arg_inv]
    exact abs_le.mpr hs

theorem small_count (B : ℝ) :
    ∀ᶠ p in 𝓝 (0:Par), ∀ e : ℝ, p.1=(e:ℂ) → 0 < e → ¬Many 8 (cap B) (residual p) := by
  obtain ⟨L,_,hL⟩ := ratios_bounded B
  have hs : ∀ w ∈ box B L, good w :=
    fun _ hw => ⟨hw.1.2,hw.2.1.2,hw.2.2.2⟩
  filter_upwards [hL,no_eight_near (box_compact B L) hs] with p hp hn
  rintro e he hep ⟨f,inj,hf,hz⟩
  let w (i : Fin 8) : W := (f i,p.1/(f i).1,p.1/(f i).2.1)
  have each (i : Fin 8) : w i ∈ box B L ∧ lift (p,w i)=0 := by
    obtain ⟨hl,hr,hb⟩ := hp _ (hf i) (hz i)
    obtain ⟨h0,h1,h2⟩ := records (hz i)
    have b1 : ‖R1 (f i)‖/‖den₁ p.2 (f i)‖ < L :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hb
    have b2 : ‖R2 (f i)‖/‖den₂ p.2 (f i)‖ < L :=
      lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hb
    rw [he] at h1 h2
    obtain ⟨a,b,c⟩ := in_piece hep (hf i).2.1 hl h1 b1
    obtain ⟨d,g,j⟩ := in_piece hep (hf i).2.2.1 hr h2 b2
    refine ⟨⟨hf i,by dsimp only [w];rw [he];exact ⟨a,d⟩⟩,?_⟩
    change lift (p,w i)=(((0:ℂ),0,0),(0:ℂ),(0:ℂ))
    dsimp only [lift,w]
    rw [h0,he]
    exact Prod.ext (Prod.ext rfl (Prod.ext (sub_eq_zero.mpr c) (sub_eq_zero.mpr j)))
      (Prod.ext (sub_eq_zero.mpr b) (sub_eq_zero.mpr g))
  exact hn ⟨w,fun _ _ h => inj (congrArg Prod.fst h),fun i => (each i).1,fun i => (each i).2⟩

#print axioms small_count
end Plummer.Seed
