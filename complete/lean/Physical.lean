import Forces

/-! Boundary-to-uniqueness for the original force equation at any
later softening radius. No a priori localization of the candidates is used. -/
noncomputable section
open Real
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Fits (d : Triangle) (p q r : E) : Prop :=
  ‖q-r‖^2=d.a ∧ ‖r-p‖^2=d.b ∧ ‖p-q‖^2=d.c

def eqAt (d : Triangle) (H : ℝ) (p q r x : E) :=
  balanced H (power32 d.m) (power32 d.n) (power32 d.o) p q r x

variable {d : Triangle} {H : ℝ} {p q r x y : E}

omit [InnerProductSpace ℝ E] in
lemma Fits.cycle (h : d.Fits p q r) : d.cycle.Fits q r p := ⟨h.2.1,h.2.2,h.1⟩

lemma eqAt.cycle (h : d.eqAt H p q r x) : d.cycle.eqAt H q r p x := by
  dsimp only [eqAt,balanced,Triangle.cycle] at *
  rw [add_comm _ (factor H (power32 d.m) (x-p) • (x-p)),← add_assoc]
  exact h

lemma diam_pos (d : Triangle) : 0 < d.diam := d.ap.trans_le (le_max_left _ _)

lemma cycle_diam (d : Triangle) : d.cycle.diam=d.diam := by
  simp only [Triangle.cycle,diam,max_assoc,max_comm,max_left_comm]

lemma first_unique (g : d.Fits p q r) (hh : d.H ≤ H)
    (h : test d.H d.diam d.m d.n d.o) (ex : d.eqAt H p q r x)
    (ey : d.eqAt H p q r y) : x=y := by
  have hp := d.hp.trans_le hh
  have mp := power_pos d.mp
  have np := div_pos (power_pos d.np) mp
  have op := div_pos (power_pos d.op) mp
  let D := √(d.diam/H)
  have hD := div_pos d.diam_pos hp
  have hsq : D^2=d.diam/H := sq_sqrt hD.le
  have dp : 0 < D := sqrt_pos_of_pos hD
  have bound (v : E) (hv : ‖v‖^2 ≤ d.diam) : ‖(√H)⁻¹ • v‖ ≤ D := by
    have he : ‖(√H)⁻¹ • v‖^2 ≤ D^2 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (sqrt_pos_of_pos hp)).le,
        mul_pow,inv_pow,sq_sqrt hp.le,hsq,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hv hp.le
    nlinarith only [he,dp]
  have a := bound (q-p) (by rw [norm_sub_rev,g.2.2];exact le_max_of_le_right (le_max_right _ _))
  have b := bound (r-p) (by rw [g.2.1];exact le_max_of_le_right (le_max_left _ _))
  have e₁ := rescale_balance hp mp ex
  have e₂ := rescale_balance hp mp ey
  have hEq : (√H)⁻¹ • (x-p) = (√H)⁻¹ • (y-p) := by
    apply dominant np.le op.le _ _ (linear_ball np.le op.le a b e₁)
        (linear_ball np.le op.le a b e₂) e₁ e₂
    · rw [← add_div];exact h.1
    · rw [← add_div,hsq,← mul_div_assoc]
      exact (div_lt_iff hp).mpr (h.2.trans_le (mul_le_mul_of_nonneg_left hh (by norm_num)))
  exact sub_left_inj.mp ((smul_right_injective E (inv_pos.mpr (sqrt_pos_of_pos hp)).ne') hEq)

theorem unique (g : d.Fits p q r) (hh : d.H ≤ H) (h : d.strong)
    (ex : d.eqAt H p q r x) (ey : d.eqAt H p q r y) : x=y := by
  rcases h with h|h|h
  · exact first_unique g hh h ex ey
  · apply first_unique g.cycle hh _ ex.cycle ey.cycle
    rw [cycle_diam];exact h
  · apply first_unique g.cycle.cycle hh _ ex.cycle.cycle ey.cycle.cycle
    rw [cycle_diam,cycle_diam];exact h

/-- A zero on any sector face at d.H implies uniqueness in the
original space for every H ≥ d.H, with no point rescaling assumptions. -/
theorem Root.unique_later (s : Root d)
    (face : ‖s.s‖=2*s.s.re ∨ ‖s.t‖=2*s.t.re ∨ ‖s.u‖=2*s.u.re)
    (g : d.Fits p q r) (hh : d.H ≤ H)
    (ex : d.eqAt H p q r x) (ey : d.eqAt H p q r y) : x=y :=
  unique g hh (s.boundary face).2 ex ey

#print axioms Root.unique_later
end Plummer.Triangle
