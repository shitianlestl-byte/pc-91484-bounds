import Segment

/-! Two arcs suffice. First move the squared sides linearly towards the
equilateral triangle of the same diameter. The diameter stays constant.
Then vary only equilateral data. The count may also be read backwards. -/
noncomputable section
open Set Filter Topology
open Plummer.Continuation
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def equi (d : Triangle) : Triangle :=
  ⟨d.H,d.diam,d.diam,d.diam,d.m,d.n,d.o,d.hp,d.diam_pos,d.diam_pos,d.diam_pos,
    d.mp,d.np,d.op,by nlinarith only [sq_pos_of_pos d.diam_pos]⟩

lemma equi_equal (d : Triangle) : d.equi.equalSides := ⟨rfl,rfl⟩

lemma area_interp (d : Triangle) : d.Admissible d.equi := by
  intro t ht
  dsimp only [equi,lin]
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have hp := d.diam_pos
  have hp' := add_pos (add_pos d.ap d.bp) d.cp
  have hq := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h1) h0) hp.le) hp'.le
  have hw := mul_nonneg (sq_nonneg (1-t)) d.area.le
  rcases h0.eq_or_lt with h|h
  · rw [← h];simpa using d.area
  · linarith only [hw,hq,mul_pos (sq_pos_of_pos h) (sq_pos_of_pos hp)]

lemma lin_max {t : ℝ} (ht : t ∈ I) (a b s : ℝ) :
    max (lin a s t) (lin b s t) = lin (max a b) s t := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right]
    exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)) le_rfl
  · rw [max_eq_left h,max_eq_left]
    exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)) le_rfl

lemma diam_constant (d : Triangle) (t : I) :
    (mix d.area_interp t).diam = d.diam := by
  change max (lin d.a d.diam t) (max (lin d.b d.diam t) (lin d.c d.diam t))=d.diam
  rw [lin_max t.2,lin_max t.2];exact lin_same _ _

lemma shape_control {d : Triangle} (h : ¬d.strong) (hh : Controlled d.equi) : Controlled d := by
  apply control_across d.area_interp _ hh
  intro t
  right
  unfold strong
  rw [diam_constant]
  dsimp only [mix,equi]
  simp only [lin_same]
  exact h

lemma equi_control {d e : Triangle} (hd : d.equalSides) (he : e.equalSides)
    (hh : Controlled e) : Controlled d := by
  have ha : Admissible d e := by
    intro t ht
    rw [← hd.2,← he.2,← hd.1,← he.1]
    nlinarith only [sq_pos_of_pos (lin_pos ht d.ap e.ap)]
  apply control_across ha _ hh
  intro t
  left
  dsimp only [equalSides,mix]
  rw [hd.1,he.1,hd.2,he.2]
  exact ⟨rfl,rfl⟩

theorem from_equilateral {e : Triangle} (he : e.equalSides) (hh : Controlled e)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : Triangle} {p q r : E} (g : d.Fits p q r) :
    AtMostSeven (d.eqAt d.H p q r) := by
  by_cases hs : d.strong
  · intro f hf inj
    have h := unique g le_rfl hs (hf 0) (hf 1)
    exact (show (0:Fin 8) ≠ 1 by decide) (inj h)
  · have h := shape_control hs (equi_control d.equi_equal he hh)
    exact physical_count g (count_of_control h (Or.inr hs))

#print axioms from_equilateral
end Plummer.Triangle
