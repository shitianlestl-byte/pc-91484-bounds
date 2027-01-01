import Gauge

/-! Straight arcs in squared sides and mass parameters. The zero count
is transported only on arcs without roots on sector faces. -/
noncomputable section
open Set Filter Topology
open Plummer.Continuation
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def lin (x y t : ℝ) := (1-t)*x+t*y
def line (x y : ℝ) (t : ℂ) := (1-t)*x+t*y
lemma lin_pos {x y t : ℝ} (ht : t ∈ I) (hx : 0 < x) (hy : 0 < y) : 0 < lin x y t := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h];simpa [lin] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)
lemma lin_le {x y t : ℝ} (ht : t ∈ I) (h : x ≤ y) : x ≤ lin x y t := by
  unfold lin;linarith only [mul_nonneg ht.1 (sub_nonneg.mpr h)]
lemma lin_same (x t : ℝ) : lin x x t=x := by unfold lin;ring
lemma line_eq (x y t : ℝ) : line x y (t:ℂ) = (lin x y t:ℂ) := by unfold line lin;push_cast;rfl

def Admissible (d e : Triangle) := ∀ t ∈ I,
  0 < 4*lin d.a e.a t*lin d.b e.b t-(lin d.a e.a t+lin d.b e.b t-lin d.c e.c t)^2

variable {d e : Triangle}

def mix (h : Admissible d e) (t : I) : Triangle :=
  ⟨lin d.H e.H t,lin d.a e.a t,lin d.b e.b t,lin d.c e.c t,
   lin d.m e.m t,lin d.n e.n t,lin d.o e.o t,lin_pos t.2 d.hp e.hp,lin_pos t.2 d.ap e.ap,
   lin_pos t.2 d.bp e.bp,lin_pos t.2 d.cp e.cp,lin_pos t.2 d.mp e.mp,
   lin_pos t.2 d.np e.np,lin_pos t.2 d.op e.op,h _ t.2⟩

def segment (h : Admissible d e) : Data I where
  H t := (mix h t).H
  a t := (mix h t).a
  b t := (mix h t).b
  c t := (mix h t).c
  m t := (mix h t).m
  n t := (mix h t).n
  o t := (mix h t).o
  ch := by dsimp only [mix,lin];fun_prop
  ca := by dsimp only [mix,lin];fun_prop
  cb := by dsimp only [mix,lin];fun_prop
  cc := by dsimp only [mix,lin];fun_prop
  cm := by dsimp only [mix,lin];fun_prop
  cn := by dsimp only [mix,lin];fun_prop
  co := by dsimp only [mix,lin];fun_prop
  bp t := (mix h t).bp
  mp t := (mix h t).mp.le
  np t := (mix h t).np.le
  op t := (mix h t).op
  area t := (mix h t).area

def arc (d e : Triangle) (z : ℂ × V) : V :=
  system (line d.H e.H z.1) (line d.a e.a z.1) (line d.b e.b z.1)
    (line d.c e.c z.1) (line d.m e.m z.1) (line d.n e.n z.1) (line d.o e.o z.1) z.2

lemma arc_smooth (d e : Triangle) : ContDiff ℂ 2 (arc d e) := by
  unfold arc system quad line
  dsimp only
  fun_prop

lemma arc_eq (h : Admissible d e) (t : I) : slice (arc d e) t = (mix h t).sys := by
  funext z
  simp only [slice,arc,line_eq,mix,sys]

lemma arc_zero (d e : Triangle) : slice (arc d e) 0=d.sys := by
  funext z;simp [slice,arc,sys,line]
lemma arc_one (d e : Triangle) : slice (arc d e) 1=e.sys := by
  funext z;simp [slice,arc,sys,line]
lemma sys_smooth (d : Triangle) : ContDiff ℂ 2 d.sys := by
  rw [← arc_zero d d];exact slice_smooth (arc_smooth _ _) _

def Controlled (d : Triangle) :=
  ∀ᶠ B in atTop, BoundedAt B d ∧ Stops 8 (cap B) d.sys

lemma control_across (h : Admissible d e) (hi : ∀ t, Safe (mix h t))
    (he : Controlled e) : Controlled d := by
  obtain ⟨C,hC⟩ := (segment h).bounded
  filter_upwards [he,eventually_ge_atTop C] with B hB hb
  have hd (t : I) : BoundedAt B (mix h t) :=
    fun z hs hz => (hC t z hs hz).trans_le hb
  have hc : Clear (cap B) (arc d e) := by
    intro t ht
    rw [arc_eq h ⟨t,ht⟩]
    exact inward (hi _) (hd _)
  have bh : BoundedAt B d := by
    intro z hs hz
    apply hd ⟨0,zeroI⟩ z hs
    rw [← arc_eq,arc_zero];exact hz
  have he' := hB.2
  rw [← arc_one d e] at he'
  have ht := transport (arc_smooth d e) (cap_compact B) hc 1 0 oneI zeroI he'
  rw [arc_zero] at ht
  exact ⟨bh,ht⟩

theorem count_of_control (h : Controlled d) (hs : d.Safe) : AtMostSeven d.sectorRoots := by
  obtain ⟨B,hB,hg⟩ := h.exists
  have hi := inward hs hB
  exact real_bound hB (finish d.sys_smooth hi (isolated hi) hg)

#print axioms control_across
#print axioms count_of_control
end Plummer.Triangle
