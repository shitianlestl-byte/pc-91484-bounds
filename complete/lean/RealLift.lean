import Barycentric

/-! The direction of the correspondence used in the upper bound.
Any eight distinct real equilibria give eight distinct complex triples
in the open product of sectors. -/
noncomputable section
open Real
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : Triangle} {p q r x : E}

def coords (z : Root d) : Compact.Triple := (z.s,z.t,z.u)
def realize (p q r : E) (s : Compact.Triple) : E :=
  (s.1^3).re • p + (s.2.1^3).re • q + (s.2.2^3).re • r

def interior (s : Compact.Triple) : Prop :=
  ‖s.1‖ < 2*s.1.re ∧ ‖s.2.1‖ < 2*s.2.1.re ∧ ‖s.2.2‖ < 2*s.2.2.re
def sectorRoots (d : Triangle) (s : Compact.Triple) : Prop :=
  interior s ∧ ∃ z : Root d, coords z=s

lemma open_coord {s : ℝ} (h : 0 < s) : ‖(s:ℂ)‖ < 2*(s:ℂ).re := by
  rw [Complex.norm_eq_abs,Complex.abs_of_nonneg h.le,Complex.ofReal_re]
  linarith

lemma coord_eq {u v w m k : ℝ} (g : d.Fits p q r)
    (hs : u^3+v^3+w^3=1) (hx : x=u^3 • p+v^3 • q+w^3 • r)
    (he : u^2*(d.H+‖x-p‖^2)=m*k) :
    (u:ℂ)^2 * R d.H d.a d.b d.c ((v:ℂ)^3) ((w:ℂ)^3)=(m:ℂ)*k := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,
    real_R g.1 g.2.1 g.2.2 hs hx,← Complex.ofReal_mul,← Complex.ofReal_mul,he]

theorem lift_point (g : d.Fits p q r) (ex : d.eqAt d.H p q r x) :
    ∃ s, d.sectorRoots s ∧ x=realize p q r s := by
  let f := factor d.H (power32 d.m) (x-p)
  let j := factor d.H (power32 d.n) (x-q)
  let k := factor d.H (power32 d.o) (x-r)
  have fp : 0 < f := factor_pos d.hp (power_pos d.mp) _
  have jp : 0 < j := factor_pos d.hp (power_pos d.np) _
  have kp : 0 < k := factor_pos d.hp (power_pos d.op) _
  obtain ⟨T,ht,he⟩ := positive_cube (show 0 < f+j+k by positivity)
  have hp := d.hp
  obtain ⟨u,hu,eu,fu⟩ := weight_coord d.mp (show 0 < d.H+‖x-p‖^2 by positivity) ht
  obtain ⟨v,hv,ev,fv⟩ := weight_coord d.np (show 0 < d.H+‖x-q‖^2 by positivity) ht
  obtain ⟨w,hw,ew,fw⟩ := weight_coord d.op (show 0 < d.H+‖x-r‖^2 by positivity) ht
  obtain ⟨hs,hx⟩ := bary_sum (pow_pos ht 3) eu ev ew he.symm
    (show f • (x-p) + j • (x-q) + k • (x-r)=0 from ex)
  have hx₂ : x=v^3 • q + w^3 • r + u^3 • p := by rw [hx];module
  have hx₃ : x=w^3 • r + u^3 • p + v^3 • q := by rw [hx];module
  let z : Root d :=
    { s:=u, t:=v, u:=w, K:=((1/T^2:ℝ):ℂ),
      ss:=positive_sector hu, st:=positive_sector hv, su:=positive_sector hw,
      sum:=by exact_mod_cast hs,
      e₁:=coord_eq g hs hx fu,
      e₂:=coord_eq g.cycle (by linear_combination hs) hx₂ fv,
      e₃:=coord_eq g.cycle.cycle (by linear_combination hs) hx₃ fw }
  refine ⟨coords z,⟨⟨open_coord hu,open_coord hv,open_coord hw⟩,⟨z,rfl⟩⟩,?_⟩
  simpa only [realize,coords,z,← Complex.ofReal_pow,Complex.ofReal_re] using hx

def AtMostSeven {X : Type*} (P : X → Prop) :=
  ∀ f : Fin 8 → X, (∀ i, P (f i)) → ¬Function.Injective f

theorem physical_count (g : d.Fits p q r) (h : AtMostSeven d.sectorRoots) :
    AtMostSeven (d.eqAt d.H p q r) := by
  intro f hf hi
  choose s hs he using fun i => lift_point g (hf i)
  apply h s hs
  intro i j hij
  exact hi (by rw [he i,he j,hij])

#print axioms lift_point
#print axioms physical_count
end Plummer.Triangle
