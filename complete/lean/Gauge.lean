import System

/-! A uniformly valid real frame for compact families of intrinsic
data, including families with the first two mass parameters vanishing. -/
noncomputable section
open Set Filter Topology
open Plummer.Continuation
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open Real
lemma gauge_eq {a b c x y z H u v w : ℂ} (ha : a=y^2+z^2)
    (hb : b=x^2) (hc : c=(x-y)^2+z^2) (ht : u+v+w=1) :
    quad H a b c v w = (x*u+y*v-x)^2+(z*v)^2+H ∧
    quad H b c a w u = (x*u+y*v-y)^2+(z*v-z)^2+H ∧
    quad H c a b u v = (x*u+y*v)^2+(z*v)^2+H := by
  rw [ha,hb,hc,show w=1-u-v by linear_combination ht]
  unfold quad
  constructor
  · ring
  constructor <;> ring

lemma to_gauge {a b c x y z H m n o : ℝ} {s : V}
    (ha : a=y^2+z^2) (hb : b=x^2) (hc : c=(x-y)^2+z^2) (ho : 0 < o)
    (he : system H a b c m n o s=0) :
    Compact.U s=1 ∧
    s.1^2*(((x:ℂ)*s.1^3+y*s.2.1^3-x)^2+((z:ℂ)*s.2.1^3)^2+H) =
      ((m/o:ℝ):ℂ)*s.2.2^2*(((x:ℂ)*s.1^3+y*s.2.1^3)^2+((z:ℂ)*s.2.1^3)^2+H) ∧
    s.2.1^2*(((x:ℂ)*s.1^3+y*s.2.1^3-y)^2+((z:ℂ)*s.2.1^3-z)^2+H) =
      ((n/o:ℝ):ℂ)*s.2.2^2*(((x:ℂ)*s.1^3+y*s.2.1^3)^2+((z:ℂ)*s.2.1^3)^2+H) := by
  obtain ⟨hs,e₁,e₂⟩ := (system_iff _ _ _ _ _ _ _ _).mp he
  obtain ⟨h₁,h₂,h₃⟩ := gauge_eq (H:=(H:ℂ)) (x:=(x:ℂ)) (y:=(y:ℂ)) (z:=(z:ℂ))
    (a:=(a:ℂ)) (b:=(b:ℂ)) (c:=(c:ℂ))
    (u:=s.1^3) (v:=s.2.1^3) (w:=s.2.2^3)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) hs
  refine ⟨hs,?_,?_⟩
  · rw [← h₁,← h₃,Complex.ofReal_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      eq_div_iff (Complex.ofReal_ne_zero.mpr ho.ne')]
    linear_combination e₁
  · rw [← h₂,← h₃,Complex.ofReal_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      eq_div_iff (Complex.ofReal_ne_zero.mpr ho.ne')]
    linear_combination e₂

structure Data (X : Type*) [TopologicalSpace X] where
  H : X → ℝ
  a : X → ℝ
  b : X → ℝ
  c : X → ℝ
  m : X → ℝ
  n : X → ℝ
  o : X → ℝ
  ch : Continuous H
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  cm : Continuous m
  cn : Continuous n
  co : Continuous o
  bp : ∀ x, 0 < b x
  mp : ∀ x, 0 ≤ m x
  np : ∀ x, 0 ≤ n x
  op : ∀ x, 0 < o x
  area : ∀ x, 0 < 4*a x*b x-(a x+b x-c x)^2

namespace Data
variable {X : Type*} [TopologicalSpace X] (D : Data X)
def x (p : X) := √(D.b p)
def y (p : X) := (D.a p+D.b p-D.c p)/(2*D.x p)
def z (p : X) := √(D.a p-D.y p^2)
lemma xp (p : X) : 0 < D.x p := sqrt_pos_of_pos (D.bp p)
lemma xs (p : X) : D.b p=D.x p^2 := (sq_sqrt (D.bp p).le).symm
lemma xy (p : X) : 2*D.x p*D.y p=D.a p+D.b p-D.c p :=
  mul_div_cancel₀ _ (mul_pos (by norm_num) (D.xp p)).ne'
lemma valid (p : X) : 0 < D.a p-D.y p^2 := by
  have e := D.area p
  rw [← D.xy p,D.xs p] at e
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*D.x p^2 by positivity)
  linarith only [e]
lemma za (p : X) : D.a p=D.y p^2+D.z p^2 := by
  rw [z,sq_sqrt (D.valid p).le];ring
lemma zc (p : X) : D.c p=(D.x p-D.y p)^2+D.z p^2 := by
  linarith only [D.xs p,D.za p,D.xy p]
lemma cx : Continuous D.x := D.cb.sqrt
lemma cy : Continuous D.y := ((D.ca.add D.cb).sub D.cc).div (continuous_const.mul D.cx)
  (fun p => (mul_pos (by norm_num) (D.xp p)).ne')

def realize : Compact.Family X where
  a := D.x
  b := D.y
  c := D.z
  H := D.H
  m := fun p => D.m p/D.o p
  n := fun p => D.n p/D.o p
  acont := D.cx
  bcont := D.cy
  ccont := (D.ca.sub (D.cy.pow 2)).sqrt
  hcont := D.ch
  mcont := D.cm.div D.co (fun p => (D.op p).ne')
  ncont := D.cn.div D.co (fun p => (D.op p).ne')
  apos := D.xp
  cpos := fun p => sqrt_pos_of_pos (D.valid p)
  mnonneg := fun p => div_nonneg (D.mp p) (D.op p).le
  nnonneg := fun p => div_nonneg (D.np p) (D.op p).le

def poly (p : X) : V → V := system (D.H p) (D.a p) (D.b p) (D.c p) (D.m p) (D.n p) (D.o p)

theorem bounded [CompactSpace X] :
    ∃ B : ℝ, ∀ p : X, ∀ s : V, sector s → D.poly p s=0 → ‖s‖ < B := by
  obtain ⟨B,hB⟩ := D.realize.uniform_bound
  refine ⟨B+1,?_⟩
  intro p s hs he
  obtain ⟨hu,h1,h2⟩ := to_gauge (D.za p) (D.xs p) (D.zc p) (D.op p) he
  exact lt_of_le_of_lt (hB p s ⟨hu,hs.1,hs.2.1,hs.2.2,h1,h2⟩) (by linarith)

#print axioms bounded
end Data
end Plummer.Triangle
