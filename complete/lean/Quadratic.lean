import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Pair arithmetic modulo a quadratic. Multiplication and reduction
are scaled by the leading coefficient, so the resultant identity
does not require division or a nonzero leading coefficient. -/
noncomputable section
namespace Plummer.Elimination
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

abbrev Line (R : Type*) := R × R

structure Quad (R : Type*) where
  a : R
  b : R
  c : R

namespace Quad
variable {R : Type*} [CommRing R] (p : Quad R)

def eval (x : R) := p.a*x^2+p.b*x+p.c
def ev (u : Line R) (x : R) := u.1+u.2*x
def red (q : Quad R) (s : R) : Line R :=
  (s*(p.a*q.c-p.c*q.a),s*(p.a*q.b-p.b*q.a))
def mul (u v : Line R) : Line R :=
  (p.a*u.1*v.1-p.c*u.2*v.2,p.a*(u.1*v.2+u.2*v.1)-p.b*u.2*v.2)
def N (u : Line R) := p.a*u.1^2-p.b*u.1*u.2+p.c*u.2^2
def cube (u : Line R) : Line R := p.mul (p.mul u u) u
def combine (u v : Line R) : Line R :=
  let y := p.mul (p.mul (0,1) (0,1)) (p.cube u)
  let z := p.cube v
  (y.1-p.a^2*z.1,y.2-p.a^2*z.2)

lemma ev_mul (u v : Line R) {x : R} (h : p.eval x=0) :
    ev (p.mul u v) x=p.a*ev u x*ev v x := by
  dsimp only [ev,mul]
  unfold eval at h
  linear_combination -u.2*v.2*h

lemma ev_red (q : Quad R) (s : R) {x : R} (h : p.eval x=0) :
    ev (p.red q s) x=p.a*s*q.eval x := by
  dsimp only [ev,red,eval]
  unfold eval at h
  linear_combination -q.a*s*h

lemma ev_cube (u : Line R) {x : R} (h : p.eval x=0) :
    ev (p.cube u) x=p.a^2*(ev u x)^3 := by
  rw [cube,p.ev_mul _ _ h,p.ev_mul _ _ h];ring

lemma ev_combine (u v : Line R) {x : R} (h : p.eval x=0) :
    ev (p.combine u v) x=p.a^4*(x^2*(ev u x)^3-(ev v x)^3) := by
  have eq : ev (p.combine u v) x =
      ev (p.mul (p.mul (0,1) (0,1)) (p.cube u)) x - p.a^2*ev (p.cube v) x := by
    dsimp only [ev,combine];ring
  rw [eq,p.ev_mul _ _ h,p.ev_mul _ _ h,p.ev_cube u h,p.ev_cube v h]
  simp only [ev,zero_add,one_mul];ring

lemma vanish (u : Line R) {x : R} (h : p.eval x=0) (he : ev u x=0) : p.N u=0 := by
  unfold ev at he
  unfold eval at h
  rw [N,eq_neg_of_add_eq_zero_left he]
  linear_combination u.2^2*h

lemma N_mul (u v : Line R) : p.N (p.mul u v) = p.a*p.N u*p.N v := by
  dsimp only [N,mul];ring

lemma combine_zero (u : Line R) :
    p.combine u (0,0) = p.mul (p.mul (0,1) (0,1)) (p.cube u) := by
  simp [combine,cube,mul]

lemma eliminate (q r : Quad R) (s t : R) {y : R} (h : p.eval (y^3)=0)
    (he : y^2*(s*q.eval (y^3))=t*r.eval (y^3)) :
    p.N (p.combine (p.red q s) (p.red r t))=0 := by
  apply p.vanish _ h
  rw [p.ev_combine _ _ h,p.ev_red _ _ h,p.ev_red _ _ h]
  have e := congrArg (fun z : R => z^3) he
  dsimp only at e
  linear_combination p.a^7*e

end Quad
end Plummer.Elimination
