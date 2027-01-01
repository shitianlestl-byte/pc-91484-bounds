import Quadratic

/-! Project to z = s₃/s₁. The auxiliary variable y = s₂/s₁ occurs
in a quadratic in y³ and in a second equation with a factor y².
Cube the second equation and reduce it modulo the quadratic. -/
noncomputable section
namespace Plummer.Elimination
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

def Q1 (H a b c m o z : R) : Quad R :=
  ⟨o*(H+c)-m*z^2*(H+a),
    o*(2*H*(1+z^3)+(b+c-a)*z^3)-m*z^2*(2*H*(1+z^3)+a+b-c),
    o*(H*(1+z^3)^2+b*(z^3)^2)-m*z^2*(H*(1+z^3)^2+b)⟩

def Q2 (H a b c z : R) : Quad R :=
  ⟨H,2*H*(1+z^3),H*(1+z^3)^2+a*(z^3)^2+c+(c+a-b)*z^3⟩

def Q3 (H a b c z : R) : Quad R :=
  ⟨H+a,2*H*(1+z^3)+a+b-c,H*(1+z^3)^2+b⟩

def res (H a b c m n o z : R) : R :=
  let p := Q1 H a b c m o z
  p.N (p.combine (p.red (Q2 H a b c z) o) (p.red (Q3 H a b c z) (n*z^2)))

namespace Quad
def push (φ : R →+* S) (p : Quad R) : Quad S := ⟨φ p.a,φ p.b,φ p.c⟩
def pushL (φ : R →+* S) (u : Line R) : Line S := (φ u.1,φ u.2)
variable (φ : R →+* S) (p q : Quad R) (u v : Line R)
lemma push_N : φ (p.N u)=(push φ p).N (pushL φ u) := by simp [N,push,pushL]
lemma push_mul : pushL φ (p.mul u v)=(push φ p).mul (pushL φ u) (pushL φ v) := by
  simp [pushL,mul,push]
lemma push_red (a : R) : pushL φ (p.red q a)=(push φ p).red (push φ q) (φ a) := by
  simp [pushL,red,push]
lemma push_cube : pushL φ (p.cube u)=(push φ p).cube (pushL φ u) := by
  rw [cube,push_mul,push_mul];rfl
lemma push_combine :
    pushL φ (p.combine u v)=(push φ p).combine (pushL φ u) (pushL φ v) := by
  have h (y z : Line R) :
      pushL φ (y.1-p.a^2*z.1,y.2-p.a^2*z.2)=
      ((pushL φ y).1-(push φ p).a^2*(pushL φ z).1,
       (pushL φ y).2-(push φ p).a^2*(pushL φ z).2) := by simp [pushL,push]
  dsimp only [combine]
  rw [h,push_mul,push_mul,push_cube,push_cube,show pushL φ (0,1)=(0,1) by simp [pushL]]
end Quad

lemma res_map (φ : R →+* S) (H a b c m n o z : R) :
    φ (res H a b c m n o z) =
      res (φ H) (φ a) (φ b) (φ c) (φ m) (φ n) (φ o) (φ z) := by
  dsimp only [res]
  rw [Quad.push_N,Quad.push_combine,Quad.push_red,Quad.push_red]
  have ht : φ 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  simp [Q1,Q2,Q3,Quad.push,ht]

def polynomial (H a b c m n o : R) : R[X] :=
  res (C H) (C a) (C b) (C c) (C m) (C n) (C o) X

lemma eval_polynomial (H a b c m n o z : R) :
    (polynomial H a b c m n o).eval z = res H a b c m n o z := by
  change (evalRingHom z) (polynomial H a b c m n o) = _
  rw [polynomial,res_map]
  simp

lemma norm_at_zero (H a b c m o : R) :
    (Q1 H a b c m o 0).N ((Q1 H a b c m o 0).red (Q2 H a b c 0) o) =
      o^5*c^3*(H+c)*(4*H+c) := by
  simp [Q1,Q2,Quad.N,Quad.red]
  ring

end Plummer.Elimination
