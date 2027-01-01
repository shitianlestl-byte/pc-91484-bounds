import Coordinates
import Nonzero

/-! Intrinsic side coordinates. The letters a,b,c denote squared
opposite sides. The three positive factors m,n,o have physical masses
power32 m, power32 n, power32 o. No reference side or center is fixed. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1400000

def R (H a b c : ℝ) (v w : ℂ) : ℂ :=
  H + c*v^2 + b*w^2 + ((b:ℂ)+c-a)*v*w

lemma R_flip (H a b c : ℝ) (v w : ℂ) : R H a c b w v = R H a b c v w := by
  unfold R;ring

lemma R_conj (H a b c : ℝ) (v w : ℂ) :
    R H a b c (conj v) (conj w) = conj (R H a b c v w) := by simp [R]

structure Triangle where
  H : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  m : ℝ
  n : ℝ
  o : ℝ
  hp : 0 < H
  ap : 0 < a
  bp : 0 < b
  cp : 0 < c
  mp : 0 < m
  np : 0 < n
  op : 0 < o
  area : 0 < 4*a*b-(a+b-c)^2

def test (H D m n o : ℝ) : Prop :=
  (power32 n+power32 o)/power32 m < 1/8 ∧
  (power32 n+power32 o)/power32 m * D < (5/4)*H

lemma test_comm (H D m n o : ℝ) : test H D m n o = test H D m o n := by
  unfold test;rw [add_comm (power32 n)]

namespace Triangle
variable (d : Triangle)

def cycle : Triangle :=
  ⟨d.H,d.b,d.c,d.a,d.n,d.o,d.m,d.hp,d.bp,d.cp,d.ap,d.np,d.op,d.mp,
    by linarith only [d.area]⟩
def swap : Triangle :=
  ⟨d.H,d.a,d.c,d.b,d.m,d.o,d.n,d.hp,d.ap,d.cp,d.bp,d.mp,d.op,d.np,
    by linarith only [d.area]⟩

def diam := max d.a (max d.b d.c)
def equalSides : Prop := d.a = d.b ∧ d.b = d.c
def strong : Prop := test d.H d.diam d.m d.n d.o ∨ test d.H d.diam d.n d.o d.m ∨
  test d.H d.diam d.o d.m d.n
def conclusion : Prop := ¬d.equalSides ∧ d.strong

lemma cycle_back : d.cycle.conclusion → d.conclusion := by
  have hd : d.cycle.diam = d.diam := by simp only [cycle,diam,max_assoc,max_comm,max_left_comm]
  unfold conclusion equalSides strong
  rw [hd]
  change (¬(d.b = d.c ∧ d.c = d.a) ∧ _) → _
  rintro ⟨h,h'⟩
  refine ⟨fun e => h ⟨e.2,(e.1.trans e.2).symm⟩,?_⟩
  exact h'.elim (fun j => Or.inr (Or.inl j))
    (fun k => k.elim (fun l => Or.inr (Or.inr l)) Or.inl)

lemma swap_back : d.swap.conclusion → d.conclusion := by
  have hd : d.swap.diam = d.diam := by simp only [swap,diam,max_comm,max_left_comm,max_assoc]
  unfold conclusion equalSides strong
  rw [hd]
  rintro ⟨h,hm|hn|ho⟩
  · exact ⟨fun e => h ⟨e.1.trans e.2,e.2.symm⟩,Or.inl ((test_comm _ _ _ _ _).mp hm)⟩
  · exact ⟨fun e => h ⟨e.1.trans e.2,e.2.symm⟩,Or.inr (Or.inr ((test_comm _ _ _ _ _).mp hn))⟩
  · exact ⟨fun e => h ⟨e.1.trans e.2,e.2.symm⟩,Or.inr (Or.inl ((test_comm _ _ _ _ _).mp ho))⟩

structure Root (p : Triangle) where
  s : ℂ
  t : ℂ
  u : ℂ
  K : ℂ
  ss : inSector s
  st : inSector t
  su : inSector u
  sum : s^3+t^3+u^3 = 1
  e₁ : s^2 * R p.H p.a p.b p.c (t^3) (u^3) = (p.m:ℂ)*K
  e₂ : t^2 * R p.H p.b p.c p.a (u^3) (s^3) = (p.n:ℂ)*K
  e₃ : u^2 * R p.H p.c p.a p.b (s^3) (t^3) = (p.o:ℂ)*K

lemma sec_conj {z : ℂ} (hs : inSector z) : inSector (conj z) := by
  rw [Compact.sector_iff,Complex.norm_eq_abs,Complex.abs_conj,Complex.conj_re]
  rwa [Compact.sector_iff,Complex.norm_eq_abs] at hs

namespace Root
variable {d} (q : Root d)

def cycle : Root d.cycle :=
  ⟨q.t,q.u,q.s,q.K,q.st,q.su,q.ss,by linear_combination q.sum,q.e₂,q.e₃,q.e₁⟩

def swap : Root d.swap where
  s := q.s
  t := q.u
  u := q.t
  K := q.K
  ss := q.ss
  st := q.su
  su := q.st
  sum := by linear_combination q.sum
  e₁ := by simp only [Triangle.swap,R_flip d.H d.a d.b d.c (q.t^3) (q.u^3),q.e₁]
  e₂ := by simp only [Triangle.swap,R_flip d.H d.c d.a d.b (q.s^3) (q.t^3),q.e₃]
  e₃ := by simp only [Triangle.swap,R_flip d.H d.b d.c d.a (q.u^3) (q.s^3),q.e₂]

def reflect : Root d where
  s := conj q.s
  t := conj q.t
  u := conj q.u
  K := conj q.K
  ss := sec_conj q.ss
  st := sec_conj q.st
  su := sec_conj q.su
  sum := by simpa using congrArg (fun z : ℂ => conj z) q.sum
  e₁ := by simpa [R] using congrArg (fun z : ℂ => conj z) q.e₁
  e₂ := by simpa [R] using congrArg (fun z : ℂ => conj z) q.e₂
  e₃ := by simpa [R] using congrArg (fun z : ℂ => conj z) q.e₃

end Root
end Triangle
end Plummer
