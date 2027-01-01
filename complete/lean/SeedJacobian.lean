import SeedFiber

/-! Kernel calculation for the augmented system at zero parameter.
Only a nonzero cube requires the corresponding distance derivative. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation

def D (a b u v : ℂ) := 8*a*u+8*b*v+4*(u*b+a*v)
def d3 (x u : ℂ) := 3*x^2*u
def dK (s v : V) :=
  2*s.2.2*v.2.2*R3 s+s.2.2^2*D (s.1^3) (s.2.1^3) (d3 s.1 v.1) (d3 s.2.1 v.2.1)
def dR1 (s v : V) := D (s.2.1^3) (s.2.2^3) (d3 s.2.1 v.2.1) (d3 s.2.2 v.2.2)
def dR2 (s v : V) := D (s.2.2^3) (s.1^3) (d3 s.2.2 v.2.2) (d3 s.1 v.1)
def jac (w v : W) : W :=
  ((d3 w.1.1 v.1.1+d3 w.1.2.1 v.1.2.1+d3 w.1.2.2 v.1.2.2,
    dR1 w.1 v.1-(2*w.2.1*v.2.1*K w.1+w.2.1^2*dK w.1 v.1),
    dR2 w.1 v.1-(2*w.2.2*v.2.2*K w.1+w.2.2^2*dK w.1 v.1)),
    v.1.1*w.2.1+w.1.1*v.2.1,v.1.2.1*w.2.2+w.1.2.1*v.2.2)

lemma active_kernel {A B C U V' T : ℂ} (h : Support A B C)
    (hs : U+V'+T=0) (l : A=0 → U=0) (r : B=0 → V'=0)
    (f : A≠0 → D B C V' T=0) (g : B≠0 → D C A T U=0) :
    U=0 ∧ V'=0 ∧ T=0 := by
  have ht : T=0 := by
    by_cases a : A=0
    · have hu := l a
      by_cases b : B=0
      · linear_combination hs-hu-r b
      have e := g b
      unfold D at e
      rw [a,hu] at e
      apply mul_left_cancel₀ h.nzC
      linear_combination e/8
    · by_cases b : B=0
      · have e := f a
        unfold D at e
        rw [b,r b] at e
        apply mul_left_cancel₀ h.nzC
        linear_combination e/8
      have e := f a
      have j := g b
      unfold D at e j
      have d : V'=U := by
        linear_combination (e-j)/4 - (V'-U)*h.sum - (B-A)*hs
      apply mul_left_cancel₀ h.nzC
      linear_combination (e - (4*B+2*C)*hs - (4*B+2*C)*d)/6
  have hv : V'=0 := by
    by_cases a : A=0
    · linear_combination hs-(l a)-ht
    by_cases b : B=0
    · exact r b
    have e := f a
    have j := g b
    unfold D at e j
    have d : V'=U := by linear_combination (e-j)/4 - (V'-U)*h.sum - (B-A)*hs
    linear_combination (hs-ht+d)/2
  exact ⟨by linear_combination hs-ht-hv,hv,ht⟩

lemma dcube {s v : ℂ} (h : s^3=0) : d3 s v=0 := by simp [d3,pow_eq_zero h]

lemma dactive {s t a u K L : ℂ} (h : s*t=0)
    (e : a=2*t*u*K+t^2*L) (hs : s^3≠0) : a=0 := by
  have ht := (mul_eq_zero.mp h).resolve_left (fun z => hs (by simp [z]))
  simp [e,ht]

lemma pair_zero {s t v u k : ℂ} (h : s*t=0) (ht : s=0 → t≠0)
    (hk : k≠0) (d : d3 s v=0) (e : v*t+s*u=0) (f : 0=2*t*u*k) :
    v=0 ∧ u=0 := by
  by_cases hn : s=0
  · have hp := ht hn
    have en : v*t=0 := by simpa [hn] using e
    exact ⟨(mul_eq_zero.mp en).resolve_right hp, (mul_eq_zero.mp
      ((mul_eq_zero.mp f.symm).resolve_right hk)).resolve_left (mul_ne_zero (by norm_num) hp)⟩
  · have he := (mul_eq_zero.mp h).resolve_left hn
    have hu : s*u=0 := by simpa [he] using e
    exact ⟨(mul_eq_zero.mp d).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)),
      (mul_eq_zero.mp hu).resolve_left hn⟩

lemma jac_kernel {w v : W} (h : Fiber w) (he : jac w v=0) : v=0 := by
  change jac w v=(((0:ℂ),0,0),(0:ℂ),(0:ℂ)) at he
  simp only [jac,Prod.mk.injEq,sub_eq_zero] at he
  obtain ⟨⟨hs,h1,h2⟩,e1,e2⟩ := he
  have hp := h.support
  obtain ⟨a,b,c⟩ := active_kernel hp hs dcube dcube
    (dactive h.l₁ h1) (dactive h.l₂ h2)
  have hz : v.1.2.2=0 := (mul_eq_zero.mp c).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (fun z => hp.nzC (by simp [z]))))
  have k : dK w.1 v.1=0 := by simp [dK,hz,a,b,D]
  have x : dR1 w.1 v.1=0 := by simp [dR1,a,b,c,D]
  have y : dR2 w.1 v.1=0 := by simp [dR2,a,b,c,D]
  rw [k,x,mul_zero,add_zero] at h1
  rw [k,y,mul_zero,add_zero] at h2
  have t1 : w.1.1=0 → w.2.1≠0 := by
    intro e g
    have hx := h.r₁
    rw [g,zero_pow (by decide),zero_mul] at hx
    exact hp.inactive (by simp [e]) hx
  have t2 : w.1.2.1=0 → w.2.2≠0 := by
    intro e g
    have hx := h.r₂
    rw [g,zero_pow (by decide),zero_mul] at hx
    exact hp.swap.inactive (by simp [e]) ((symm _ _).trans hx)
  obtain ⟨aa,bb⟩ := pair_zero h.l₁ t1 (knz hp) a e1 h1
  obtain ⟨cc,dd⟩ := pair_zero h.l₂ t2 (knz hp) b e2 h2
  exact Prod.ext (Prod.ext aa (Prod.ext cc hz)) (Prod.ext bb dd)

#print axioms jac_kernel
end Plummer.Seed
