import SupportLimit
import System

/-! The limiting five-variable system. The extra coordinates are the
ratios ε/s₁ and ε/s₂. They give regular charts simultaneously for all
choices of active coordinates. -/
noncomputable section
open Set Filter Topology
namespace Plummer.Seed
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open Plummer.Continuation Plummer.Triangle
abbrev W := V × ℂ × ℂ
abbrev Par := ℂ × Params

def R1 (s : V) := J (s.2.1^3) (s.2.2^3)
def R2 (s : V) := J (s.2.2^3) (s.1^3)
def R3 (s : V) := J (s.1^3) (s.2.1^3)
def K (s : V) := s.2.2^2*R3 s

def lift (z : Par × W) : W :=
  let e := z.1.1
  let s := z.2.1
  let t := z.2.2.1
  let u := z.2.2.2
  let p := affine z.1.2 s
  ((Compact.U s-1-e^2*p.1,
    R1 s-t^2*(K s+p.2.1),
    R2 s-u^2*(K s+p.2.2)),
    s.1*t-e,s.2.1*u-e)

def base (w : W) : W :=
  ((Compact.U w.1-1,R1 w.1-w.2.1^2*K w.1,R2 w.1-w.2.2^2*K w.1),
    w.1.1*w.2.1,w.1.2.1*w.2.2)
lemma base_eq : (fun w => lift (0,w))=base := by
  funext w;simp [lift,base,affine_zero]

structure Fiber (w : W) : Prop where
  sum : Compact.U w.1=1
  r₁ : R1 w.1=w.2.1^2*K w.1
  r₂ : R2 w.1=w.2.2^2*K w.1
  l₁ : w.1.1*w.2.1=0
  l₂ : w.1.2.1*w.2.2=0

lemma fiber_of_zero {w : W} (he : base w=0) : Fiber w := by
  change base w=(((0:ℂ),0,0),(0:ℂ),(0:ℂ)) at he
  simp only [base,Prod.mk.injEq,sub_eq_zero] at he
  exact ⟨he.1.1,he.1.2.1,he.1.2.2,he.2.1,he.2.2⟩

lemma active {s t j k : ℂ} (h : j=t^2*k) (e : s*t=0) : s^3*j=0 := by
  rcases mul_eq_zero.mp e with ht|ht <;> simp [h,ht]

lemma Fiber.support {w : W} (h : Fiber w) :
    Support (w.1.1^3) (w.1.2.1^3) (w.1.2.2^3) :=
  ⟨h.sum,active h.r₁ h.l₁,active h.r₂ h.l₂⟩

lemma knz {s : V} (h : Support (s.1^3) (s.2.1^3) (s.2.2^3)) : K s ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (fun he => h.nzC (by simp [he]))) h.nzR

lemma root_one {x : ℂ} (hx : inSector x) (hc : x^3=1) : x=1 := by
  by_contra hn
  have hp := sector_re hx (by intro he;simp [he] at hc)
  have he : x^2+x+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hc
  have e := congrArg Complex.im he
  simp only [Complex.add_im,pow_two,Complex.mul_im,Complex.one_im,Complex.zero_im] at e
  have i : x.im=0 := (mul_eq_zero.mp
    (show (2*x.re+1)*x.im=0 by linear_combination e)).resolve_left (by positivity)
  have r := congrArg Complex.re he
  simp only [Complex.add_re,pow_two,Complex.mul_re,Complex.one_re,Complex.zero_re,i] at r
  nlinarith

lemma same_cube {x y : ℂ} (hx : inSector x) (hy : inSector y) (hc : x^3=y^3)
    (he : (x^3).im=0 → x^3=0 ∨ x^3=1) : x=y := by
  by_cases hi : (x^3).im=0
  · rcases he hi with h|h
    · exact (pow_eq_zero h).trans (pow_eq_zero (hc.symm.trans h)).symm
    · exact (root_one hx h).trans (root_one hy (hc.symm.trans h)).symm
  exact Start.unique_cube hx hy hc hi

def good (w : W) := sector w.1 ∧ inSector w.2.1 ∧ inSector w.2.2
def pair (w : W) := (w.1.1^3,w.1.2.1^3)

lemma inject {w z : W} (hw : Fiber w) (hz : Fiber z) (sw : good w) (sz : good z)
    (he : pair w=pair z) : w=z := by
  have h := hw.support
  have h₁ : w.1.1^3=z.1.1^3 := congrArg Prod.fst he
  have h₂ : w.1.2.1^3=z.1.2.1^3 := congrArg Prod.snd he
  have h₃ : w.1.2.2^3=z.1.2.2^3 := by
    linear_combination h.sum-hz.support.sum-h₁-h₂
  have sx : w.1=z.1 := Prod.ext
    (same_cube sw.1.1 sz.1.1 h₁ (fun k => Or.inl (h.a_real k))) (Prod.ext
    (same_cube sw.1.2.1 sz.1.2.1 h₂ (fun k => Or.inl (h.swap.a_real k)))
    (same_cube sw.1.2.2 sz.1.2.2 h₃ (fun k => Or.inr (h.c_real k))))
  have hk := knz (s:=w.1) h
  have l : w.2.1^2=z.2.1^2 := by
    apply mul_right_cancel₀ hk;rw [← hw.r₁,sx,hz.r₁]
  have r : w.2.2^2=z.2.2^2 := by
    apply mul_right_cancel₀ hk;rw [← hw.r₂,sx,hz.r₂]
  exact Prod.ext sx (Prod.ext (Start.unique_square sw.2.1 sz.2.1 l)
    (Start.unique_square sw.2.2 sz.2.2 r))

theorem seven_limit {L : Set W} (hs : ∀ w ∈ L, good w) : ¬Many 8 L base := by
  rintro ⟨f,inj,hf,h⟩
  have hz (i : Fin 8) := fiber_of_zero (h i)
  choose k hk using fun i => (hz i).support.seven
  have hj : Function.Injective k := by
    intro i j he
    apply inj
    apply inject (hz i) (hz j) (hs _ (hf i)) (hs _ (hf j))
    exact (hk i).trans (by rw [he];exact (hk j).symm)
  have h8 := Fintype.card_le_of_injective _ hj
  norm_num at h8

#print axioms seven_limit
end Plummer.Seed
