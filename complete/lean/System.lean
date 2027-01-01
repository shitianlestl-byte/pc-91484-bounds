import FiniteFiber
import Persistence

/-! The holomorphic map in intrinsic coordinates, and a compact
counting region cut out by the three sectors and a large ball. -/
noncomputable section
open Set Filter Topology
open Plummer.Continuation
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def quad (H a b c v w : ℂ) : ℂ := H+c*v^2+b*w^2+(b+c-a)*v*w

def system (H a b c m n o : ℂ) (z : V) : V :=
  let r₁ := quad H a b c (z.2.1^3) (z.2.2^3)
  let r₂ := quad H b c a (z.2.2^3) (z.1^3)
  let r₃ := quad H c a b (z.1^3) (z.2.1^3)
  (z.1^3+z.2.1^3+z.2.2^3-1,
    o*(z.1^2*r₁)-m*(z.2.2^2*r₃),o*(z.2.1^2*r₂)-n*(z.2.2^2*r₃))

lemma system_iff (H a b c m n o : ℂ) (z : V) :
    system H a b c m n o z = 0 ↔ Compact.U z=1 ∧
      o*(z.1^2*quad H a b c (z.2.1^3) (z.2.2^3))=m*(z.2.2^2*quad H c a b (z.1^3) (z.2.1^3)) ∧
      o*(z.2.1^2*quad H b c a (z.2.2^3) (z.1^3))=n*(z.2.2^2*quad H c a b (z.1^3) (z.2.1^3)) := by
  change system H a b c m n o z = ((0:ℂ),(0:ℂ),(0:ℂ)) ↔ _
  simp only [system,Prod.mk.injEq,sub_eq_zero,Compact.U]

def sys (d : Triangle) : V → V := system d.H d.a d.b d.c d.m d.n d.o
def sector (z : V) := inSector z.1 ∧ inSector z.2.1 ∧ inSector z.2.2
def cap (B : ℝ) := {z : V | ‖z‖ ≤ B ∧ sector z}
def BoundedAt (B : ℝ) (d : Triangle) :=
  ∀ z, sector z → sys d z=0 → ‖z‖ < B
def Safe (d : Triangle) := d.equalSides ∨ ¬d.strong

variable {d : Triangle} {B : ℝ}
lemma root_of_zero (z : V) (hs : sector z) (he : d.sys z=0) :
    ∃ q : Root d, coords q=z := by
  obtain ⟨hz,h1,h2⟩ := (system_iff _ _ _ _ _ _ _ z).mp he
  let K := z.2.2^2*quad d.H d.c d.a d.b (z.1^3) (z.2.1^3)/(d.o:ℂ)
  have hn := Complex.ofReal_ne_zero.mpr d.op.ne'
  refine ⟨⟨z.1,z.2.1,z.2.2,K,hs.1,hs.2.1,hs.2.2,hz,?_,?_,?_⟩,rfl⟩
  · dsimp only [K]
    rw [← mul_div_assoc,eq_div_iff hn,mul_comm]
    exact h1
  · dsimp only [K]
    rw [← mul_div_assoc,eq_div_iff hn,mul_comm]
    exact h2
  · dsimp only [K];rw [mul_div_cancel₀ _ hn];rfl

lemma Root.zero (q : Root d) : d.sys (coords q)=0 := by
  apply (system_iff _ _ _ _ _ _ _ _).mpr
  refine ⟨q.sum,?_,?_⟩
  · change (d.o:ℂ)*(q.s^2*R _ _ _ _ _ _)=(d.m:ℂ)*(q.u^2*R _ _ _ _ _ _)
    dsimp only [coords]
    rw [q.e₁,q.e₃];ring
  · change (d.o:ℂ)*(q.t^2*R _ _ _ _ _ _)=(d.n:ℂ)*(q.u^2*R _ _ _ _ _ _)
    dsimp only [coords]
    rw [q.e₂,q.e₃];ring

lemma cap_compact (B : ℝ) : IsCompact (cap B) := by
  have hc : IsClosed {z : V | sector z} := by
    simp only [sector,setOf_and]
    exact (Compact.sector_closed continuous_fst).inter
      ((Compact.sector_closed (by fun_prop)).inter (Compact.sector_closed (by fun_prop)))
  have h : cap B=Metric.closedBall (0:V) B ∩ {z | sector z} := by
    ext z;simp [cap,Metric.mem_closedBall]
  rw [h];exact (isCompact_closedBall _ _).inter_right hc

lemma narrow (h : d.Safe) (q : Root d) : interior (coords q) := by
  have he := (Compact.sector_iff _).mp q.ss
  have ht := (Compact.sector_iff _).mp q.st
  have hu := (Compact.sector_iff _).mp q.su
  have no : ¬(‖q.s‖=2*q.s.re ∨ ‖q.t‖=2*q.t.re ∨ ‖q.u‖=2*q.u.re) := by
    intro e;obtain ⟨ne,st⟩ := q.boundary e
    exact h.elim ne (fun hh => hh st)
  push_neg at no
  exact ⟨he.lt_of_ne no.1,ht.lt_of_ne no.2.1,hu.lt_of_ne no.2.2⟩

lemma cap_nhd {z : V} (hl : ‖z‖ < B) (hs : interior z) : cap B ∈ 𝓝 z := by
  have e {w : ℂ} (h : ‖w‖ < 2*w.re) : ∀ᶠ y in 𝓝 w, inSector y := by
    have g : ∀ᶠ y : ℂ in 𝓝 w, ‖y‖ < 2*y.re :=
      (isOpen_lt continuous_norm (continuous_const.mul Complex.continuous_re)).mem_nhds h
    exact g.mono fun y hy => (Compact.sector_iff _).mpr hy.le
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hl),
    continuous_fst.continuousAt.eventually (e hs.1),
    (continuous_fst.comp continuous_snd).continuousAt.eventually (e hs.2.1),
    (continuous_snd.comp continuous_snd).continuousAt.eventually (e hs.2.2)]
    with y hy h1 h2 h3
  exact ⟨le_of_lt hy,h1,h2,h3⟩

theorem inward (h : d.Safe) (hb : BoundedAt B d) : Inward (cap B) d.sys := by
  intro z hz he
  obtain ⟨q,rfl⟩ := root_of_zero z hz.2 he
  exact cap_nhd (hb _ hz.2 he) (narrow h q)

lemma isolated (hi : Inward (cap B) d.sys) : Isolated (cap B) d.sys := by
  apply isolated_of_finite hi
  exact d.finite_fiber.subset fun z hz => root_of_zero z hz.1.2 hz.2

theorem real_bound (hb : BoundedAt B d) (hn : ¬Many 8 (cap B) d.sys) :
    AtMostSeven d.sectorRoots := by
  intro f hf h
  apply hn
  have he : ∀ i, sector (f i) ∧ d.sys (f i)=0 := by
    intro i
    obtain ⟨q,hq⟩ := (hf i).2
    rw [← hq];exact ⟨⟨q.ss,q.st,q.su⟩,q.zero⟩
  exact ⟨f,h,fun i => ⟨(hb _ (he i).1 (he i).2).le,(he i).1⟩,fun i => (he i).2⟩

#print axioms inward
#print axioms real_bound
end Plummer.Triangle
