import Similarity

/-! The sector-boundary lemma for arbitrary triangles and arbitrary
positive masses, in invariant squared side coordinates. -/
noncomputable section
open Real
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1600000

lemma pullback {s R Z K : ℂ} {b L : ℝ} (hl : 0 < L)
    (h : s^2*R=(b:ℂ)*K) (g : R=(L:ℂ)*Z) :
    s^2*Z=(b:ℂ)*(K/L) := by
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne')
  rw [mul_assoc (b:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hl.ne')]
  rw [g] at h;linear_combination h

namespace Root
variable {d : Triangle} (q : Root d)
lemma positive_boundary (arg : q.s.arg = π/3) {r : ℝ} (hr : 0 < r)
    (h : q.s^3=-(r:ℂ)) (pos : 0 < (q.t^3).im) : d.conclusion := by
  obtain ⟨p,hx,hy⟩ := pose_exists q h pos
  have a : d.a = p.L*((p.e-p.f)^2+(p.y-p.y)^2) := by simpa using p.ha
  have b : d.b = p.L*((p.f-p.x)^2+(p.y-(p.y+p.l))^2) := by linear_combination p.hb
  have c : d.c = p.L*((p.x-p.e)^2+(p.y+p.l-p.y)^2) := by linear_combination p.hc
  have hyy : q.s^3*((p.y+p.l:ℝ):ℂ)+q.t^3*p.y+q.u^3*p.y=0 := by push_cast;exact hy
  have e₁ := pullback p.hp q.e₁ (rescaled p.hp a b c q.sum hx hyy)
  have e₂ := pullback p.hp q.e₂ (rescaled p.hp b c a q.cycle.sum
    (by dsimp only [cycle];linear_combination hx) (by dsimp only [cycle];linear_combination hyy))
  have e₃ := pullback p.hp q.e₃ (rescaled p.hp c a b q.cycle.cycle.sum
    (by dsimp only [cycle];linear_combination hx) (by dsimp only [cycle];linear_combination hyy))
  let n : Normalized :=
    { d:=p.x, e:=p.e, x:= -p.f, y:=p.y, l:=p.l, H:=d.H/p.L, r:=r,
      s₁:=q.s, s₂:=q.t, s₃:=q.u, K:=q.K/p.L, b₁:=d.m, b₂:=d.n, b₃:=d.o,
      hr:=hr, sep:=p.sep, altitude:=p.alt, soft:=div_pos d.hp p.hp, one:=h,
      bound:=arg, sec₂:=q.st, sec₃:=q.su, total:=q.sum,
      hor:=by push_cast;linear_combination hx, vert:=hy,
      nz:=div_ne_zero q.nz (Complex.ofReal_ne_zero.mpr p.hp.ne'),
      m₁:=d.mp, m₂:=d.np, m₃:=d.op, eq₁:=e₁, eq₂:=e₂, eq₃:=by rw [neg_neg];exact e₃ }
  obtain ⟨hb,hc,hm,hh⟩ := n.boundary
  dsimp only [n,Normalized.ratio] at hb hc hm hh
  have ba : d.b<d.a := by
    rw [p.hb,p.ha];exact mul_lt_mul_of_pos_left hb p.hp
  have ca : d.c<d.a := by
    rw [p.hc,p.ha];exact mul_lt_mul_of_pos_left hc p.hp
  have hd : d.diam=d.a := max_eq_left (max_le ba.le ca.le)
  refine ⟨fun he => ba.ne he.1.symm,Or.inr (Or.inl ?_)⟩
  rw [test_comm,hd]
  refine ⟨hm,?_⟩
  rw [p.ha]
  rw [← mul_div_assoc] at hh
  have hw := (lt_div_iff p.hp).mp hh
  rw [mul_comm p.L,← mul_assoc]
  exact hw

lemma upper_boundary (arg : q.s.arg = π/3) : d.conclusion := by
  obtain ⟨r,hr,h⟩ := edge_cube q.ns arg
  rcases lt_or_gt_of_ne (q.offset hr h) with hn|hp
  · apply d.swap_back
    apply q.swap.positive_boundary arg hr h
    change 0 < (q.u^3).im
    rw [q.imag_sum h];exact neg_pos.mpr hn
  · exact q.positive_boundary arg hr h hp

lemma first_boundary (h : ‖q.s‖=2*q.s.re) : d.conclusion := by
  rcases edge_arg q.ns q.ss h with ha|ha
  · exact q.upper_boundary ha
  · apply q.reflect.upper_boundary
    change (starRingEnd ℂ q.s).arg=π/3
    rw [Complex.arg_conj,if_neg (show q.s.arg ≠ π by linarith [pi_pos]),ha,neg_neg]

/-- Any zero on any face excludes the equilateral case and the two
mass inequalities for some center. No angle, multiplier, orientation
or nonvanishing-coordinate assumptions are imposed on the zero. -/
theorem boundary (h : ‖q.s‖=2*q.s.re ∨ ‖q.t‖=2*q.t.re ∨ ‖q.u‖=2*q.u.re) :
    ¬d.equalSides ∧ d.strong := by
  rcases h with h|h|h
  · exact q.first_boundary h
  · exact d.cycle_back (q.cycle.first_boundary h)
  · exact d.cycle_back (d.cycle.cycle_back (q.cycle.cycle.first_boundary h))

#print axioms boundary
end Root
end Plummer.Triangle
