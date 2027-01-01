import Angles

/-!
A boundary point after translating the real part, putting the imaginary
part on the first axis, and scaling it to length one.
Here x = -f, T and t are as in the paper, and n₁,n₂,n₃ are the moduli
of the three complex squared distances. The formula for H follows by
eliminating the square of the altitude.
-/
noncomputable section
open Real
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 600000

structure Frame where
  r : ℝ
  d : ℝ
  e : ℝ
  x : ℝ
  t : ℝ
  T : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  n₁ : ℝ
  n₂ : ℝ
  n₃ : ℝ
  hr : 0 < r
  sep : 0 < e + x
  gap : t < T
  ha : 0 < a
  hb : 0 < b
  hab : a + b < π
  hA : ct a = r*d + (1+r)*x
  hB : ct b = (1+r)*e - r*d
  ray₁ : Ray w d T n₁
  ray₂ : Ray u e t n₂
  ray₃ : Ray v x t n₃
  huv : u+v = 2*(a+b)/3 ∨ u+v = 2*(a+b)/3-2*π
  hwu : w-u = 2*(π-a)/3 ∨ w-u = 2*(π-a)/3-2*π

namespace Frame
variable (p : Frame)
def D := p.e + p.x
def ell2 := (p.T-p.t)/(1+2*p.r)
def H := 1+p.t-p.r^2*p.ell2

lemma api : p.a < π := by linarith [p.hab,p.hb]
lemma bpi : p.b < π := by linarith [p.hab,p.ha]

lemma orientation : -p.e*p.x < p.t := by
  have h : 0 < sin (p.u+p.v) := by
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2*(p.a+p.b)/3 by
      linarith [p.ha,p.hb]) (by linarith [p.hab,pi_pos])
    rcases p.huv with h'|h'
    · rw [h']; exact hs
    · rw [h',sin_sub_two_pi]; exact hs
  have heq : p.n₂*p.n₃*sin (p.u+p.v) = 2*(p.e+p.x)*(p.t+p.e*p.x) := by
    rw [sin_add]
    calc
      _ = p.n₂*sin p.u*(p.n₃*cos p.v)+p.n₂*cos p.u*(p.n₃*sin p.v) := by ring
      _ = _ := by rw [p.ray₂.im,p.ray₃.re,p.ray₂.re,p.ray₃.im]; ring
  have hp := mul_pos (mul_pos p.ray₂.pos p.ray₃.pos) h
  rw [heq] at hp
  have := pos_of_mul_pos_right hp (by linarith [p.sep])
  linarith

lemma thick : 0 < p.t := by
  by_contra! ht
  have he : 0 < p.e := by
    by_contra! he
    nlinarith [p.orientation,p.sep]
  have hx : 0 < p.x := by
    by_contra! hx
    nlinarith [p.orientation]
  obtain ⟨hu,hup⟩ := p.ray₂.upper he
  obtain ⟨hv,hvp⟩ := p.ray₃.upper hx
  have heq : p.u+p.v=2*(p.a+p.b)/3 := by
    rcases p.huv with h|h
    · exact h
    · linarith [p.hab,pi_pos]
  have cu := p.ray₂.thin he ht
  have cv := p.ray₃.thin hx ht
  have hr := p.hr
  rcases le_or_gt 0 p.d with hd | hd
  · have av : p.a < p.v := by
      apply angle_order p.api hv
      nlinarith only [p.hA,cv,hr,hd,hx]
    have ub : p.u < p.b := by linarith [p.ha,p.hb]
    have ed : p.e < p.d := by
      have hB := ct_anti hu p.bpi ub
      by_contra! h
      nlinarith only [hB,cu,p.hB,h,hr]
    have wu := p.ray₂.order_thin p.ray₁ he ed ht p.gap
    have hw := (p.ray₁.upper (he.trans ed)).1
    rcases p.hwu with h|h <;> linarith [p.api,p.ha]
  · have bu : p.b < p.u := by
      apply angle_order p.bpi hu
      nlinarith only [p.hB,cu,hr,hd,he]
    have va : p.v < p.a := by linarith [p.ha,p.hb]
    have xd : p.x < -p.d := by
      have hA := ct_anti hv p.api va
      by_contra! h
      have hr' := mul_nonneg hr.le (show 0 ≤ p.d+p.x by linarith)
      nlinarith only [hA,cv,p.hA,hr']
    have vw := p.ray₃.order_thin p.ray₁.reflect hx xd ht p.gap
    have hw := (p.ray₁.reflect.upper (hx.trans xd)).1
    rcases p.hwu with h|h <;> linarith [p.api,p.ha,p.hab]

lemma Tpos : 0 < p.T := p.thick.trans p.gap
lemma uRange : -(π/2) < p.u ∧ p.u < π/2 := p.ray₂.acute p.thick
lemma vRange : -(π/2) < p.v ∧ p.v < π/2 := p.ray₃.acute p.thick
lemma wRange : -(π/2) < p.w ∧ p.w < π/2 := p.ray₁.acute p.Tpos
lemma uv : p.u+p.v=2*(p.a+p.b)/3 := by
  rcases p.huv with h|h
  · exact h
  · linarith [p.uRange.1,p.vRange.1,p.hab,pi_pos]
lemma wu : p.w-p.u=2*(π-p.a)/3 := by
  rcases p.hwu with h|h
  · exact h
  · linarith [p.wRange.1,p.uRange.2,p.ha,pi_pos]
lemma wv : p.w+p.v=2*π/3+2*p.b/3 := by linarith [p.uv,p.wu]
lemma bsmall : p.b < π/2 := by linarith [p.wv,p.wRange.2,p.vRange.2]
lemma vlow : π/6 < p.v := by linarith [p.wv,p.hb,p.wRange.2]
lemma vpos : 0 < p.v := by linarith [p.vlow,pi_pos]
lemma wpos : 0 < p.w := by linarith [p.wv,p.hb,p.vRange.2,pi_pos]
lemma dpos : 0 < p.d := p.ray₁.abscissa p.wpos (by linarith [p.wRange.2,pi_pos])
lemma xpos : 0 < p.x := p.ray₃.abscissa p.vpos (by linarith [p.vRange.2,pi_pos])
lemma epos : 0 < p.e := by
  have h : 0 < (1+p.r)*p.e := by
    linarith [p.hB,ct_pos p.hb p.bsmall,mul_pos p.hr p.dpos]
  exact pos_of_mul_pos_right h (by linarith [p.hr])
lemma upos : 0 < p.u := (p.ray₂.upper p.epos).1
lemma xA : p.x < ct p.a := by
  nlinarith only [p.hA,mul_pos p.hr p.dpos,mul_pos p.hr p.xpos]
lemma asmall : p.a < π/2 := by
  apply angle_order p.api (by linarith [pi_pos])
  rw [ct_half]; exact p.xpos.trans p.xA
lemma wlow : π/3+p.u < p.w := by linarith [p.wu,p.asmall]
lemma whi : π/3 < p.w := by linarith [p.upos,p.wlow]
lemma usmall : p.u < π/6 := by linarith [p.wlow,p.wRange.2]
lemma bv : p.b < p.v := by linarith [p.wv,p.vRange.2,p.wRange.2]
lemma dc : p.T = 2*p.d*ct p.w-p.d^2 := p.ray₁.formula p.dpos
lemma ec : p.t = 2*p.e*ct p.u-p.e^2 := p.ray₂.formula p.epos
lemma xc : p.t = 2*p.x*ct p.v-p.x^2 := p.ray₃.formula p.xpos
lemma cw : 0 < ct p.w := ct_pos p.wpos p.wRange.2
lemma cu : 0 < ct p.u := ct_pos p.upos p.uRange.2
lemma cv : 0 < ct p.v := ct_pos p.vpos p.vRange.2
lemma dsmall : p.d < 2*ct p.w := by
  have h : 0 < p.d*(2*ct p.w-p.d) := by nlinarith only [p.Tpos,p.dc]
  linarith [pos_of_mul_pos_right h p.dpos.le]
lemma Tmax : p.T ≤ ct p.w ^2 := by nlinarith only [p.dc,sq_nonneg (p.d-ct p.w)]
lemma tmax : p.t < ct p.w ^2 := p.gap.trans_le p.Tmax
lemma vbound : p.t ≤ ct p.v ^2 := by nlinarith only [p.xc,sq_nonneg (p.x-ct p.v)]

end Frame
end Plummer
