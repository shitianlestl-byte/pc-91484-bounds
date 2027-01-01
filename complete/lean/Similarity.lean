import Cut

/-! An explicit real similarity built from squared sides and the imaginary
barycentric coordinate. It takes the complex point to (i,0). -/
noncomputable section
open Real
namespace Plummer.Triangle
set_option autoImplicit false
set_option maxHeartbeats 1800000

lemma rescaled {H a b c L x y v w z k : ℝ} {A B C : ℂ}
    (hl : 0 < L)
    (ha : a=L*((v-z)^2+(w-k)^2))
    (hb : b=L*((z-x)^2+(k-y)^2))
    (hc : c=L*((x-v)^2+(y-w)^2))
    (hs : A+B+C=1) (hx : A*x+B*v+C*z=Complex.I) (hy : A*y+B*w+C*k=0) :
    R H a b c B C=(L:ℂ)*dist2 x y (H/L) := by
  have xx : Complex.I-(x:ℂ)=B*((v:ℂ)-x)+C*((z:ℂ)-x) := by
    linear_combination -hx + (x:ℂ)*hs
  have yy : -(y:ℂ)=B*((w:ℂ)-y)+C*((k:ℂ)-y) := by
    linear_combination -hy + (y:ℂ)*hs
  rw [R,ha,hb,hc,dist2,xx,← neg_sq (y:ℂ),yy]
  push_cast
  have he : (L:ℂ)*((H:ℂ)/L) = H := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hl.ne')
  linear_combination -he

structure Pose (d : Triangle) where
  L : ℝ
  x : ℝ
  e : ℝ
  f : ℝ
  y : ℝ
  l : ℝ
  hp : 0 < L
  ha : d.a = L*(e-f)^2
  hb : d.b = L*((x-f)^2+l^2)
  hc : d.c = L*((e-x)^2+l^2)
  sep : 0 < e-f
  alt : l ≠ 0

/-- Build the similarity without taking an argument of an edge. -/
lemma pose_exists {d : Triangle} (q : Root d) {r : ℝ}
    (h : q.s^3=-(r:ℂ)) (pos : 0 < (q.t^3).im) :
    ∃ p : Pose d,
      q.s^3*p.x+q.t^3*p.e+q.u^3*p.f=Complex.I ∧
      q.s^3*((p.y:ℂ)+p.l)+q.t^3*p.y+q.u^3*p.y=0 := by
  let k := (d.a+d.b-d.c)/(2*d.a)
  let V := (q.t^3).im
  let W := (q.t^3).re
  let U := V⁻¹
  let L := d.a*V^2
  have ap := d.ap
  have vn : V ≠ 0 := pos.ne'
  have up : 0 < U := inv_pos.mpr pos
  have lp : 0 < L := mul_pos ap (sq_pos_of_ne_zero vn)
  have kn : 2*d.a*k=d.a+d.b-d.c := mul_div_cancel₀ _ (by positivity)
  have kp : 0 < d.b-d.a*k^2 := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*d.a by positivity)
    have h' := d.area
    rw [← kn] at h'
    linarith only [h']
  let l := √((d.b-d.a*k^2)/L)
  have hp : 0 < l := sqrt_pos_of_pos (div_pos kp lp)
  have ls : L*l^2=d.b-d.a*k^2 := by
    rw [show l=√((d.b-d.a*k^2)/L) from rfl,sq_sqrt (div_pos kp lp).le,mul_div_cancel₀ _ lp.ne']
  have au : L*U^2=d.a := by dsimp only [L,U];field_simp
  let f := (r*k-W)*U
  let p : Pose d :=
    { L := L, x := f+k*U, e := f+U, f := f, y := r*l, l := l,
      hp := lp, ha := by rw [add_sub_cancel_left,au],
      hb := by rw [add_sub_cancel_left];linear_combination -ls-k^2*au,
      hc := by linear_combination -ls-(1-k)^2*au+kn,
      sep := by simpa only [add_sub_cancel_left] using up, alt := hp.ne' }
  refine ⟨p,?_,?_⟩
  · have e : q.t^3=(W:ℂ)+V*Complex.I := by
      apply Complex.ext <;> simp [W,V]
    have ei : (V:ℂ)*U=1 := by
      dsimp only [U];rw [Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr vn)]
    dsimp only [p,f]
    push_cast
    have hs := q.sum
    rw [h,e] at hs ⊢
    linear_combination (((r:ℂ)*k-W)*U)*hs + Complex.I*ei
  · dsimp only [p]
    push_cast
    linear_combination ((r:ℂ)*l)*q.sum + (l:ℂ)*h

end Plummer.Triangle
