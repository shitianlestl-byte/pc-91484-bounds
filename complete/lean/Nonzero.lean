import Uniform

/-! No vanishing common multiplier in the affine chart.
Also the homogeneous equations have no common point on s₃=0.
-/
noncomputable section
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Even on a complex affine line, two equal squared distances force
the midpoint, whose softened squared distance is positive. -/
lemma two_support {x y : ℂ} {d H : ℝ} (hd : 0 < d) (hh : 0 < H)
    (hs : x+y=1)
    (e₁ : x*((H:ℂ)+d*y^2)=0) (e₂ : y*((H:ℂ)+d*x^2)=0) : False := by
  have hn : (H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hm : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  rcases mul_eq_zero.mp e₁ with h|h
  · rw [h,zero_add] at hs
    rw [h,hs] at e₂; simp [hn] at e₂
  rcases mul_eq_zero.mp e₂ with g|g
  · rw [g,add_zero] at hs
    rw [g] at h; simp [hn] at h
  have hy : y=1/2 := by
    apply mul_left_cancel₀ hm
    linear_combination (h - g + (d:ℂ)*(1-y+x)*hs)/2
  rw [hy] at h
  have ht : H + d*(1/2)^2 > 0 := by positivity
  apply (Complex.ofReal_ne_zero.mpr ht.ne')
  push_cast; exact h

lemma three_support {X Y : ℂ} {a b c H : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hh : 0 < H)
    (e₁ : (X-a)^2+Y^2+H=0)
    (e₂ : (X-b)^2+(Y-c)^2+H=0)
    (e₃ : X^2+Y^2+H=0) : False := by
  have hx : X = (a:ℂ)/2 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
    linear_combination (e₃-e₁)/2
  have hy : (c:ℂ)*Y = ((b:ℂ)^2+(c:ℂ)^2-(a:ℂ)*b)/2 := by
    linear_combination (e₃-e₂)/2 - (b:ℂ)*hx
  have hn : 0 < (c*(a/2))^2 + ((b^2+c^2-a*b)/2)^2 + c^2*H := by positivity
  apply Complex.ofReal_ne_zero.mpr hn.ne'
  push_cast
  rw [← hx,← hy]
  linear_combination (c:ℂ)^2*e₃

lemma no_zero_multiplier {u v w : ℂ} {a b c H : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hh : 0 < H) (hs : u+v+w=1)
    (e₁ : u*(((a:ℂ)*u+b*v-a)^2+((c:ℂ)*v)^2+H)=0)
    (e₂ : v*(((a:ℂ)*u+b*v-b)^2+((c:ℂ)*v-c)^2+H)=0)
    (e₃ : w*(((a:ℂ)*u+b*v)^2+((c:ℂ)*v)^2+H)=0) : False := by
  by_cases hu : u=0
  · subst u
    apply two_support (x:=v) (y:=w) (show 0 < b^2+c^2 by positivity) hh
      (by simpa using hs)
    · push_cast
      rw [show w=1-v by linear_combination hs]
      linear_combination e₂
    · push_cast
      linear_combination e₃
  by_cases hv : v=0
  · subst v
    apply two_support (x:=u) (y:=w) (show 0 < a^2 by positivity) hh
      (by simpa using hs)
    · push_cast
      rw [show w=1-u by linear_combination hs]
      linear_combination e₁
    · push_cast
      linear_combination e₃
  by_cases hw : w=0
  · subst w
    apply two_support (x:=u) (y:=v) (show 0 < (a-b)^2+c^2 by positivity) hh
      (by simpa using hs)
    · push_cast
      have he : u=1-v := by linear_combination hs
      rw [he] at e₁ ⊢
      linear_combination e₁
    · push_cast
      have he : v=1-u := by linear_combination hs
      rw [he] at e₂ ⊢
      linear_combination e₂
  exact three_support (b:=b) (X:=(a:ℂ)*u+b*v) (Y:=(c:ℂ)*v) ha hc hh
    ((mul_eq_zero.mp e₁).resolve_left hu) ((mul_eq_zero.mp e₂).resolve_left hv)
    ((mul_eq_zero.mp e₃).resolve_left hw)

lemma line_at_infinity {s t : ℂ} {d H : ℝ} (hd : 0 < d) (hh : 0 < H)
    (hn : s ≠ 0 ∨ t ≠ 0)
    (h₁ : s^2*((d:ℂ)*(t^3)^2 + H*(s^3+t^3)^2)=0)
    (h₂ : t^2*((d:ℂ)*(s^3)^2 + H*(s^3+t^3)^2)=0) : False := by
  have hm : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hp : (H:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  rcases mul_eq_zero.mp h₁ with z|e
  · have h := (hn.resolve_left (not_not.mpr (pow_eq_zero z)))
    simp [pow_eq_zero z,h,hp] at h₂
  rcases mul_eq_zero.mp h₂ with z|f
  · have h := (hn.resolve_right (not_not.mpr (pow_eq_zero z)))
    simp [pow_eq_zero z,h,hp] at h₁
  have hs : (t^3)^2=(s^3)^2 := by
    apply mul_left_cancel₀ hm
    linear_combination e-f
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
  · rw [he] at e
    have hpos : (0:ℝ) < d + 4*H := by positivity
    have h0 : ((d+4*H:ℝ):ℂ)*(s^3)^2=0 := by push_cast;linear_combination e
    have hsn := pow_eq_zero (pow_eq_zero ((mul_eq_zero.mp h0).resolve_left
      (Complex.ofReal_ne_zero.mpr hpos.ne')))
    have htn : t=0 := pow_eq_zero (by rw [he,hsn];norm_num : t^3=0)
    exact hn.elim (fun h => h hsn) (fun h => h htn)
  · have h0 : (d:ℂ)*(s^3)^2=0 := by rw [he] at f;simpa using f
    have hsn := pow_eq_zero (pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hm))
    have htn : t=0 := pow_eq_zero (by rw [he,hsn];norm_num : t^3=0)
    exact hn.elim (fun h => h hsn) (fun h => h htn)

#print axioms no_zero_multiplier
#print axioms line_at_infinity
end Plummer
