import Physical

/-! Real equilibria give points of the open sector. The common length,
all masses, and the ambient real inner product space are arbitrary. -/
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace Plummer
set_option autoImplicit false
set_option maxHeartbeats 1400000

lemma positive_cube {T : ℝ} (h : 0 < T) : ∃ v : ℝ, 0 < v ∧ v^3=T := by
  have hp : T ≤ (T+1)^3 := by
    nlinarith only [h,sq_nonneg T,pow_pos h 3]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ T+1)
    (show ContinuousOn (fun x : ℝ => x^3) (Set.Icc 0 (T+1)) by fun_prop)
    (show T ∈ Set.Icc ((0:ℝ)^3) ((T+1)^3) from ⟨by simpa using h.le,hp⟩)
  exact ⟨x,hx.1.lt_of_ne (by intro g;subst x;norm_num at he;linarith),he⟩

theorem mass_onto {M : ℝ} (hp : 0 < M) : ∃ m : ℝ, 0 < m ∧ power32 m = M := by
  obtain ⟨x,hx,he⟩ := positive_cube hp
  refine ⟨x^2,sq_pos_of_pos hx,?_⟩
  rw [power32,sqrt_sq hx.le,← pow_succ,he]

lemma weight_coord {m Q T : ℝ} (hm : 0 < m) (hq : 0 < Q) (ht : 0 < T) :
    ∃ z : ℝ, 0 < z ∧ z^3=(power32 m / power32 Q)/T^3 ∧ z^2*Q=m*(1/T^2) := by
  refine ⟨√m/(√Q*T),by positivity,?_,?_⟩
  · rw [div_pow,mul_pow,show (√m)^3=power32 m by rw [pow_succ,sq_sqrt hm.le,power32],
      show (√Q)^3=power32 Q by rw [pow_succ,sq_sqrt hq.le,power32]]
    ring
  · rw [div_pow,mul_pow,sq_sqrt hm.le,sq_sqrt hq.le]
    field_simp
    ring

lemma positive_sector {s : ℝ} (h : 0 < s) : inSector (s:ℂ) := by
  rw [inSector,Complex.arg_ofReal_of_nonneg h.le]
  constructor <;> linarith [pi_pos]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p q r x : E} {u v w H a b c : ℝ}

lemma bary_eval (hs : u+v+w=1) (hx : x=u • p+v • q+w • r) :
    x-p=v • (q-p)+w • (r-p) := by
  rw [hx,show u = 1-v-w by linarith only [hs]]
  module

lemma real_R (ha : ‖q-r‖^2=a) (hb : ‖r-p‖^2=b) (hc : ‖p-q‖^2=c)
    (hs : u+v+w=1) (hx : x=u • p+v • q+w • r) :
    R H a b c v w = ((H+‖x-p‖^2:ℝ):ℂ) := by
  have hc' : ‖q-p‖^2=c := by rw [norm_sub_rev,hc]
  have h : 2*⟪q-p,r-p⟫ = b+c-a := by
    have e := norm_sub_sq_real (q-p) (r-p)
    rw [sub_sub_sub_cancel_right,ha,hb,hc'] at e
    linarith
  have he : ‖x-p‖^2=c*v^2+b*w^2+(b+c-a)*v*w := by
    rw [bary_eval hs hx,norm_add_sq_real,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,hc',hb,
      real_inner_smul_left,real_inner_smul_right]
    linear_combination v*w*h
  rw [he,R];push_cast;ring

lemma bary_sum {f g k T : ℝ} (ht : 0 < T)
    (hf : u=f/T) (hg : v=g/T) (hk : w=k/T) (hs : f+g+k=T)
    (he : f • (x-p) + g • (x-q) + k • (x-r)=0) :
    u+v+w=1 ∧ x=u • p+v • q+w • r := by
  subst u v w
  refine ⟨by rw [← add_div,← add_div,hs,div_self ht.ne'],?_⟩
  apply smul_right_injective E ht.ne'
  dsimp only
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',
    mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne',← hs,← sub_eq_zero]
  convert he using 1
  module

#print axioms mass_onto
end Plummer
