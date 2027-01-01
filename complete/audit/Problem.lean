import PlummerSeven

/-! A statement check against the three-term indexed sum. This file
uses the final theorem only. It does not invoke the internal definitions
of the force, configurations, or root count. -/
open Set
set_option autoImplicit false

theorem PC_91484_original
    (a : Fin 3 → EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℝ) (h : ℝ)
    (ha : ¬Collinear ℝ (Set.range a)) (hm : ∀ i, 0 < m i) (hh : 0 < h) :
    let Z := {x : EuclideanSpace ℝ (Fin 3) |
      (∑ i : Fin 3, (m i / (‖x - a i‖^2 + h^2)^(3/2:ℝ)) • (a i - x)) = 0}
    Z.Finite ∧ Z.ncard ≤ 7 := by
  have hset : Set.range a = ({a 0,a 1,a 2} : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rw [hset] at ha
  have bound := three_plummer_spheres.1 (a 0) (a 1) (a 2) h (m 0) (m 1) (m 2)
    ha hh (hm 0) (hm 1) (hm 2)
  dsimp only
  rw [← Set.encard_le_coe_iff_finite_ncard_le]
  simpa only [Fin.sum_univ_three,Nat.cast_ofNat] using bound

#print axioms PC_91484_original
