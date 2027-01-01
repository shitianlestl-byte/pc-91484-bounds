import PC91484

/-! The final statement, with the force written out in full. The two sets
use ordinary Euclidean norms. Set.encard counts an infinite set as ⊤. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private lemma physical_set (p q r : EuclideanSpace ℝ (Fin 3)) (h m n o : ℝ) :
    {x : EuclideanSpace ℝ (Fin 3) |
      (m / (‖x-p‖^2 + h^2)^(3/2:ℝ)) • (p-x) +
      (n / (‖x-q‖^2 + h^2)^(3/2:ℝ)) • (q-x) +
      (o / (‖x-r‖^2 + h^2)^(3/2:ℝ)) • (r-x) = 0} =
    Plummer.equilibria h m n o p q r := by
  ext x
  simp only [Set.mem_setOf_eq,Plummer.equilibria,Plummer.netForce]
  rw [norm_sub_rev x p,norm_sub_rev x q,norm_sub_rev x r]

/-- The sharp upper bound for three noncollinear fixed Plummer sources.
The first part counts each real equilibrium once. The second gives a
configuration realizing seven for unit masses and unit core radius. -/
theorem three_plummer_spheres :
    (∀ (p q r : EuclideanSpace ℝ (Fin 3)) (h m n o : ℝ),
      ¬ Collinear ℝ ({p,q,r} : Set (EuclideanSpace ℝ (Fin 3))) →
      0 < h → 0 < m → 0 < n → 0 < o →
      {x : EuclideanSpace ℝ (Fin 3) |
        (m / (‖x-p‖^2 + h^2)^(3/2:ℝ)) • (p-x) +
        (n / (‖x-q‖^2 + h^2)^(3/2:ℝ)) • (q-x) +
        (o / (‖x-r‖^2 + h^2)^(3/2:ℝ)) • (r-x) = 0}.encard ≤ 7) ∧
    (∃ p q r : EuclideanSpace ℝ (Fin 3),
      ¬ Collinear ℝ ({p,q,r} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      {x : EuclideanSpace ℝ (Fin 3) |
        (1 / (‖x-p‖^2 + 1)^(3/2:ℝ)) • (p-x) +
        (1 / (‖x-q‖^2 + 1)^(3/2:ℝ)) • (q-x) +
        (1 / (‖x-r‖^2 + 1)^(3/2:ℝ)) • (r-x) = 0}.encard = 7) := by
  constructor
  · intro p q r h m n o g hp mp np op
    rw [physical_set]
    exact Plummer.at_most_seven g hp mp np op
  · refine ⟨Plummer.P,Plummer.Q,Plummer.R₀,Plummer.example_noncollinear,?_⟩
    have he := physical_set Plummer.P Plummer.Q Plummer.R₀ 1 1 1 1
    rw [one_pow] at he
    rw [he]
    exact Plummer.example_exact

#print axioms three_plummer_spheres
end
