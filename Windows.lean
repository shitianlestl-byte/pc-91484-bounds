import Std
namespace MassWindows

def children (p : Nat) := [2*p,2*p+1]

def openPath (p : Nat) : List (List Nat) → Bool
  | [] => true
  | row :: tail => (children p).any (fun q => !(row.contains q) && openPath q tail)

inductive Hole : Nat → List (List Nat) → Prop where
  | leaf (p) : Hole p []
  | next {p q row rest} (child : q ∈ children p) (miss : q ∉ row)
      (h : Hole q rest) : Hole p (row :: rest)

theorem detect {p cover} (h : Hole p cover) : openPath p cover = true := by
  induction h with
  | leaf => rfl
  | @next p q row rest child miss h ih =>
    rw [openPath, List.any_eq_true]
    exact ⟨q,child,by simp [miss, ih]⟩

def tables : List (List (List Nat)) := [[[], [7], [12, 13], [22, 23], [32, 34, 36, 37, 41], [67, 70, 71, 76, 77, 78, 79, 80, 85, 87], [133, 163], [264, 265, 324, 325, 337, 346], [672, 673, 677, 678, 679, 689, 695], [1352], [2707, 2753, 2755, 2765, 2767], [5412, 5413, 5504, 5505, 5508, 5520, 5521, 5523, 5525, 5526, 5527, 5528, 5529, 5532, 5533, 5554, 5558, 5559], [11019, 11045, 11048, 11105, 11111], [22036, 22088, 22089, 22098, 22212, 22214, 22226, 22227], [44074, 44075, 44419, 44440, 44441, 44449, 44451, 44458, 44461], [88396, 88397, 88398, 88399, 88832, 88833, 88834, 88835, 88836, 88852, 88853, 88854, 88855, 88860, 88861, 88862, 88863, 88884, 88885, 88886, 88887, 88896, 88900, 88913, 88915, 88919, 88921, 88924, 88925, 88926, 88927], [177837, 177841], [355349, 355351, 355589, 355591, 355650], [710696, 711210, 711211, 711296, 711298, 711303, 711312, 711314, 711315, 711345, 711360, 711362, 711363], [1421394, 1421395, 1421400, 1421401, 1421402, 1421403, 1422352, 1422353, 1422354, 1422355, 1422360, 1422361, 1422362, 1422416, 1422418, 1422424, 1422425, 1422426, 1422428, 1422430, 1422594, 1422595, 1422598, 1422599, 1422604, 1422605, 1422626, 1422627, 1422632, 1422633, 1422634, 1422635, 1422636, 1422637, 1422638, 1422639, 1422689, 1422692, 1422693, 1422694, 1422695, 1422722, 1422723], [2844727, 2844855, 2844859, 2844863, 2845376, 2845377], [5689452, 5689670, 5689709, 5689725], [11378907, 11379416, 11379417, 11379433, 11379435], [22757812, 22757813, 22758672, 22758673, 22758674, 22758675, 22758676, 22758677, 22758678, 22758679, 22758684, 22758685, 22758686, 22758687, 22758704, 22758705, 22758706, 22758707, 22758708, 22758709, 22758710, 22758711, 22758712, 22758713, 22758714, 22758715, 22758716, 22758717, 22758718, 22758719, 22758864, 22758865, 22758868, 22758869, 22758896, 22758897, 22758898, 22758899]], [[3], [], [9, 11], [17, 21], [40], [64, 65, 66, 67, 82, 83]]]

set_option maxHeartbeats 1200000 in
theorem checked : tables.all (fun t => !(openPath 1 t)) = true := by decide

theorem complete {cover} (h : cover ∈ tables) : ¬ Hole 1 cover := by
  intro hole
  have a := List.all_eq_true.mp checked cover h
  simp [detect hole] at a

/- A transverse crossing changes the sign of the Jacobian. -/
inductive Flips : Bool → Nat → Bool → Prop where
  | stop (s) : Flips s 0 s
  | step {s n t} (h : Flips s n t) : Flips s (n+1) (!t)

theorem parity {s t : Bool} {n : Nat} (h : Flips s n t) :
    n % 2 = if s = t then 0 else 1 := by
  induction h with
  | stop => simp
  | @step n t h ih =>
    cases s <;> cases t <;> simp at ih ⊢ <;> omega

theorem reflectedSeven {i j left right : Nat}
    (first : Flips true i true)
    (second : Flips false j true ∨ (j = 0 ∧ right = 0))
    (proj1 : i ≤ 5) (proj2 : j ≤ 2)
    (rolle1 : left ≤ i+1) (rolle2 : right ≤ j+1) :
    left+right ≤ 7 := by
  have h := parity first
  simp at h
  rcases second with h2 | h2
  · have h3 := parity h2
    simp at h3
    omega
  · omega

#print axioms detect
#print axioms checked
#print axioms complete
#print axioms parity
#print axioms reflectedSeven
end MassWindows
