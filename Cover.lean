import Std

/- A kernel-checked exclusion of the joint dyadic tree. The tables are
   recomputed by scalene.py. A path witnesses a hypothetical exception
   in one child at every depth, with compatible mass intervals and none
   of the single-projection certificates applying. -/
namespace MassCover
abbrev Cell := Nat × Nat × Nat
abbrev Row := List Nat × List Nat × List Nat

def nextCells (t : Cell) : List Cell :=
  let (a,b,c) := t
  [ (2*a, 2*b, 2*c), (2*a, 2*b, 2*c+1),
    (2*a, 2*b+1, 2*c), (2*a, 2*b+1, 2*c+1),
    (2*a+1, 2*b, 2*c), (2*a+1, 2*b, 2*c+1),
    (2*a+1, 2*b+1, 2*c), (2*a+1, 2*b+1, 2*c+1) ]

def possible (d : Nat) (r : Row) (t : Cell) : Bool :=
  let (x,y,z) := t
  !(r.1.contains x || r.2.1.contains y || r.2.2.contains z) &&
  decide (x*y*z ≤ (d-x)*(d-y)*(d-z)) &&
  decide ((d-1-x)*(d-1-y)*(d-1-z) ≤ (x+1)*(y+1)*(z+1))

def seek (d : Nat) (t : Cell) : List Row → Bool
  | [] => true
  | row :: rest => (nextCells t).any (fun u => possible (2*d) row u && seek (2*d) u rest)

inductive Path : Nat → Cell → List Row → Prop where
  | leaf (d t) : Path d t []
  | extend {d t u row rest} (step : u ∈ nextCells t) (ok : possible (2*d) row u = true)
      (tail : Path (2*d) u rest) : Path d t (row :: rest)

theorem found {d t rows} (p : Path d t rows) : seek d t rows = true := by
  induction p with
  | leaf => rfl
  | @extend d t u row rest step ok tail ih =>
    rw [seek, List.any_eq_true]
    exact ⟨u, step, by simp [ok, ih]⟩

def cleared : List Row := [
  ([], [], []),
  ([], [], []),
  ([1, 2, 5, 6], [1, 2, 5, 6], [1, 2, 5, 6]),
  ([0, 1, 6, 9, 14, 15], [0, 1, 6, 9, 14, 15], [0, 1, 6, 9, 14, 15]),
  ([17], [17], [14]),
  ([28, 29], [28, 29], [32, 34, 35]),
  ([60, 61, 66, 67], [60, 61, 67], [60, 63, 67]),
  ([124, 126, 127, 128, 131], [124, 126, 127, 128, 131], [122, 125, 133]),
  ([250, 258, 259, 261], [250, 258, 259, 261, 266, 267], [265]),
  ([502], [502], [492, 499, 528]),
  ([1007, 1040, 1041, 1043], [1007, 1040, 1041, 1043], [986, 989, 990, 1059]),
  ([2012, 2085], [2012, 2085], [1976, 1977, 2116, 2117]),
  ([], [], [3948, 3950, 3951]),
  ([8336, 8337, 8339], [8336, 8339], [7898]),
  ([16677], [16674, 16677], [15798]),
  ([33352], [33350, 33353], [31599]),
  ([], [66702, 66703, 66705], [63196]),
  ([133412, 133414, 133415], [133409], []),
  ([266826], [266817], [252788, 252789, 252791]),
  ([533654], [533632], [505580]),
  ([], [], [1011163]),
  ([2134621, 2134622, 2134623], [2134532, 2134535], [2022324]),
  ([4269240], [4269066, 4269068, 4269069], [4044651]),
  ([8538482], [8538134], [8089301]),
  ([17076966], [17076270], [16178600])
]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem noPath : ¬ Path 1 (0,0,0) cleared := by
  intro path
  have result : seek 1 (0,0,0) cleared = false := by decide
  have h := found path
  rw [result] at h
  contradiction

#print axioms found
#print axioms noPath
end MassCover

