import Std
namespace IsoBound

/- A half triangle has one base boundary, one equal-leg boundary and the
   symmetry axis. Cutting at a stationary point or a zero of the log
   mass ratio can create at most two additional ends. -/
structure Data where
  base : Nat
  leg : Nat
  axis : Nat
  stationary : Nat
  zero : Nat

def Data.ends (c : Data) : Nat :=
  c.base + c.leg + c.axis + 2*c.stationary + 2*c.zero

structure Ordinary (c : Data) : Prop where
  base : c.base ≤ 1
  leg : c.leg ≤ 2
  axis : c.axis ≤ 3
  zero : c.zero ≤ 1

inductive Region (c : Data) : Prop where
  | small (a : c.stationary ≤ 2)
  | fewAxis (a : c.stationary ≤ 3) (b : c.axis ≤ 1)
  | noLeg (a : c.stationary ≤ 3) (b : c.leg = 0)
  | large (a : c.stationary ≤ 4) (b : c.base = 0)
          (d : c.axis ≤ 2) (e : c.zero = 0)

theorem twelve {c : Data} (u : Ordinary c) (v : Region c) : c.ends ≤ 12 := by
  rcases u with ⟨h,i,j,k⟩
  unfold Data.ends
  cases v <;> omega

theorem sixteen {c : Data} (u : Ordinary c) (v : c.stationary ≤ 4) :
    c.ends ≤ 16 := by
  rcases u with ⟨h,i,j,k⟩
  unfold Data.ends
  omega

/- Each arc has one strict sign of the first log ratio. On a strictly
   monotone arc only one of the two reflected levels can be hit. -/
structure Arc where
  plus : Nat
  minus : Nat
  uniquePlus : plus ≤ 1
  uniqueMinus : minus ≤ 1
  oneSign : plus = 0 ∨ minus = 0

def hits : List Arc → Nat
  | [] => 0
  | a :: rest => a.plus + a.minus + hits rest

theorem hitBound (arcs : List Arc) : hits arcs ≤ arcs.length := by
  induction arcs with
  | nil => simp [hits]
  | cons a rest ih =>
    have x := a.uniquePlus
    have y := a.uniqueMinus
    have z := a.oneSign
    simp only [hits, List.length_cons]
    omega

/- On each of the two mass-ratio graphs, Rolle consumes one
   stationary point between consecutive solutions. A regular target
   has signed count +1. -/
theorem seven (c : Data) (u : Ordinary c) (v : Region c)
    (a : List Arc) (positive negative left right : Nat)
    (ends : 2*a.length ≤ c.ends) (count : left+right ≤ hits a)
    (rolle : positive+negative ≤ left+right+2)
    (degree : positive=negative+1) : positive+negative ≤ 7 := by
  have h := twelve u v
  have z := hitBound a
  omega

theorem nine (c : Data) (u : Ordinary c) (v : c.stationary ≤ 4)
    (a : List Arc) (positive negative left right : Nat)
    (ends : 2*a.length ≤ c.ends) (count : left+right ≤ hits a)
    (rolle : positive+negative ≤ left+right+2)
    (degree : positive=negative+1) : positive+negative ≤ 9 := by
  have h := sixteen u v
  have z := hitBound a
  omega

theorem twoLevels (points lo hi bound : Nat)
    (localOrder : 2*points ≤ lo+hi) (below : lo ≤ bound) (above : hi ≤ bound) :
    points ≤ bound := by omega

/- Compare exp(m) to the same rational threshold on two distinct
   stationary neighborhoods. The lower maximum or the higher minimum has
   two unused incidences according to which side the target takes. -/
theorem separated (c : Data) (u : Ordinary c)
    (axis : c.axis ≤ 1) (v : c.stationary ≤ 4)
    (positive negative stationary unused : Nat)
    (side : Bool)
    (below : side = true → unused ≥ 2) (above : side = false → unused ≥ 2)
    (ends : 2*stationary + unused ≤ c.ends)
    (rolle : positive+negative ≤ stationary+2)
    (degree : positive=negative+1) : positive+negative ≤ 7 := by
  rcases u with ⟨a,b,d,e⟩
  unfold Data.ends at ends
  cases side <;> simp_all <;> omega

#print axioms twelve
#print axioms sixteen
#print axioms hitBound
#print axioms seven
#print axioms nine
#print axioms twoLevels
#print axioms separated
end IsoBound
