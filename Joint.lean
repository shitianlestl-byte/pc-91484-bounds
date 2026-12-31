import Std
/- Discrete implications of the analytic lemmas. No axioms beyond Lean core. -/
namespace Joint
inductive Event where
  | up
  | down
  | touch
deriving DecidableEq

/- At a zero, G either crosses strictly upwards, crosses strictly downwards,
   or has a local maximum of value zero. The third case corresponds to D=0.
   If D has only downward crossings, later events obey the order below. -/
def ordered (x y : Event) : Prop := x = .up ∨ y = .down
def neighbours (x y : Event) : Prop := (x = .up ↔ y = .down)

theorem twoAtMost (x y z : Event) (xy : ordered x y) (yz : ordered y z)
    (ab : neighbours x y) (bc : neighbours y z) : False := by
  cases x <;> cases y <;> cases z <;> simp_all [ordered, neighbours]

theorem twoSimple (x y : Event) (xy : ordered x y) (nb : neighbours x y) :
    x = .up ∧ y = .down := by
  cases x <;> cases y <;> simp_all [ordered, neighbours]

/- The first group joins the all-low arc to the single-high arc.
   l and h count only open-arc roots. eq records the common endpoint.
   The endpoint being lower than the target rules out three simple interior
   crossings on the high arc. The remaining hypotheses come from Rolle. -/
theorem firstGroup (l h eq : Nat)
    (below : (l = 1 ∧ eq = 0 ∧ h ≤ 2) ∨
             (l = 0 ∧ eq = 1 ∧ h + 1 ≤ 3) ∨
             (l = 0 ∧ eq = 0 ∧ h ≤ 3)) : l + h + eq ≤ 3 := by omega

/- On the other three groups the high-first-coordinate arc has only upward
   crossings and the low-first-coordinate arc has no second positive peak. -/
theorem otherGroup (l h eq : Nat)
    (endpoint : (h = 0 ∧ eq = 0 ∧ l ≤ 2) ∨
                (h = 0 ∧ eq = 1 ∧ l ≤ 1) ∨
                (h ≤ 1 ∧ eq = 0 ∧ l ≤ 1)) : l + h + eq ≤ 2 := by omega

/- Unique largest mass. Each pair of branches shares a simple endpoint. -/
theorem equilateral (n a b c d : Nat)
    (cover : n ≤ a + b + c + d) (ha : a ≤ 3) (hb : b ≤ 2) (hc : c ≤ 2)
    (hd : d ≤ 2) (threshold : a ≤ 1 ∨ d = 0) : n ≤ 7 := by omega

/- Two tied largest masses. Each sign reversal pairs two half-arcs.
   b counts both interiors and the even endpoint with its order. -/
theorem evenArc (b i e : Nat) (total : b = 2*i+e)
    (cases' : (e=0 ∧ i≤2) ∨ (e=2 ∧ i≤1) ∨ (e≤4 ∧ i=0)) : b ≤ 4 := by omega

theorem twoTied (n a b c d : Nat) (cover : n ≤ a+b+c+d)
    (ha : a≤1) (hb : b≤4) (hc : c≤2) (hd : d≤2)
    (threshold : b≤2 ∨ d=0) : n ≤ 7 := by omega

theorem threeTied (n a b c d e : Nat) (cover : n ≤ a+b+c+d+e)
    (limits : (a=0 ∧ b≤3 ∧ c≤3 ∧ d≤1 ∧ e=0) ∨
              (a≤1 ∧ b≤6 ∧ c=0 ∧ d=0 ∧ e=0) ∨
              (a=0 ∧ b≤3 ∧ c=0 ∧ d=0 ∧ e=4)) : n ≤ 7 := by omega

/- The reflected parameter t-1 has order two in q-1, including at an
   intersection of the axis and the other branch. -/
theorem reflected (n axis outside endOrder stationary : Nat)
    (cover : n ≤ axis + 2*outside + 2*endOrder)
    (ax : axis ≤ 3) (rolle : outside + endOrder ≤ stationary + 1)
    (one : stationary ≤ 1) : n ≤ 7 := by omega

/- The physical curve has one end at the third vertex and at most three ends
   on the opposite side including multiplicities. Critical points on the level
   consume incidences on both sides, even for an isolated vertex. -/
theorem physical (n t r b edge : Nat)
    (ends : 2*n + 2*b ≤ 2*r + 1 + edge) (cut : t ≤ b)
    (boundary : edge ≤ 3) (budget : r ≤ 5) : n + t ≤ 7 := by omega

theorem sixthSingular (n t r b edge : Nat)
    (ends : 2*n + 2*b ≤ 2*r + 1 + edge) (cut : t < b)
    (boundary : edge ≤ 3) (budget : r ≤ 6) : n + t ≤ 7 := by omega

theorem sixthRegular (n j r edge : Nat)
    (ends : 2*n ≤ 2*r + 1 + edge) (odd : n = 2*j+1)
    (boundary : edge ≤ 3) (budget : r ≤ 6) : n ≤ 7 := by omega

theorem sixthSmooth (n l h : Nat) (both : 2*n ≤ l+h)
    (lo : l ≤ 7) (hi : h ≤ 7) : n ≤ 7 := by omega

theorem removeExterior (all outside inside : Nat) (a : all ≤ 10) (o : 4 ≤ outside)
    (m : inside + outside ≤ all) : inside ≤ 6 := by omega

theorem strips (total inside p q r : Nat) (cap : total ≤ 10)
    (lo : p≥1) (mid : q≥1) (hi : r≥3)
    (orders : inside + p + q + r ≤ total) : inside ≤ 5 := by omega

theorem ordinary (total inside p q : Nat) (cap : total ≤ 8)
    (lo : p≥1) (hi : q≥1)
    (orders : inside + p + q ≤ total) : inside ≤ 6 := by omega

#print axioms twoAtMost
#print axioms twoSimple
#print axioms firstGroup
#print axioms otherGroup
#print axioms equilateral
#print axioms evenArc
#print axioms twoTied
#print axioms threeTied
#print axioms reflected
#print axioms physical
#print axioms sixthSingular
#print axioms sixthRegular
#print axioms sixthSmooth
#print axioms removeExterior
#print axioms ordinary
#print axioms strips
end Joint
