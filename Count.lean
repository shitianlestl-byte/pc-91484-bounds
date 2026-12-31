import Std
/- PC-91484. Kernel-checked discrete parts. No analytic hypotheses are proved here. -/
namespace PC91484
abbrev Signs := Nat → Bool
def gap (a b : Bool) : Nat := if a = b then 0 else 1
def changes (d : Signs) : Nat → Nat
  | 0 => 0
  | n+1 => changes d n + gap (d n) (d (n+1))

theorem path (d : Signs) {i j : Nat} (h : i ≤ j) :
    changes d i + gap (d i) (d j) ≤ changes d j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [gap]
  | succ j ih =>
    by_cases hij : i = j+1
    · subst i
      simp [gap]
    have prev := ih (by omega)
    rw [changes]
    have triangle : gap (d i) (d (j+1)) ≤ gap (d i) (d j) + gap (d j) (d (j+1)) := by
      unfold gap
      split <;> split <;> split <;> first | omega | simp_all
    omega

theorem dip (d : Signs) {i j : Nat} (hi : d i = true) (hj : d j = true)
    (w : ∃ k, i ≤ k ∧ k ≤ j ∧ d k = false) :
    changes d i + 2 ≤ changes d j := by
  obtain ⟨k, h, h', hk⟩ := w
  have a := path d h
  have b := path d h'
  simp [gap,hi,hj,hk] at a b
  omega

structure Rules (d : Signs) : Prop where
  p7 : d 7 = true
  p10 : d 10 = true
  p26 : d 26 = true
  p29 : d 29 = true
  n1 : d 12 = false ∨ d 14 = false
  p1 : d 14 = true ∨ d 16 = true
  n2 : d 16 = false ∨ d 18 = false ∨ d 20 = false
  p2 : d 20 = true ∨ d 22 = true
  n3 : d 22 = false ∨ d 24 = false
  n4 : d 27 = false ∨ d 28 = false
  side : (d 8 = false ∨ d 9 = false) ∨
         ((d 9 = false ∨ d 14 = false) ∧ (d 9 = false ∨ d 11 = false) ∧
          (d 11 = true ∨ d 13 = true))

theorem lost (d : Signs) (r : Rules d) :
    changes d 7 + 10 ≤ changes d 29 := by
  obtain ⟨i, il, ir, pi⟩ : ∃ i, 14 ≤ i ∧ i ≤ 16 ∧ d i = true := by
    rcases r.p1 with h | h
    · exact ⟨14,by decide,by decide,h⟩
    · exact ⟨16,by decide,by decide,h⟩
  obtain ⟨j, jl, jr, pj⟩ : ∃ j, 20 ≤ j ∧ j ≤ 22 ∧ d j = true := by
    rcases r.p2 with h | h
    · exact ⟨20,by decide,by decide,h⟩
    · exact ⟨22,by decide,by decide,h⟩
  have mid := dip d pi pj (by
    rcases r.n2 with h | h | h
    · exact ⟨16,ir,by omega,h⟩
    · exact ⟨18,by omega,by omega,h⟩
    · exact ⟨20,by omega,jl,h⟩)
  have right := dip d pj r.p26 (by
    rcases r.n3 with h | h
    · exact ⟨22,jr,by decide,h⟩
    · exact ⟨24,by omega,by decide,h⟩)
  have tail := dip d r.p26 r.p29 (by
    rcases r.n4 with h | h
    · exact ⟨27,by decide,by decide,h⟩
    · exact ⟨28,by decide,by decide,h⟩)
  have first := dip d r.p10 pi (by
    rcases r.n1 with h | h
    · exact ⟨12,by decide,by omega,h⟩
    · exact ⟨14,by decide,il,h⟩)
  by_cases early : d 8 = false ∨ d 9 = false
  · have front := dip d r.p7 r.p10 (by
      rcases early with h | h
      · exact ⟨8,by decide,by decide,h⟩
      · exact ⟨9,by decide,by decide,h⟩)
    omega
  · have s := r.side.resolve_left early
    have h9 : d 9 ≠ false := fun e => early (Or.inr e)
    have n11 := s.2.1.resolve_left h9
    have p13 := s.2.2.resolve_left (by simp [n11])
    have a := dip d r.p7 p13 ⟨11,by decide,by decide,n11⟩
    have b := dip d p13 pi ⟨14,by decide,il,s.1.resolve_left h9⟩
    omega

def raw (d : Signs) (i : Nat) := if i % 2 = 0 then d i else !(d i)
theorem complementary (d : Signs) (n : Nat) :
    changes (raw d) n + changes d n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : gap (raw d n) (raw d (n+1)) + gap (d n) (d (n+1)) = 1 := by
      have par : (n%2=0 ∧ (n+1)%2=1) ∨ (n%2=1 ∧ (n+1)%2=0) := by omega
      rcases par with ⟨a,b⟩|⟨a,b⟩ <;> cases h : d n <;> cases k : d (n+1) <;>
        simp [gap,raw,a,b,h,k]
    simp only [changes]
    omega

def outer (a b c d e f g : Bool) :=
  gap a b + gap b c + gap c d + gap d e + gap e f + gap f g

theorem variation (d : Signs) (r : Rules d) (u v : Bool) :
    outer true false false true true u false +
    (changes (raw d) 29 - changes (raw d) 7) +
    outer false v true true false false true ≤ 18 := by
  have a := lost d r
  have b := complementary d 29
  have c := complementary d 7
  have l : outer true false false true true u false = 3 := by cases u <;> decide
  have h : outer false v true true false false true = 3 := by cases v <;> decide
  rw [l,h]
  omega

/- graph cut inequalities, odd degree, and two-neighbour averaging -/
theorem singular (r b t n k : Nat) (hr : r ≤ 2*k) (ht : t < b)
    (arc : 2*n + 2*b + 2 ≤ 2*r + 2) : n+t+1 ≤ 2*k := by omega
theorem regular (r n k j : Nat) (hr : r ≤ 2*k) (odd : n = 2*j+1)
    (arc : 2*n + 2 ≤ 2*r + 2) : n+1 ≤ 2*k := by omega
theorem nearby (n a b k : Nat) (left : a+1 ≤ 2*k) (right : b+1 ≤ 2*k)
    (avg : 2*n ≤ a+b) : n+1 ≤ 2*k := by omega

#print axioms variation
#print axioms singular
#print axioms regular
#print axioms nearby
end PC91484
