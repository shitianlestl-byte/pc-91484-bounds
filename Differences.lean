import Std
/- A sign column records zero as none, positive as some true, negative as some false.
   chain c n i B s witnesses n alternations on [i,B), starting at i with sign s.
   A column of actual forward differences satisfies Step. -/
namespace PC91484
abbrev Column := Nat → Option Bool
def Step (c d : Column) : Prop :=
  ∀ i s, c i = some s → d i ≠ some (!s) → c (i+1) = some s

def chain (c : Column) : Nat → Nat → Nat → Bool → Prop
  | 0, i, B, s => i < B ∧ c i = some s
  | n+1, i, B, s => c i = some s ∧ ∃ j, i < j ∧ chain c n j B (!s)

theorem head {c : Column} {n i B : Nat} {s : Bool} (a : chain c n i B s) :
    c i = some s := by
  cases n with
  | zero => exact a.2
  | succ => exact a.1

theorem crossing {c d : Column} (h : Step c d) {i j : Nat} {s : Bool}
    (lt : i < j) (a : c i = some s) (b : c j = some (!s)) :
    ∃ k, i ≤ k ∧ k < j ∧ d k = some (!s) := by
  apply Classical.byContradiction
  intro bad
  have same (r : Nat) (u : i ≤ r) (v : r ≤ j) : c r = some s := by
    induction r with
    | zero =>
      have e : i = 0 := by omega
      subst i
      exact a
    | succ r ih =>
      by_cases e : i = r+1
      · rw [←e]
        exact a
      exact h r s (ih (by omega) (by omega))
        (fun eq => bad ⟨r,by omega,by omega,eq⟩)
  have e := same j (by omega) (by omega)
  cases s <;> simp_all

theorem discreteRolle {c d : Column} (h : Step c d) {n i B : Nat} {s : Bool}
    (a : chain c (n+1) i B s) :
    ∃ k, i ≤ k ∧ chain d n k (B-1) (!s) := by
  induction n generalizing i s with
  | zero =>
    obtain ⟨ci,j,lt,t⟩ := a
    obtain ⟨k,ik,kj,e⟩ := crossing h lt ci (head t)
    have jb : j < B := t.1
    exact ⟨k,ik,by rw [chain]; exact ⟨by omega,e⟩⟩
  | succ n ih =>
    obtain ⟨ci,j,lt,t⟩ := a
    obtain ⟨k,ik,kj,e⟩ := crossing h lt ci (head t)
    obtain ⟨l,jl,later⟩ := ih t
    refine ⟨k,ik,?_⟩
    rw [chain]
    exact ⟨e,l,by omega,later⟩

def color (a : Int) : Option Bool :=
  if a = 0 then none else some (decide (a>0))
theorem integerStep (a : Nat → Int) :
    Step (fun i => color (a i)) (fun i => color (a (i+1)-a i)) := by
  intro i s
  cases s <;> simp [color] <;> split <;> split <;> split <;> simp_all <;> omega

theorem bounded {c d : Column} (h : Step c d) {L B r : Nat}
    (bound : ∀ k s, L ≤ k → ¬chain d (r+1) k (B-1) s) :
    ∀ i s, L ≤ i → ¬chain c (r+2) i B s := by
  intro i s li a
  obtain ⟨k,ik,t⟩ := discreteRolle h a
  exact bound k (!s) (by omega) t

#print axioms discreteRolle
#print axioms integerStep
#print axioms bounded
end PC91484
