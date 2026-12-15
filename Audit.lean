import LowerBounds

/-!
Check the exact signatures separately from the proof files. Each of the
following names must also occur in the dependency report reviewed by scripts/check.py.
-/

open XorAnd

example {n d m : Nat} {f : BitVec n → Bool}
    (hd : 2 ≤ d) (dn : d ≤ n) (h : H d f) (c : Realizes m f) :
    n - d + (n+1)/2 ≤ m := cutLowerBound hd dn h c

example {n d m : Nat} {f : BitVec n → Bool}
    (hd : 2 ≤ d) (dn : d ≤ n) (h : TranslationBound d f) (c : Realizes m f) :
    3*n ≤ 2*m + 2*d := translationLowerBound hd dn h c

example {n d m : Nat} {f : BitVec n → Bool}
    (hd : 2 ≤ d) (small : 6*d ≤ n) (h : TranslationBound d f) (c : Realizes m f) :
    4*n ≤ 3*m := factorFourThirds hd small h c

example (F : (n : Nat) → BitVec n → Bool) (C n₀ : Nat) (pos : 1 ≤ C)
    (h : ∀ n, n₀ ≤ n → PairTest (C*(n.log2+1)) (F n)) :
    ∃ N, ∀ n, N ≤ n → ∀ m, Realizes m (F n) →
      3*n ≤ 2*m + 2*(C*(n.log2+1)) ∧ 4*n ≤ 3*m :=
  familyLowerBound F C n₀ pos h

example : H 5 Example.six := Example.sixHasH
example : Realizes 4 Example.six ∧ ∀ m, Realizes m Example.six → 4 ≤ m := Example.sixExact

example (J : List (List Nat)) (sub : J.Sublist Blocks.blocks) :
    ∃ a h, a < 29 ∧ 0 < h ∧ h < 29 ∧ (Blocks.progression a h).Nodup ∧
      6 + J.length ≤ Blocks.intersects J a h := Blocks.rankWitnesses J sub

example (S : List Nat) (pick : Blocks.Picks Blocks.blocks S) (i : Nat) (start : i < 29) :
    (∀ j : Nat, j < 4 → (i+j)%29 ∉ (4 :: 28 :: S)) ↔ i = 0 :=
  Blocks.windows S pick i start

#print axioms XorAnd.cutLowerBound
#print axioms XorAnd.translationLowerBound
#print axioms XorAnd.factorFourThirds
#print axioms XorAnd.familyLowerBound
#print axioms XorAnd.Example.sixHasH
#print axioms XorAnd.Example.sixExact
#print axioms XorAnd.Blocks.rankWitnesses
#print axioms XorAnd.Blocks.windows
