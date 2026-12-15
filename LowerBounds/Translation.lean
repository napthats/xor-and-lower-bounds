import LowerBounds.Cut

/-!
Finite interface to an external extractor. We use only the following two
events in its statistical guarantee: the XOR of the two output bits equals
zero, or equals one. Each has probability 1/2 in the ideal distribution.
Statistical distance at most 1/4 gives the upper bound 3/4 used here.
-/

namespace XorAnd

variable {n : Nat}

/-- The event bound for the uniform distribution on the given finite region. -/
def ThreeQuarters (A : Region n) (P : BitVec n → Bool) : Prop :=
  ∃ xs : List (BitVec n), xs.Nodup ∧ (∀ x, x ∈ xs ↔ A x) ∧
    4 * (xs.filter P).length ≤ 3 * xs.length

/-- An external hypothesis, restricted to translations within the given space. -/
def TranslationBound (d : Nat) (f : Signal n) : Prop :=
  ∀ (k : Nat), k ≤ n - d → ∀ (A : Region n), Flat k A →
    ∀ a b, A a → A b → a ≠ b → ∀ r : Bool,
      ThreeQuarters A (fun x => (f x +ᵇ f (x ^^^ a ^^^ b)) == r)

theorem TranslationBound.toH {d : Nat} {f : Signal n} (h : TranslationBound d f) :
    H d f := by
  intro k hk A hA a b ha hb ne
  obtain ⟨xs, _, covers, bound⟩ := h k hk A hA a b ha hb ne (f a +ᵇ f b)
  have pos : 0 < xs.length :=
    List.length_pos_of_mem ((covers a).mpr ha)
  apply Classical.byContradiction
  intro none
  have all : ∀ x ∈ xs, ((f x +ᵇ f (x ^^^ a ^^^ b)) == (f a +ᵇ f b)) = true := by
    intro x hx
    apply beq_iff_eq.mpr
    apply Classical.byContradiction
    exact fun bad => none ⟨x, (covers x).mp hx, bad⟩
  rw [List.filter_eq_self.mpr all] at bound
  omega

/-- The loss term in the lower bound is exactly the threshold d in this estimate. -/
theorem translationLowerBound {d m : Nat} {f : Signal n}
    (hd : 2 ≤ d) (dn : d ≤ n) (h : TranslationBound d f) (c : Realizes m f) :
    3*n ≤ 2*m + 2*d := by
  have := cutLowerBound hd dn h.toH c
  omega

theorem factorFourThirds {d m : Nat} {f : Signal n}
    (hd : 2 ≤ d) (small : 6*d ≤ n) (h : TranslationBound d f) (c : Realizes m f) :
    4*n ≤ 3*m := by
  have := translationLowerBound hd (by omega) h c
  omega

end XorAnd
