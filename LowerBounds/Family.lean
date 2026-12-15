import LowerBounds.Translation

/-!
A finite event formulation of the external statistical guarantee, and a
quantified reduction for a family at all sufficiently large input lengths.
The construction of the family and its running time are external.
-/

namespace XorAnd

variable {n : Nat}

/-- Statistical distance at most 1/4 for the pair of bits, restricted to
internal translations. For every event on two bits, count its occurrences
in the real pair and the two ideal pairs (first bit fixed to false or true).
Dividing by 4 times the sample size gives P(real) ≤ P(ideal) + 1/4.
Complements are events too. -/
def PairTest (d : Nat) (f : Signal n) : Prop :=
  ∀ (k : Nat), k ≤ n - d → ∀ (A : Region n), Flat k A →
    ∀ a b, A a → A b → a ≠ b →
      ∃ xs : List (BitVec n), xs.Nodup ∧ (∀ x, x ∈ xs ↔ A x) ∧
        ∀ E : Bool → Bool → Bool,
          4 * (xs.filter (fun x => E (f x) (f (x ^^^ a ^^^ b)))).length ≤
            2 * ((xs.filter (fun x => E false (f (x ^^^ a ^^^ b)))).length +
                 (xs.filter (fun x => E true (f (x ^^^ a ^^^ b)))).length) +
            xs.length

private theorem idealCount {α : Type} (xs : List α) (g : α → Bool) (r : Bool) :
    (xs.filter (fun x => (false +ᵇ g x) == r)).length +
    (xs.filter (fun x => (true +ᵇ g x) == r)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases r <;> cases g x <;> simp at ih ⊢ <;> omega

theorem PairTest.translation {d : Nat} {f : Signal n} (h : PairTest d f) :
    TranslationBound d f := by
  intro k hk A hA a b ha hb ne r
  obtain ⟨xs, nd, covers, distance⟩ := h k hk A hA a b ha hb ne
  refine ⟨xs, nd, covers, ?_⟩
  have e := distance (fun u v => (u +ᵇ v) == r)
  have ideal := idealCount xs (fun x => f (x ^^^ a ^^^ b)) r
  rw [ideal] at e
  omega

private theorem square_le_exp (k : Nat) (large : 4 ≤ k) : k*k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst k; decide
    have h := Nat.mul_le_mul_right k (show 4 ≤ k by omega)
    have prev := ih (by omega)
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

private theorem threshold (C n : Nat) (pos : 1 ≤ C) (big : 2^(12*C) ≤ n) :
    2 ≤ C*(n.log2 + 1) ∧ 6*(C*(n.log2 + 1)) ≤ n := by
  have hn : n ≠ 0 := by
    have := Nat.two_pow_pos (12*C)
    omega
  have lo := (Nat.le_log2 hn).mpr big
  have upper := Nat.log2_self_le hn
  have sq := square_le_exp n.log2 (by omega)
  have h₁ := Nat.mul_le_mul_right (n.log2+1) pos
  have h₂ := Nat.mul_le_mul_right n.log2 lo
  have h₃ := Nat.mul_le_mul_left C (show n.log2+1 ≤ 2*n.log2 by omega)
  rw [Nat.mul_left_comm C 2] at h₃
  rw [Nat.mul_assoc] at h₂
  omega

/-- If a single family passes the external pair test from length n₀ onward
with threshold C times the binary length, then eventually *the same family*
has both the logarithmic-loss bound and the 4/3 bound at every length. -/
theorem familyLowerBound (F : (n : Nat) → Signal n) (C n₀ : Nat) (pos : 1 ≤ C)
    (external : ∀ n, n₀ ≤ n → PairTest (C*(n.log2+1)) (F n)) :
    ∃ N, ∀ n, N ≤ n → ∀ m, Realizes m (F n) →
      3*n ≤ 2*m + 2*(C*(n.log2+1)) ∧ 4*n ≤ 3*m := by
  refine ⟨max n₀ (2^(12*C)), ?_⟩
  intro n hn m c
  obtain ⟨hd, small⟩ := threshold C n pos (by omega)
  have h := (external n (by omega)).translation
  exact ⟨translationLowerBound hd (by omega) h c, factorFourThirds hd small h c⟩

end XorAnd
