import LowerBounds.Suffix

/-! Encode a suffix record by a base-four integer. Count the possible records. -/

namespace XorAnd

variable {n : Nat}

private def digit (u v : Bool) : Nat := 2 * u.toNat + v.toNat

private theorem digit_lt : ∀ u v : Bool, digit u v < 4 := by decide

private theorem digit_eq :
    ∀ a b c d : Bool, digit a b = digit c d → a = c ∧ b = d := by decide

def record (C : Gates n) (p : Nat) (x : BitVec n) : Nat → Nat
  | 0 => 0
  | q+1 => 4 * record C p x q + digit (C.left (p+q) x) (C.right (p+q) x)

theorem record_lt (C : Gates n) (p : Nat) (x : BitVec n) (q : Nat) :
    record C p x q < 2^(2*q) := by
  induction q with
  | zero => simp [record]
  | succ q ih =>
    rw [record, Nat.mul_succ, Nat.pow_add]
    have := digit_lt (C.left (p+q) x) (C.right (p+q) x)
    omega

theorem record_agree {C : Gates n} {p q : Nat} {a b : BitVec n}
    (eq : record C p a q = record C p b q) : Agree C p (p+q) a b := by
  induction q with
  | zero => intro j lo hi; omega
  | succ q ih =>
    rw [record, record] at eq
    have ha := digit_lt (C.left (p+q) a) (C.right (p+q) a)
    have hb := digit_lt (C.left (p+q) b) (C.right (p+q) b)
    intro j lo hi
    by_cases hj : j = p+q
    · subst j
      apply digit_eq
      omega
    · exact ih (by omega) j lo (by omega)

/-- Pigeonhole principle for initial segments of the natural numbers.
Remove the final point and close the gap in the target. -/
private theorem count (s t : Nat) (g : Nat → Nat)
    (hb : ∀ i, i < s → g i < t)
    (hi : ∀ i j, i < s → j < s → g i = g j → i = j) : s ≤ t := by
  induction s generalizing t g with
  | zero => omega
  | succ s ih =>
    have last := hb s (by omega)
    let u (i : Nat) := if g i < g s then g i else g i - 1
    have small : s ≤ t - 1 := by
      apply ih (t-1) u
      · intro i iLt
        have bound := hb i (by omega)
        have diff : g i ≠ g s := fun eq => (by
          have := hi i s (by omega) (by omega) eq
          omega)
        unfold u
        split <;> omega
      · intro i j iLt jLt e
        apply hi i j (by omega) (by omega)
        have di : g i ≠ g s := fun eq => (by
          have := hi i s (by omega) (by omega) eq
          omega)
        have dj : g j ≠ g s := fun eq => (by
          have := hi j s (by omega) (by omega) eq
          omega)
        unfold u at e
        split at e <;> split at e <;> omega
    omega

theorem countSuffix {m p d : Nat} {f : Signal n} (hf : H d f)
    (circuit : Realizes m f) (pm : p ≤ m) (pd : p ≤ n - d) :
    n ≤ 2 * (m - p) := by
  obtain ⟨C, valid, out⟩ := circuit
  have le : 2^n ≤ 2^(2*(m-p)) := by
    apply count _ _ (fun i => record C p (BitVec.ofNat n i) (m-p))
    · exact fun _ _ => record_lt _ _ _ _
    · intro i j hi hj eq
      have same := record_agree eq
      rw [Nat.add_sub_of_le pm] at same
      have e := congrArg BitVec.toNat (distinguish hf valid out pm pd same)
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using e
  exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge le (Nat.pow_lt_pow_right (by decide) h))

/-- Theorem 1. No restriction on depth or on the reuse of earlier gates. -/
theorem cutLowerBound {d m : Nat} {f : Signal n} (hd : 2 ≤ d) (dn : d ≤ n)
    (hf : H d f) (circuit : Realizes m f) : n - d + (n + 1) / 2 ≤ m := by
  have h := countSuffix hf circuit (Nat.min_le_left m (n-d)) (Nat.min_le_right m (n-d))
  omega

end XorAnd
