import LowerBounds.Cut

/-!
The six-bit example. To test H we use a short spanning argument independent
of the hyperplane enumeration in verify.py. For either value of each nonzero
derivative, its level set contains a pair at each of six spanning separations.
-/

namespace XorAnd
namespace Example

abbrev X := BitVec 6

def s (x : X) : Bool :=
  (x.getLsbD 1 +ᵇ x.getLsbD 2) && (x.getLsbD 3 +ᵇ x.getLsbD 5)
def t (x : X) : Bool := x.getLsbD 0 && (x.getLsbD 1 +ᵇ s x)
def u (x : X) : Bool := x.getLsbD 3 && (x.getLsbD 2 +ᵇ s x)
def six (x : X) : Bool := (x.getLsbD 4 +ᵇ u x) && (x.getLsbD 5 +ᵇ t x +ᵇ u x)

def circuit : Gates 6 where
  left
    | 0 => fun x => x.getLsbD 1 +ᵇ x.getLsbD 2
    | 1 => fun x => x.getLsbD 0
    | 2 => fun x => x.getLsbD 3
    | _ => fun x => x.getLsbD 4 +ᵇ u x
  right
    | 0 => fun x => x.getLsbD 3 +ᵇ x.getLsbD 5
    | 1 => fun x => x.getLsbD 1 +ᵇ s x
    | 2 => fun x => x.getLsbD 2 +ᵇ s x
    | _ => fun x => x.getLsbD 5 +ᵇ t x +ᵇ u x

private theorem coord (j : Nat) (i : Fin 6) :
    Free circuit j (fun x => x.getLsbD i.val) := .input (.bit i)

theorem sixUpper : Realizes 4 six := by
  refine ⟨circuit, ?_, .prev 3 (by decide)⟩
  intro i hi
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl
  · exact ⟨.add (coord 0 1) (coord 0 2), .add (coord 0 3) (coord 0 5)⟩
  · exact ⟨coord 1 0, .add (coord 1 1) (.prev 0 (by decide))⟩
  · exact ⟨coord 2 3, .add (coord 2 2) (.prev 0 (by decide))⟩
  · exact ⟨.add (coord 3 4) (.prev 2 (by decide)),
      .add (.add (coord 3 5) (.prev 1 (by decide))) (.prev 2 (by decide))⟩

def derivative (v x : X) : Bool := six x +ᵇ six (x ^^^ v)

def basis : List X := [1, 2, 4, 10, 36, 50]

def pairTest (v : X) (r : Bool) (e : X) : Bool :=
  (List.range 64).any fun i =>
    let x := BitVec.ofNat 6 i
    (derivative v x == r) && (derivative v (x ^^^ e) == r)

def test (v : X) : Bool :=
  (v == 0) || (basis.all (pairTest v false) && basis.all (pairTest v true))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 64).all (fun i => test (BitVec.ofNat 6 i)) = true := by
  decide +kernel

private theorem reencode (x : X) : BitVec.ofNat 6 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem levelPairs (v : X) (hv : v ≠ 0) (r : Bool) (e : X) (he : e ∈ basis) :
    ∃ x, derivative v x = r ∧ derivative v (x ^^^ e) = r := by
  have lt : v.toNat < 64 := v.isLt
  have h := List.all_eq_true.mp checked v.toNat (List.mem_range.mpr lt)
  change test (BitVec.ofNat 6 v.toNat) = true at h
  rw [reencode] at h
  simp only [test, Bool.or_eq_true, beq_iff_eq, hv, false_or, Bool.and_eq_true] at h
  have ok : pairTest v r e = true := by
    cases r
    · exact List.all_eq_true.mp h.1 e he
    · exact List.all_eq_true.mp h.2 e he
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp ok
  exact ⟨BitVec.ofNat 6 i, by simpa using hi⟩

/-- Clear bits in the order 4,5,3,2,1,0 using the six listed separations. -/
def step (x : X) (i : Nat) (e : X) := if x.getLsbD i then x ^^^ e else x

def clear (x : X) :=
  step (step (step (step (step (step x 4 50) 5 36) 3 10) 2 4) 1 2) 0 1

private theorem clear_all (x : X) : clear x = 0 := by
  have h : (List.range 64).all (fun i => clear (BitVec.ofNat 6 i) == 0) = true := by
    decide +kernel
  have lt : x.toNat < 64 := x.isLt
  have eq := List.all_eq_true.mp h x.toNat (List.mem_range.mpr lt)
  change (clear (BitVec.ofNat 6 x.toNat) == 0) = true at eq
  rw [reencode] at eq
  exact beq_iff_eq.mp eq

theorem span {g : Signal 6} (h : ∀ e ∈ basis, ∀ x, g (x ^^^ e) = g x)
    (x : X) : g x = g 0 := by
  have move (y : X) (i : Nat) (e : X) (he : e ∈ basis) : g (step y i e) = g y := by
    unfold step
    split
    · exact h e he y
    · rfl
  have eq : g (clear x) = g x := by
    unfold clear
    rw [move _ 0 1 (by decide), move _ 1 2 (by decide), move _ 2 4 (by decide),
        move _ 3 10 (by decide), move _ 5 36 (by decide), move _ 4 50 (by decide)]
  rw [clear_all] at eq
  exact eq.symm

/-- Each derivative takes both values on every nonempty affine hyperplane.
The constant form covers the entire cube as well. -/
theorem hits (v : X) (hv : v ≠ 0) (r : Bool) {g : Signal 6} (hg : Affine g) (a : X) :
    ∃ x, g x = g a ∧ derivative v x = r := by
  apply Classical.byContradiction
  intro none
  have miss (x : X) (hx : derivative v x = r) : g x ≠ g a :=
    fun eq => none ⟨x, eq, hx⟩
  have same : ∀ e ∈ basis, ∀ x, g (x ^^^ e) = g x := by
    intro e he x
    obtain ⟨y, hy, hz⟩ := levelPairs v hv r e he
    have eq : g y = g (y ^^^ e) := by
      have h₁ := miss _ hy
      have h₂ := miss _ hz
      exact (by decide : ∀ b c d : Bool, b ≠ d → c ≠ d → b = c) _ _ _ h₁ h₂
    have inv := (hg.diff (A := fun _ => True) (a := y) (b := y ^^^ e)).invariant
      eq (x := x) trivial
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc y y, BitVec.xor_self, BitVec.zero_xor] at inv
    exact inv
  obtain ⟨y, hy, _⟩ := levelPairs v hv r 1 (by decide)
  exact miss y hy ((span same y).trans (span same a).symm)

private theorem single {k : Nat} {A : Region 6} (hA : Flat k A) (hk : k ≤ 1) :
    ∃ g : Signal 6, Affine g ∧ ∃ c, ∀ x, A x ↔ g x = c := by
  cases hA with
  | univ => exact ⟨_, .const true, true, fun _ => by simp⟩
  | @cut k B g r hB hg =>
    have h0 : k = 0 := by omega
    subst k
    cases hB
    exact ⟨g, hg, r, fun _ => by simp⟩

theorem sixHasH : H 5 six := by
  intro k hk A hA a b ha _ ne
  obtain ⟨g, hg, c, eq⟩ := single hA hk
  have hv : a ^^^ b ≠ 0 := by
    intro h
    have h' := congrArg (fun y => a ^^^ y) h
    exact ne (by simpa [← BitVec.xor_assoc] using h'.symm)
  obtain ⟨x, hx, diff⟩ := hits _ hv (!(six a +ᵇ six b)) hg a
  refine ⟨x, (eq x).mpr (hx.trans ((eq a).mp ha)), ?_⟩
  unfold derivative at diff
  rw [BitVec.xor_assoc, diff]
  simp

theorem sixExact : Realizes 4 six ∧ ∀ m, Realizes m six → 4 ≤ m :=
  ⟨sixUpper, fun _ h => cutLowerBound (by decide) (by decide) sixHasH h⟩

end Example
end XorAnd
