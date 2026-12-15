import LowerBounds.Defs

/-! Keep two chosen points when turning the prefix products into affine forms. -/

namespace XorAnd

variable {n : Nat} {C : Gates n} {A : Region n} {i m : Nat} {s : Signal n}

/-- A globally affine form agreeing with s everywhere on A. -/
def AffineOn (A : Region n) (s : Signal n) : Prop :=
  ∃ u, Affine u ∧ ∀ x, A x → s x = u x

theorem Free.affineOn (hs : Free C i s)
    (hz : ∀ j, j < i → AffineOn A (C.z j)) : AffineOn A s := by
  induction hs with
  | input h => exact ⟨_, h, fun _ _ => rfl⟩
  | prev j hj => exact hz j hj
  | add _ _ ih ik =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := ik
    refine ⟨_, .add hu hv, ?_⟩
    intro x hx
    dsimp only
    rw [eu x hx, ev x hx]

private theorem both_flip : ∀ u v w z : Bool, u ≠ w → v ≠ z → u +ᵇ v = w +ᵇ z := by
  decide

private theorem product_on_sum :
    ∀ r u v : Bool, u +ᵇ v = r → (u && v) = (if r then false else u) := by
  decide

/-- A single affine equation keeps a and b and makes the product affine.
If both bits flip, fix the XOR of the two forms. -/
theorem oneCut (a b : BitVec n) {u v : Signal n} (hu : Affine u) (hv : Affine v) :
    ∃ g w : Signal n, Affine g ∧ Affine w ∧ g a = g b ∧
      ∀ x, g x = g a → (u x && v x) = w x := by
  by_cases h : u a = u b
  · refine ⟨u, (fun x => if u a then v x else false), hu, ?_, h, ?_⟩
    · cases u a
      · exact .const false
      · exact hv
    · intro x hx
      rw [hx]
      cases u a <;> rfl
  by_cases k : v a = v b
  · refine ⟨v, (fun x => if v a then u x else false), hv, ?_, k, ?_⟩
    · cases v a
      · exact .const false
      · exact hu
    · intro x hx
      rw [hx, Bool.and_comm]
      cases v a <;> rfl
  refine ⟨_, (fun x => if u a +ᵇ v a then false else u x),
    .add hu hv, ?_, both_flip _ _ _ _ h k, ?_⟩
  · cases (u a +ᵇ v a)
    · exact hu
    · exact .const false
  · intro x hx
    exact product_on_sum _ _ _ hx

/-- After p gates, at most p independent equations have been imposed. -/
theorem preservePair (valid : Valid C m) (a b : BitVec n) (p : Nat) (hp : p ≤ m) :
    ∃ A : Region n, Flat p A ∧ A a ∧ A b ∧ ∀ j, j < p → AffineOn A (C.z j) := by
  induction p with
  | zero => exact ⟨_, .univ, trivial, trivial, fun j hj => by omega⟩
  | succ p ih =>
    obtain ⟨A, hA, ha, hb, hz⟩ := ih (by omega)
    obtain ⟨hl, hr⟩ := valid p hp
    obtain ⟨u, hu, eu⟩ := hl.affineOn hz
    obtain ⟨v, hv, ev⟩ := hr.affineOn hz
    obtain ⟨g, w, hg, hw, eq, prod⟩ := oneCut a b hu hv
    refine ⟨_, .cut (g a) hA hg, ⟨ha, rfl⟩, ⟨hb, eq.symm⟩, ?_⟩
    intro j hj
    by_cases h : j = p
    · subst j
      refine ⟨w, hw, ?_⟩
      intro x hx
      unfold Gates.z
      rw [eu x hx.1, ev x hx.1]
      exact prod x hx.2
    · obtain ⟨t, ht, et⟩ := hz j (by omega)
      exact ⟨t, ht, fun x hx => et x hx.1⟩

end XorAnd
