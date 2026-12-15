import LowerBounds.Restrict

/-! A collision of the actual input records forces a constant difference. -/

namespace XorAnd

variable {n : Nat} {C : Gates n} {A : Region n} {a b : BitVec n} {i p m : Nat}
  {f : Signal n}

/-- The derivative with direction a XOR b has the same value as at a. -/
def ConstantDiff (A : Region n) (a b : BitVec n) (f : Signal n) : Prop :=
  ∀ x, A x → f x +ᵇ f (x ^^^ a ^^^ b) = f a +ᵇ f b

private theorem xor_distrib :
    ∀ r s t u : Bool, (r +ᵇ s) +ᵇ (t +ᵇ u) = (r +ᵇ t) +ᵇ (s +ᵇ u) := by
  decide

theorem ConstantDiff.add {g : Signal n} (hf : ConstantDiff A a b f)
    (hg : ConstantDiff A a b g) : ConstantDiff A a b (fun x => f x +ᵇ g x) := by
  intro x hx
  dsimp only
  rw [xor_distrib, hf x hx, hg x hx, xor_distrib]

private theorem xor_three :
    ∀ x a b : Bool, x +ᵇ ((x +ᵇ a) +ᵇ b) = a +ᵇ b := by decide

theorem Affine.diff (hf : Affine f) : ConstantDiff A a b f := by
  induction hf with
  | const c => exact fun _ _ => rfl
  | bit i =>
    intro x _
    simp only [BitVec.getLsbD_xor]
    exact xor_three _ _ _
  | add _ _ ih ik => exact ih.add ik

theorem Flat.translate (h : Flat p A) (ha : A a) (hb : A b) {x} (hx : A x) :
    A (x ^^^ a ^^^ b) := by
  induction h with
  | univ => trivial
  | @cut k B g r _ hg ih =>
    refine ⟨ih ha.1 hb.1 hx.1, ?_⟩
    have e := hg.diff (A := B) (a := a) (b := b) x hx.1
    rw [hx.2, ha.2, hb.2] at e
    exact (by decide : ∀ u v : Bool, u +ᵇ v = u +ᵇ u → v = u) _ _ e

theorem AffineOn.diff (h : Flat p A) (ha : A a) (hb : A b) (hf : AffineOn A f) :
    ConstantDiff A a b f := by
  obtain ⟨g, hg, eg⟩ := hf
  intro x hx
  rw [eg x hx, eg _ (h.translate ha hb hx), eg a ha, eg b hb]
  exact hg.diff x hx

theorem Free.diff (hf : Free C i f)
    (hz : ∀ j, j < i → ConstantDiff A a b (C.z j)) : ConstantDiff A a b f := by
  induction hf with
  | input h => exact h.diff
  | prev j hj => exact hz j hj
  | add _ _ ih ik => exact ih.add ik

private theorem eq_of_xor :
    ∀ x y z : Bool, x +ᵇ y = z +ᵇ z → y = x := by decide

theorem ConstantDiff.invariant (hf : ConstantDiff A a b f) (he : f a = f b)
    {x} (hx : A x) : f (x ^^^ a ^^^ b) = f x := by
  have h := hf x hx
  rw [he] at h
  exact eq_of_xor _ _ _ h

def Agree (C : Gates n) (p m : Nat) (a b : BitVec n) : Prop :=
  ∀ j, p ≤ j → j < m → C.left j a = C.left j b ∧ C.right j a = C.right j b

/-- The suffix inputs have constant differences, even when they are nonlinear
on A. Equality at the colliding pair makes both differences zero. -/
theorem suffixDiff (valid : Valid C m) (out : Free C m f)
    (h : Flat p A) (ha : A a) (hb : A b)
    (pre : ∀ j, j < p → AffineOn A (C.z j)) (same : Agree C p m a b) :
    ConstantDiff A a b f := by
  apply out.diff
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : i < p
    · exact (pre i early).diff h ha hb
    have prev : ∀ j, j < i → ConstantDiff A a b (C.z j) :=
      fun j hj => ih j hj (by omega)
    obtain ⟨hl, hr⟩ := valid i hi
    obtain ⟨el, er⟩ := same i (by omega) hi
    intro x hx
    unfold Gates.z
    rw [(hl.diff prev).invariant el hx, (hr.diff prev).invariant er hx, el, er]
    simp

theorem distinguish {d : Nat} (hf : H d f) (valid : Valid C m) (out : Free C m f)
    (pm : p ≤ m) (pd : p ≤ n - d) (same : Agree C p m a b) : a = b := by
  obtain ⟨A, h, ha, hb, pre⟩ := preservePair valid a b p pm
  apply Classical.byContradiction
  intro ne
  obtain ⟨x, hx, different⟩ := hf p pd A h a b ha hb ne
  exact different (suffixDiff valid out h ha hb pre same x hx)

end XorAnd
