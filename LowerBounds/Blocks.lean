import Std

/-!
Two finite combinatorial ingredients of Proposition 3. These statements
do not import the circuit proof or assume any facts about finite fields.
-/

namespace XorAnd.Blocks

abbrev Block := List Nat
def fixed : Block := [28, 0, 1, 2, 3, 4]
def blocks : List Block :=
  [[7, 8], [10, 11], [13, 14], [15, 16, 17], [18, 19], [21, 22], [24, 25]]

def subfamilies : List Block → List (List Block)
  | [] => [[]]
  | b :: bs =>
    let rest := subfamilies bs
    rest ++ rest.map (b :: ·)

private theorem included {J bs : List Block} (h : J.Sublist bs) : J ∈ subfamilies bs := by
  induction h with
  | slnil => simp [subfamilies]
  | cons _ _ ih => exact List.mem_append_left _ ih
  | cons₂ _ _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

/-- Nine progressions suffice. The Python verifier searches all 812. -/
def candidates : List (Nat × Nat) :=
  [(19, 14), (17, 11), (21, 1), (28, 1), (0, 6), (1, 7), (1, 14), (4, 7), (8, 14)]

def progression (a h : Nat) : Block :=
  (List.range 13).map (fun j => (a + j*h) % 29)

def intersects (J : List Block) (a h : Nat) : Nat :=
  ((progression a h).filter (fun i => (fixed ++ J.flatten).contains i)).length

def enough (J : List Block) (p : Nat × Nat) : Bool :=
  decide (p.1 < 29 ∧ 0 < p.2 ∧ p.2 < 29 ∧ (progression p.1 p.2).Nodup ∧
    6 + J.length ≤ intersects J p.1 p.2)

set_option maxHeartbeats 4000000 in
private theorem checkRank :
    (subfamilies blocks).all (fun J => candidates.any (enough J)) = true := by
  decide +kernel

theorem rankWitnesses (J : List Block) (sub : J.Sublist blocks) :
    ∃ a h, a < 29 ∧ 0 < h ∧ h < 29 ∧ (progression a h).Nodup ∧
      6 + J.length ≤ intersects J a h := by
  have ok : candidates.any (enough J) = true :=
    List.all_eq_true.mp checkRank J (included sub)
  obtain ⟨⟨a, h⟩, _, he⟩ := List.any_eq_true.mp ok
  exact ⟨a, h, of_decide_eq_true he⟩

/-- Choose one index from each block in order. -/
inductive Picks : List Block → List Nat → Prop where
  | nil : Picks [] []
  | cons {b : Block} {bs : List Block} {x : Nat} {xs : List Nat} :
      x ∈ b → Picks bs xs → Picks (b :: bs) (x :: xs)

def choices : List Block → List (List Nat)
  | [] => [[]]
  | b :: bs => b.flatMap (fun x => (choices bs).map (x :: ·))

private theorem picked {S : List Nat} {bs : List Block} (h : Picks bs S) :
    S ∈ choices bs := by
  induction h with
  | nil => simp [choices]
  | cons hx _ ih =>
    rw [choices]
    exact List.mem_flatMap.mpr ⟨_, hx, List.mem_map_of_mem ih⟩

def missed (S : List Nat) (i : Nat) : Bool :=
  (List.range 4).all fun j => !((4 :: 28 :: S).contains ((i+j)%29))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkWindows :
    (choices blocks).all (fun S => (List.range 29).all (fun i => missed S i == (i == 0))) =
      true := by
  decide +kernel

theorem windows (S : List Nat) (pick : Picks blocks S) (i : Nat) (start : i < 29) :
    (∀ j : Nat, j < 4 → (i+j)%29 ∉ (4 :: 28 :: S)) ↔ i = 0 := by
  have h := List.all_eq_true.mp checkWindows S (picked pick)
  have t := List.all_eq_true.mp h i (List.mem_range.mpr start)
  have eq : missed S i = (i == 0) := beq_iff_eq.mp t
  have iff : missed S i = true ↔ i = 0 := by rw [eq, beq_iff_eq]
  simpa [missed, List.all_eq_true] using iff

end XorAnd.Blocks
