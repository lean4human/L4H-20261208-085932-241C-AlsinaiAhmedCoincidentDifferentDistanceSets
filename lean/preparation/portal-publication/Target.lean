import Mathlib

/-- Edge lengths of simple paths with the given endpoints. -/
def CoincidentDistance.pathLengths {V : Type*} (G : SimpleGraph V) (x y : V) : Set ℕ :=
  {k | ∃ p : G.Walk x y, p.IsPath ∧ p.length = k}

/-- The longest simple-path length on a finite connected graph. -/
noncomputable def CoincidentDistance.detour {V : Type*} (G : SimpleGraph V) (x y : V) : ℕ :=
  sSup (CoincidentDistance.pathLengths G x y)

/-- The nonempty proper sets on which every outside vertex sees distinct distances. -/
def CoincidentDistance.differentDistance {V : Type*} (δ : V → V → ℕ) (S : Set V) : Prop :=
  S.Nonempty ∧ S ≠ Set.univ ∧
    ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ w u ≠ δ w v

/-- Keep the current vertices and simultaneously add each vertex that sees a tie. -/
def CoincidentDistance.round {V : Type*} [Fintype V] [DecidableEq V]
    (δ : V → V → ℕ) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun w =>
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ δ w u = δ w v)

/-- Start with the indicated pair and apply the specified number of rounds. -/
def CoincidentDistance.pairRounds {V : Type*} [Fintype V] [DecidableEq V]
    (δ : V → V → ℕ) (u v : V) : ℕ → Finset V
  | 0 => {u, v}
  | k + 1 => CoincidentDistance.round δ (CoincidentDistance.pairRounds δ u v k)

/-- Every tie rule of the first matrix follows from the second matrix's rounds. -/
def CoincidentDistance.pairRulesEntailed {V : Type*} [Fintype V] [DecidableEq V]
    (δ₁ δ₂ : V → V → ℕ) : Prop :=
  ∀ u v w : V, u ≠ v → δ₁ w u = δ₁ w v →
    w ∈ CoincidentDistance.pairRounds δ₂ u v (Fintype.card V)

/-- Problem 4.4, second clause, with a finite pair-closure test for the requested class. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → 2 ≤ Fintype.card V →
    ( (∀ S : Set V, CoincidentDistance.differentDistance (CoincidentDistance.detour G) S ↔
        CoincidentDistance.differentDistance G.dist S) ↔
      CoincidentDistance.pairRulesEntailed G.dist (CoincidentDistance.detour G) ∧
        CoincidentDistance.pairRulesEntailed (CoincidentDistance.detour G) G.dist )
