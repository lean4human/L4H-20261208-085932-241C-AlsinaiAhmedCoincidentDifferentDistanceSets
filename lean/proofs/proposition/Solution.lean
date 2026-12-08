import Target

open CoincidentDistance

private theorem subset_round {V : Type*} [Fintype V] [DecidableEq V]
    (δ : V → V → ℕ) (S : Finset V) : S ⊆ round δ S :=
  Finset.subset_union_left

private theorem tie_mem_round {V : Type*} [Fintype V] [DecidableEq V]
    {δ : V → V → ℕ} {S : Finset V} {u v w : V} (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) (hTie : δ w u = δ w v) : w ∈ round δ S :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, u, hu, v, hv, huv, hTie⟩)

private theorem seed_subset_pairRounds {V : Type*} [Fintype V] [DecidableEq V]
    (δ : V → V → ℕ) (u v : V) (k : ℕ) :
    ({u, v} : Finset V) ⊆ pairRounds δ u v k := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact ih.trans (subset_round δ _)

theorem CoincidentDistance.round_fixed_at_card {V : Type*} [Fintype V] [DecidableEq V]
    (δ : V → V → ℕ) (u v : V) :
    round δ (pairRounds δ u v (Fintype.card V)) = pairRounds δ u v (Fintype.card V) := by
  have grows (k : ℕ) (h : round δ (pairRounds δ u v k) ≠ pairRounds δ u v k) :
      k + 1 ≤ (pairRounds δ u v k).card := by
    induction k with
    | zero =>
      exact Finset.card_pos.mpr ⟨u, Finset.mem_insert_self u {v}⟩
    | succ k ih =>
      have hprev : round δ (pairRounds δ u v k) ≠ pairRounds δ u v k := by
        intro heq
        apply h
        change round δ (round δ (pairRounds δ u v k)) = round δ (pairRounds δ u v k)
        simp only [heq]
      have hlt : (pairRounds δ u v k).card < (pairRounds δ u v (k + 1)).card :=
        Finset.card_lt_card
          (ssubset_of_subset_of_ne (subset_round δ _) (Ne.symm hprev))
      exact lt_of_le_of_lt (ih hprev) hlt
  by_contra h
  exact Nat.not_succ_le_self (Fintype.card V)
    ((grows (Fintype.card V) h).trans (Finset.card_le_univ _))

private theorem pairRounds_subset_of_differentDistance
    {V : Type*} [Fintype V] [DecidableEq V]
    {δ : V → V → ℕ} {S : Set V} (hS : differentDistance δ S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (k : ℕ) :
    (↑(pairRounds δ u v k) : Set V) ⊆ S := by
  classical
  induction k with
  | zero =>
    intro w hw
    have hw' : w = u ∨ w = v := by
      simpa [pairRounds, Finset.mem_coe] using hw
    rcases hw' with rfl | rfl
    · exact hu
    · exact hv
  | succ k ih =>
    intro w hw
    change w ∈ round δ (pairRounds δ u v k) at hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact ih hw
    · obtain ⟨x, hx, y, hy, hxy, hTie⟩ := (Finset.mem_filter.mp hw).2
      by_contra hwS
      exact hS.2.2 w hwS x (ih hx) y (ih hy) hxy hTie

/-- A distance rule holds in every closed set exactly when it follows from the other rules. -/
private theorem differentDistance_imp_iff_bounded_rules
    {V : Type*} [Fintype V] [DecidableEq V] (δ₁ δ₂ : V → V → ℕ) :
    (∀ S, differentDistance δ₂ S → differentDistance δ₁ S) ↔ pairRulesEntailed δ₁ δ₂ := by
  classical
  constructor
  · intro h u v w huv hTie
    let C := pairRounds δ₂ u v (Fintype.card V)
    have hu : u ∈ C := seed_subset_pairRounds δ₂ u v _ (by simp)
    have hv : v ∈ C := seed_subset_pairRounds δ₂ u v _ (by simp)
    change w ∈ C
    by_cases hfull : (↑C : Set V) = Set.univ
    · exact Finset.mem_coe.mp (hfull ▸ Set.mem_univ w)
    · have hClosed : differentDistance δ₂ (↑C : Set V) := by
        refine ⟨⟨u, hu⟩, hfull, ?_⟩
        intro z hz x hx y hy hxy hEq
        apply hz
        change z ∈ C
        have hfix : round δ₂ C = C := round_fixed_at_card δ₂ u v
        exact hfix ▸ tie_mem_round hx hy hxy hEq
      by_contra hw
      exact (h (↑C : Set V) hClosed).2.2 w hw u hu v hv huv hTie
  · intro h S hS
    refine ⟨hS.1, hS.2.1, ?_⟩
    intro w hw u hu v hv huv hTie
    exact hw (pairRounds_subset_of_differentDistance hS hu hv _ (h u v w huv hTie))

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G _ _
  rw [← differentDistance_imp_iff_bounded_rules, ← differentDistance_imp_iff_bounded_rules]
  exact ⟨fun h => ⟨fun S => (h S).mp, fun S => (h S).mpr⟩,
    fun h S => ⟨h.1 S, h.2 S⟩⟩
