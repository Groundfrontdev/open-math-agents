import GrowthIntervalPR45520

namespace GrowthInterval.Audit

-- Expand both relations and verify the order of the two input functions.
example {f g : ℕ → ℕ} (hg : Monotone g) :
    (∃ c : ℕ, 0 < c ∧ ∀ n, f n ≤ c * g (c * n + c) + c) ↔
    (∃ a b : ℕ, ∀ n, f n + 1 ≤ a * (g (b * n) + 1)) :=
  affineLE_iff_growthDominates_add_one hg

-- The constant functions one and zero distinguish the unnormalized relations.
example : AffineLE (fun _ => 1) (fun _ => 0) ∧
    ¬ Function.GrowthDominates (fun _ => 0) (fun _ => 1) := by
  constructor
  · exact ⟨1, by decide, fun _ => by simp⟩
  · rintro ⟨a, b, h⟩
    simpa using h 0

-- At positive inputs the identity dominates one even without rescaling.
-- At zero its value vanishes, so the PR's raw comparison still fails.
example : (∀ n : ℕ, 0 < n → 1 ≤ n) ∧
    AffineLE (fun _ => 1) id ∧ ¬ Function.GrowthDominates id (fun _ => 1) := by
  refine ⟨fun _ h => h, ⟨1, by decide, fun n => ?_⟩, ?_⟩
  · simp
  · rintro ⟨a, b, h⟩
    simpa using h 0

#print axioms GrowthInterval.affineLE_iff_growthDominates_add_one
#print axioms GrowthInterval.classOf_eq_iff_growthEquivalent_add_one

end GrowthInterval.Audit
