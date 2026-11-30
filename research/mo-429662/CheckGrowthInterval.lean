import GrowthInterval

namespace GrowthInterval.Audit

open Filter

-- Mutual domination and the two lattice operations use exactly the original functions.
example (f g : Rate) : classOf f = classOf g ↔
    (∃ c : ℕ, 0 < c ∧ ∀ n, f n ≤ c * g (c * n + c) + c) ∧
    (∃ c : ℕ, 0 < c ∧ ∀ n, g n ≤ c * f (c * n + c) + c) := le_antisymm_iff

example (f g : Rate) :
    classOf ⟨fun n => max (f n) (g n), fun _ _ h => max_le_max (f.mono h) (g.mono h)⟩ =
    classOf f ⊔ classOf g := rfl

example (f g : Rate) :
    classOf ⟨fun n => min (f n) (g n), fun _ _ h => min_le_min (f.mono h) (g.mono h)⟩ =
    classOf f ⊓ classOf g := rfl

/-- Restate the result with actual subsets, finite differences, union, intersection,
and both interval bounds. This checks all conventions independently of the germ notation. -/
theorem set_statement (x y : Growth) (hxy : x < y) :
    ∃ F : Set ℕ → Growth,
      (∀ A, x ≤ F A ∧ F A ≤ y) ∧
      (∀ A B, F A ≤ F B ↔ (A \ B).Finite) ∧
      (∀ A B, F A = F B ↔ ((A \ B) ∪ (B \ A)).Finite) ∧
      (∀ A B, F (A ∪ B) = F A ⊔ F B) ∧
      (∀ A B, F (A ∩ B) = F A ⊓ F B) := by
  obtain ⟨e, _, href⟩ := interval_embedding x y hxy
  let germ (A : Set ℕ) : AlmostSet := Germ.ofFun (fun n => n ∈ A)
  let F (A : Set ℕ) : Growth := (e (germ A)).val
  have hle (A B : Set ℕ) : F A ≤ F B ↔ (A \ B).Finite :=
    (href (germ A) (germ B)).trans (almostSet_le_iff A B)
  refine ⟨F, fun A => (e (germ A)).property, hle, ?_, ?_, ?_⟩
  · intro A B
    rw [le_antisymm_iff, hle, hle, Set.finite_union]
  · intro A B
    exact congrArg Subtype.val (map_sup e (germ A) (germ B))
  · intro A B
    exact congrArg Subtype.val (map_inf e (germ A) (germ B))

-- Test the chain conclusion for a homomorphism defined on the actual interval.
example {L : Type*} [LinearOrder L] (x y : Growth)
    (e : LatticeHom AlmostSet (Set.Icc x y)) (h : LatticeHom (Set.Icc x y) L) (A : AlmostSet) :
    h (e A) = h (e ⊥) ∨ h (e A) = h (e ⊤) := chain_image (h.comp e) A

-- Instantiate the embedding below the exponential bound in the original question.
example : ∃ e : LatticeHom AlmostSet (Set.Icc (classOf linear) (classOf quadratic)),
    Function.Injective e ∧ ∀ A, (e A).val ≤ classOf exponential := by
  obtain ⟨e, hinj, _⟩ := interval_embedding _ _ polynomial_interval.1
  exact ⟨e, hinj, fun A => (e A).property.2.trans polynomial_interval.2⟩

#print axioms GrowthInterval.interval_embedding
#print axioms GrowthInterval.almostSet_le_iff
#print axioms GrowthInterval.almostSet_eq_iff
#print axioms GrowthInterval.chain_image
#print axioms GrowthInterval.polynomial_interval
#print axioms GrowthInterval.Audit.set_statement

end GrowthInterval.Audit
