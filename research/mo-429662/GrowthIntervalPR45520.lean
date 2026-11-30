import GrowthInterval
import Mathlib.Geometry.Group.Growth.Basic

/-! Compatibility with the growth comparison introduced in Mathlib PR 45520. -/

namespace GrowthInterval

/-- Adding one to both values translates affine comparison into the PR's
comparison. Only the larger function has to be nondecreasing. -/
theorem affineLE_iff_growthDominates_add_one {f g : ℕ → ℕ} (hg : Monotone g) :
    AffineLE f g ↔
      Function.GrowthDominates (fun n => g n + 1) (fun n => f n + 1) := by
  constructor
  · rintro ⟨c, _, hc⟩
    let a := max (c + 1) (f 0 + 1)
    refine ⟨a, 2 * c, fun n => ?_⟩
    change f n + 1 ≤ a * (g ((2 * c) * n) + 1)
    cases n with
    | zero =>
      rw [Nat.mul_zero]
      exact (le_max_right (c + 1) (f 0 + 1)).trans
        (calc a = a * 1 := (Nat.mul_one _).symm
              _ ≤ a * (g 0 + 1) := Nat.mul_le_mul_left _ (Nat.zero_lt_succ _))
    | succ n =>
      let m := n + 1
      have hm : 1 ≤ m := Nat.zero_lt_succ _
      have hc' : c ≤ c * m := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c hm
      have hin : c * m + c ≤ (2 * c) * m := by
        rw [Nat.mul_assoc, two_mul]
        exact Nat.add_le_add_left hc' _
      calc
        f m + 1 ≤ c * g (c * m + c) + c + 1 := Nat.succ_le_succ (hc m)
        _ ≤ c * g ((2 * c) * m) + c + 1 :=
          Nat.succ_le_succ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hg hin)) _)
        _ ≤ (c + 1) * (g ((2 * c) * m) + 1) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        _ ≤ a * (g ((2 * c) * m) + 1) := Nat.mul_le_mul_right _ (le_max_left _ _)
  · rintro ⟨a, b, h⟩
    let c := max 1 (max a b)
    have ha : a ≤ c := (le_max_left a b).trans (le_max_right _ _)
    have hb : b ≤ c := (le_max_right a b).trans (le_max_right _ _)
    refine ⟨c, le_max_left 1 _, fun n => ?_⟩
    have hin : b * n ≤ c * n + c := (Nat.mul_le_mul_right n hb).trans (Nat.le_add_right _ _)
    calc
      f n ≤ f n + 1 := Nat.le_succ _
      _ ≤ a * (g (b * n) + 1) := h n
      _ = a * g (b * n) + a := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ c * g (c * n + c) + c := Nat.add_le_add (Nat.mul_le_mul ha (hg hin)) ha

/-- Mutual domination gives exactly the PR's equivalence on normalized representatives. -/
theorem classOf_eq_iff_growthEquivalent_add_one (f g : Rate) :
    classOf f = classOf g ↔
      Function.GrowthEquivalent (fun n => f n + 1) (fun n => g n + 1) := by
  unfold Function.GrowthEquivalent
  rw [le_antisymm_iff, classOf_le_iff, classOf_le_iff,
    affineLE_iff_growthDominates_add_one g.mono, affineLE_iff_growthDominates_add_one f.mono]
  exact and_comm

end GrowthInterval
