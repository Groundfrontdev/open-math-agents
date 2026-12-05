import OMAStatements.S_mo_429662
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.KonigLemma
import Mathlib.Order.LatticeIntervals
import Mathlib.Tactic.Ring

-- Credit: @Groundfrontdev

/-! Proof for Denis T’s MathOverflow question 429662. -/

namespace OMA.S_mo_429662

namespace GrowthInterval

open Filter

private theorem rate_ext {f g : Rate} (h : ∀ n, f n = g n) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private def scale (c n : ℕ) := c * n + c

private theorem scale_mono {a b m n : ℕ} (hc : a ≤ b) (hn : m ≤ n) :
    scale a m ≤ scale b n :=
  Nat.add_le_add (Nat.mul_le_mul hc hn) hc

private theorem self_le_scale {c : ℕ} (hc : 0 < c) (n : ℕ) : n ≤ scale c n := by
  have h := scale_mono (a := 1) (b := c) (m := n) (n := n) hc le_rfl
  exact (show n ≤ scale 1 n from by simp [scale]).trans h

private theorem scale_comp (a b n : ℕ) :
    scale a (scale b n) ≤ scale (a * b + a + b) n := by
  unfold scale
  ring_nf
  omega

private theorem enlarge {f g : Rate} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ n, f n ≤ scale a (g (scale a n))) (n : ℕ) :
    f n ≤ scale b (g (scale b n)) :=
  (h n).trans (scale_mono hab (g.mono (scale_mono hab le_rfl)))

private theorem pointwise_le {f g : Rate} (h : ∀ n, f n ≤ g n) : AffineLE f g := by
  exact ⟨1, by decide, fun n => (h n).trans ((g.mono (self_le_scale (c := 1) (by decide) n)).trans
    (self_le_scale (c := 1) (by decide) _))⟩

private theorem affine_trans {f g h : Rate} (hfg : AffineLE f g) (hgh : AffineLE g h) :
    AffineLE f h := by
  obtain ⟨a, ha, h₁⟩ := hfg
  obtain ⟨b, _, h₂⟩ := hgh
  refine ⟨a * b + a + b, by omega, fun n => ?_⟩
  have hin : scale b (scale a n) ≤ scale (a * b + a + b) n := by
    simpa only [Nat.mul_comm b a, Nat.add_right_comm (a * b) b a] using scale_comp b a n
  exact (h₁ n).trans <| (scale_mono le_rfl (h₂ (scale a n))).trans <|
    (scale_comp a b _).trans (scale_mono le_rfl (h.mono hin))

instance : Preorder Rate where
  le f g := AffineLE f g
  le_refl _ := pointwise_le (fun _ => le_rfl)
  le_trans _ _ _ := affine_trans

private theorem eventually_le_affine {f g : Rate} (h : ∀ᶠ n in atTop, f n ≤ g n) : f ≤ g := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  let c := max 1 (f k)
  have hc : 0 < c := le_max_left 1 _
  refine ⟨c, hc, fun n => ?_⟩
  by_cases hn : k ≤ n
  · exact (hk n hn).trans ((g.mono (self_le_scale hc n)).trans (self_le_scale hc _))
  · exact (f.mono (Nat.le_of_lt (Nat.lt_of_not_ge hn))).trans
      ((le_max_right 1 (f k)).trans (Nat.le_add_left _ _))

private theorem left_upper (f g : Rate) : f ≤ f.pointwiseMax g := pointwise_le fun _ => le_max_left _ _

private theorem right_upper (f g : Rate) : g ≤ f.pointwiseMax g := pointwise_le fun _ => le_max_right _ _

private theorem lower_left (f g : Rate) : f.pointwiseMin g ≤ f := pointwise_le fun _ => min_le_left _ _

private theorem lower_right (f g : Rate) : f.pointwiseMin g ≤ g := pointwise_le fun _ => min_le_right _ _

private theorem upper_le {f g h : Rate} (hf : f ≤ h) (hg : g ≤ h) : f.pointwiseMax g ≤ h := by
  obtain ⟨a, ha, h₁⟩ := hf
  obtain ⟨b, _, h₂⟩ := hg
  exact ⟨max a b, ha.trans_le (le_max_left _ _), fun n =>
    max_le (enlarge (f := f) (g := h) (le_max_left a b) h₁ n)
      (enlarge (f := g) (g := h) (le_max_right a b) h₂ n)⟩

private theorem le_lower {f g h : Rate} (hg : f ≤ g) (hh : f ≤ h) : f ≤ g.pointwiseMin h := by
  obtain ⟨a, ha, h₁⟩ := hg
  obtain ⟨b, _, h₂⟩ := hh
  let c := max a b
  refine ⟨c, ha.trans_le (le_max_left _ _), fun n => ?_⟩
  change f n ≤ scale c (min (g (scale c n)) (h (scale c n)))
  rcases le_total (g (scale c n)) (h (scale c n)) with hmin | hmin
  · rw [min_eq_left hmin]
    exact enlarge (f := f) (g := g) (le_max_left a b) h₁ n
  · rw [min_eq_right hmin]
    exact enlarge (f := f) (g := h) (le_max_right a b) h₂ n

/-- Growth types, identifying precisely those rates which dominate each other. -/
abbrev Growth := Antisymmetrization Rate (· ≤ ·)

/-- The growth type of a representative. -/
def classOf (f : Rate) : Growth := toAntisymmetrization (· ≤ ·) f

theorem classOf_le_iff (f g : Rate) : classOf f ≤ classOf g ↔ AffineLE f g := Iff.rfl

private def classUpper : Growth → Growth → Growth :=
  Quotient.map₂ Rate.pointwiseMax fun _ _ hf _ _ hg =>
    ⟨upper_le (hf.1.trans (left_upper _ _)) (hg.1.trans (right_upper _ _)),
     upper_le (hf.2.trans (left_upper _ _)) (hg.2.trans (right_upper _ _))⟩

private def classLower : Growth → Growth → Growth :=
  Quotient.map₂ Rate.pointwiseMin fun _ _ hf _ _ hg =>
    ⟨le_lower ((lower_left _ _).trans hf.1) ((lower_right _ _).trans hg.1),
     le_lower ((lower_left _ _).trans hf.2) ((lower_right _ _).trans hg.2)⟩

instance : Lattice Growth where
  sup := classUpper
  inf := classLower
  le_sup_left x y := Quotient.inductionOn₂ x y left_upper
  le_sup_right x y := Quotient.inductionOn₂ x y right_upper
  sup_le x y z := Quotient.inductionOn₃ x y z (fun _ _ _ => upper_le)
  inf_le_left x y := Quotient.inductionOn₂ x y lower_left
  inf_le_right x y := Quotient.inductionOn₂ x y lower_right
  le_inf x y z := Quotient.inductionOn₃ x y z (fun _ _ _ => le_lower)

@[simp] theorem classOf_pointwiseMax (f g : Rate) :
    classOf (f.pointwiseMax g) = classOf f ⊔ classOf g := rfl

@[simp] theorem classOf_pointwiseMin (f g : Rate) :
    classOf (f.pointwiseMin g) = classOf f ⊓ classOf g := rfl

/-- Subsets of the naturals modulo eventual equality, ordered by almost inclusion. -/
abbrev AlmostSet := Germ (atTop : Filter ℕ) Prop

theorem almostSet_le_iff (A B : Set ℕ) :
    (Germ.ofFun (fun n => n ∈ A) : AlmostSet) ≤ Germ.ofFun (fun n => n ∈ B) ↔
      (A \ B).Finite := by
  rw [Germ.coe_le, ← Nat.cofinite_eq_atTop]
  change (∀ᶠ n in cofinite, n ∈ A → n ∈ B) ↔ _
  rw [eventually_cofinite]
  have he : {n | ¬(n ∈ A → n ∈ B)} = A \ B := by
    ext n
    change ¬(n ∈ A → n ∈ B) ↔ n ∈ A ∧ n ∉ B
    tauto
  rw [he]

theorem almostSet_eq_iff (A B : Set ℕ) :
    (Germ.ofFun (fun n => n ∈ A) : AlmostSet) = Germ.ofFun (fun n => n ∈ B) ↔
      ((A \ B) ∪ (B \ A)).Finite := by
  rw [le_antisymm_iff, almostSet_le_iff, almostSet_le_iff, Set.finite_union]

private structure Blocks (f g : Rate) where
  mark : ℕ → ℕ
  zero : mark 0 = 0
  gap (k : ℕ) : scale (k + 1) (mark k) < mark (k + 1)
  high (k : ℕ) :
    scale (k + 1) (max (f (scale (k + 1) (mark (k + 1)))) (g (mark k))) < g (mark (k + 1))

private theorem next_marker {f g : Rate} (hgf : ¬ g ≤ f) (k p : ℕ) :
    ∃ m, scale (k + 1) p < m ∧
      scale (k + 1) (max (f (scale (k + 1) m)) (g p)) < g m := by
  let c := k + 1
  let d := max c (max (scale c (g p)) (g (scale c p))) + 1
  have hcd : c ≤ d := by dsimp [d]; omega
  have hprev : scale c (g p) ≤ d := by dsimp [d]; omega
  have hbound : g (scale c p) ≤ d := by dsimp [d]; omega
  have he : ∃ n, scale d (f (scale d n)) < g n := by
    by_contra hn
    exact hgf ⟨d, Nat.zero_lt_succ _, fun n => le_of_not_gt (fun h => hn ⟨n, h⟩)⟩
  obtain ⟨m, hm⟩ := he
  have hd : d < g m := (Nat.le_add_left d _).trans_lt hm
  refine ⟨m, ?_, ?_⟩
  · exact lt_of_not_ge fun h => hd.not_ge ((g.mono h).trans hbound)
  · rcases le_total (f (scale c m)) (g p) with h | h
    · rw [max_eq_right h]
      exact hprev.trans_lt hd
    · rw [max_eq_left h]
      exact (scale_mono hcd (f.mono (scale_mono hcd le_rfl))).trans_lt hm

private noncomputable def blocks {f g : Rate} (hgf : ¬ g ≤ f) : Blocks f g := by
  let m : ℕ → ℕ := Nat.rec 0 (fun k p => (next_marker hgf k p).choose)
  exact ⟨m, rfl, fun k => (next_marker hgf k (m k)).choose_spec.1,
    fun k => (next_marker hgf k (m k)).choose_spec.2⟩

namespace Blocks

variable {f g : Rate} (s : Blocks f g)

private theorem strict : StrictMono s.mark :=
  strictMono_nat_of_lt_succ fun k => (self_le_scale (Nat.zero_lt_succ k) _).trans_lt (s.gap k)

private def block (n : ℕ) : ℕ := Nat.findGreatest (fun j => s.mark j ≤ n) n

private theorem mark_block (n : ℕ) : s.mark (s.block n) ≤ n :=
  Nat.findGreatest_spec (P := fun j => s.mark j ≤ n) (m := 0) (Nat.zero_le n)
    (by simp [s.zero])

private theorem block_ge {j n : ℕ} (h : s.mark j ≤ n) : j ≤ s.block n :=
  Nat.le_findGreatest ((s.strict.id_le j).trans h) h

private theorem block_mono : Monotone s.block :=
  fun _ _ h => s.block_ge ((s.mark_block _).trans h)

private theorem block_eq {j n : ℕ} (hlo : s.mark j ≤ n) (hhi : n < s.mark (j + 1)) :
    s.block n = j := by
  apply le_antisymm _ (s.block_ge hlo)
  have h := s.strict.lt_iff_lt.mp ((s.mark_block n).trans_lt hhi)
  omega

/-- Block zero is common to all sets. On block k + 1, bit k selects either
the current height or the previous one. -/
private noncomputable def height (A : ℕ → Prop) : ℕ → ℕ := by
  classical
  exact fun
    | 0 => g (s.mark 0)
    | k + 1 => if A k then g (s.mark (k + 1)) else g (s.mark k)

private theorem height_le (A : ℕ → Prop) (j : ℕ) : s.height A j ≤ g (s.mark j) := by
  cases j with
  | zero => exact le_rfl
  | succ k =>
    by_cases h : A k
    · simp [height, h]
    · simpa [height, h] using g.mono (s.strict.monotone (Nat.le_succ k))

private theorem height_mono (A : ℕ → Prop) : Monotone (s.height A) := by
  apply monotone_nat_of_le_succ
  intro k
  apply (s.height_le A k).trans
  by_cases h : A k
  · simpa [height, h] using g.mono (s.strict.monotone (Nat.le_succ k))
  · simp [height, h]

private noncomputable def code (A : ℕ → Prop) : Rate :=
  ⟨fun n => max (f n) (s.height A (s.block n)),
    fun _ _ h => max_le_max (f.mono h) ((s.height_mono A) (s.block_mono h))⟩

private theorem code_left (A : ℕ → Prop) : f ≤ s.code A :=
  pointwise_le fun _ => le_max_left _ _

private theorem code_right (hfg : ∀ n, f n ≤ g n) (A : ℕ → Prop) : s.code A ≤ g :=
  pointwise_le fun n => max_le (hfg n) ((s.height_le A _).trans (g.mono (s.mark_block n)))

private theorem code_le_iff (A B : ℕ → Prop) :
    s.code A ≤ s.code B ↔ ∀ᶠ k in atTop, A k → B k := by
  constructor
  · rintro ⟨c, hc, h⟩
    -- At a missing bit, the marker and its rescaling lie in the same block.
    refine eventually_atTop.2 ⟨c, fun k hk ha => ?_⟩
    by_contra hb
    let m := s.mark (k + 1)
    have hfirst : s.block m = k + 1 := s.block_eq le_rfl (s.strict (Nat.lt_succ_self _))
    have hscaled : s.block (scale c m) = k + 1 := s.block_eq (self_le_scale hc _)
      ((scale_mono (show c ≤ k + 2 by omega) le_rfl).trans_lt (s.gap (k + 1)))
    have hac : g m ≤ s.code A m := by
      change g m ≤ max (f m) (s.height A (s.block m))
      simp [hfirst, height, ha, m]
    have hbc : s.code B (scale c m) = max (f (scale c m)) (g (s.mark k)) := by
      change max _ (s.height B (s.block (scale c m))) = _
      simp [hscaled, height, hb]
    have hh : g m ≤ scale c (s.code B (scale c m)) := hac.trans (h m)
    rw [hbc] at hh
    exact (s.high k).not_ge (hh.trans (scale_mono (show c ≤ k + 1 by omega)
      (max_le_max (f.mono (scale_mono (show c ≤ k + 1 by omega) le_rfl)) le_rfl)))
  · intro h
    -- Beyond the last exceptional bit, the code is pointwise ordered.
    obtain ⟨k, hk⟩ := eventually_atTop.1 h
    apply eventually_le_affine
    refine eventually_atTop.2 ⟨s.mark (k + 1), fun n hn => ?_⟩
    change max (f n) (s.height A (s.block n)) ≤ max (f n) (s.height B (s.block n))
    apply max_le_max le_rfl
    have hidx := s.block_ge hn
    cases hj : s.block n with
    | zero => omega
    | succ j =>
      have himp := hk j (by omega)
      have hu := g.mono (s.strict.monotone (Nat.le_succ j))
      by_cases ha : A j <;> by_cases hb : B j <;> simp_all [height]

private theorem code_sup (A B : ℕ → Prop) :
    s.code (fun k => A k ∨ B k) = (s.code A).pointwiseMax (s.code B) := by
  apply rate_ext
  intro n
  change max (f n) (s.height _ (s.block n)) =
    max (max (f n) (s.height A (s.block n))) (max (f n) (s.height B (s.block n)))
  cases s.block n with
  | zero => simp [height]
  | succ k =>
    have h : max (f n) (g (s.mark k)) ≤ max (f n) (g (s.mark (k + 1))) :=
      max_le_max_left _ (g.mono (s.strict.monotone (Nat.le_succ k)))
    by_cases ha : A k <;> by_cases hb : B k <;>
      simp [height, ha, hb, max_eq_left h, max_eq_right h]

private theorem code_inf (A B : ℕ → Prop) :
    s.code (fun k => A k ∧ B k) = (s.code A).pointwiseMin (s.code B) := by
  apply rate_ext
  intro n
  change max (f n) (s.height _ (s.block n)) =
    min (max (f n) (s.height A (s.block n))) (max (f n) (s.height B (s.block n)))
  cases s.block n with
  | zero => simp [height]
  | succ k =>
    have h : max (f n) (g (s.mark k)) ≤ max (f n) (g (s.mark (k + 1))) :=
      max_le_max_left _ (g.mono (s.strict.monotone (Nat.le_succ k)))
    by_cases ha : A k <;> by_cases hb : B k <;>
      simp [height, ha, hb, min_eq_left h, min_eq_right h]

private noncomputable def embed (A : AlmostSet) : Growth :=
  A.liftOn (fun a => classOf (s.code a)) fun a b h => le_antisymm
    ((s.code_le_iff a b).2 (h.mono fun _ he => he.le))
    ((s.code_le_iff b a).2 (h.mono fun _ he => he.ge))

private theorem embed_le_iff (A B : AlmostSet) : s.embed A ≤ s.embed B ↔ A ≤ B :=
  Germ.inductionOn₂ A B fun a b => s.code_le_iff a b

private noncomputable def intervalHom (hfg : ∀ n, f n ≤ g n) :
    LatticeHom AlmostSet (Set.Icc (classOf f) (classOf g)) where
  toFun A := ⟨s.embed A, Germ.inductionOn A (fun a =>
    show classOf f ≤ s.embed (Germ.ofFun a) ∧ s.embed (Germ.ofFun a) ≤ classOf g from
      ⟨s.code_left a, s.code_right hfg a⟩)⟩
  map_sup' A B := by
    apply Subtype.ext
    exact Germ.inductionOn₂ A B fun a b => congrArg classOf (s.code_sup a b)
  map_inf' A B := by
    apply Subtype.ext
    exact Germ.inductionOn₂ A B fun a b => congrArg classOf (s.code_inf a b)

end Blocks

/-- Every nontrivial closed interval of growth types contains a lattice copy of
the powerset of the naturals modulo finite differences. The map reflects order. -/
theorem interval_embedding (x y : Growth) (hxy : x < y) :
    ∃ e : LatticeHom AlmostSet (Set.Icc x y),
      Function.Injective e ∧ ∀ A B, e A ≤ e B ↔ A ≤ B := by
  induction x using Antisymmetrization.ind with
  | _ f =>
    induction y using Antisymmetrization.ind with
    | _ g =>
      change classOf f < classOf g at hxy
      let P (z : Growth) := ∃ e : LatticeHom AlmostSet (Set.Icc (classOf f) z),
        Function.Injective e ∧ ∀ A B, e A ≤ e B ↔ A ≤ B
      change P (classOf g)
      have hfg : f ≤ g := hxy.le
      have htop : classOf (f.pointwiseMax g) = classOf g :=
        le_antisymm (show f.pointwiseMax g ≤ g from upper_le hfg le_rfl) (right_upper f g)
      have hstrict : ¬ f.pointwiseMax g ≤ f := fun h => hxy.not_ge ((right_upper f g).trans h)
      rw [← htop]
      let s := blocks hstrict
      let e := s.intervalHom (fun n => le_max_left (f n) (g n))
      have href (A B : AlmostSet) : e A ≤ e B ↔ A ≤ B := s.embed_le_iff A B
      exact ⟨e, fun _ _ he => le_antisymm ((href _ _).1 he.le) ((href _ _).1 he.ge), href⟩

/-- A lattice homomorphism to a chain takes at most two values on an embedded
copy: compose it with the interval embedding and apply this statement. -/
theorem chain_image {L : Type*} [LinearOrder L] (φ : LatticeHom AlmostSet L) (A : AlmostSet) :
    φ A = φ ⊥ ∨ φ A = φ ⊤ := by
  induction A using Germ.inductionOn with
  | _ a =>
    let x : AlmostSet := Germ.ofFun a
    let y : AlmostSet := Germ.ofFun (fun n => ¬ a n)
    have hbot : x ⊓ y = ⊥ := by
      apply Germ.coe_eq.2
      exact Eventually.of_forall fun n => propext (show (a n ∧ ¬ a n) ↔ False by tauto)
    have htop : x ⊔ y = ⊤ := by
      apply Germ.coe_eq.2
      exact Eventually.of_forall fun n => propext (show (a n ∨ ¬ a n) ↔ True by tauto)
    change φ x = φ ⊥ ∨ φ x = φ ⊤
    rcases le_total (φ x) (φ y) with h | h
    · exact Or.inl ((inf_eq_left.mpr h).symm.trans ((map_inf φ x y).symm.trans (congrArg φ hbot)))
    · exact Or.inr ((sup_eq_left.mpr h).symm.trans ((map_sup φ x y).symm.trans (congrArg φ htop)))

def linear : Rate := ⟨id, monotone_id⟩

def quadratic : Rate := ⟨fun n => n * n, fun _ _ h => Nat.mul_le_mul h h⟩

def exponential : Rate := ⟨fun n => 2 ^ n, fun _ _ => Nat.pow_le_pow_right (by decide)⟩

/-- The linear-to-quadratic interval is nontrivial and lies below exponential growth. -/
theorem polynomial_interval : classOf linear < classOf quadratic ∧
    classOf quadratic ≤ classOf exponential := by
  constructor
  · refine lt_iff_le_not_ge.mpr ⟨(show linear ≤ quadratic from pointwise_le Nat.le_mul_self), ?_⟩
    rintro ⟨c, _, hc⟩
    let n := c * c + c + 2
    have h := hc n
    change n * n ≤ c * (c * n + c) + c at h
    rw [Nat.mul_add c (c * n) c, ← Nat.mul_assoc c c n] at h
    have hlarge : c * c + c < n := by dsimp [n]; omega
    have hmul : (c * c + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul (c * c) 1 n, Nat.one_mul] at hmul
    omega
  · refine ⟨2, by decide, fun n => ?_⟩
    change n * n ≤ 2 * 2 ^ (2 * n + 2) + 2
    have h : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    calc
      n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
      _ = 2 ^ (n + n) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ (2 * n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2 * 2 ^ (2 * n + 2) + 2 := self_le_scale (by decide : 0 < 2) _

end GrowthInterval

namespace GrowthInterval

namespace OrderType

/-- An infinite set of positions in a sequence indexed from zero. -/
structure Pattern where
  carrier : Set ℕ
  infinite_carrier : carrier.Infinite

private theorem Pattern.ext {A B : Pattern} (h : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  congr

/-- The number of members strictly below `n`. -/
noncomputable def Pattern.count (A : Pattern) (n : ℕ) : ℕ := by
  classical exact Nat.count (fun k => k ∈ A.carrier) n

/-- The increasing enumeration of the members, starting at index zero. -/
noncomputable def Pattern.position (A : Pattern) : ℕ → ℕ :=
  Nat.nth (fun k => k ∈ A.carrier)

theorem Pattern.position_strict (A : Pattern) : StrictMono A.position :=
  Nat.nth_strictMono (p := fun k => k ∈ A.carrier) A.infinite_carrier

theorem Pattern.range_position (A : Pattern) : Set.range A.position = A.carrier :=
  Nat.range_nth_of_infinite (p := fun k => k ∈ A.carrier) A.infinite_carrier

theorem Pattern.count_le_iff (A : Pattern) (n i : ℕ) :
    A.count n ≤ i ↔ n ≤ A.position i := by
  classical exact Nat.count_le_iff_le_nth (p := fun k => k ∈ A.carrier) A.infinite_carrier

theorem Pattern.count_position (A : Pattern) (i : ℕ) : A.count (A.position i) = i := by
  classical exact Nat.count_nth_of_infinite (p := fun k => k ∈ A.carrier) A.infinite_carrier i

/-- A sequence of distinct positions specifies their set. -/
def ofSequence (u : ℕ → ℕ) (hu : StrictMono u) : Pattern :=
  ⟨Set.range u, Set.infinite_range_of_injective hu.injective⟩

theorem position_ofSequence (u : ℕ → ℕ) (hu : StrictMono u) (i : ℕ) :
    (ofSequence u hu).position i = u i := by
  let p := fun k => k ∈ Set.range u
  have hinf : (Set.ofPred p).Infinite := Set.infinite_range_of_injective hu.injective
  have h := Nat.nth_comp_of_strictMono (p := p) (n := i) hu (fun _ hk => hk)
    (fun hf => (hinf hf).elim)
  have hall : Nat.nth (fun k => p (u k)) i = i :=
    Nat.nth_of_forall fun k _ => ⟨k, rfl⟩
  rw [hall] at h
  exact h.symm

/-- Moving at most `d` places in the enumeration is equivalent to a
one-sided bound of `d` on all differences of prefix counts. -/
theorem shift_iff_counts (A B : Pattern) (d : ℕ) :
    (∀ i, A.position i ≤ B.position (i + d)) ↔ ∀ n, B.count n ≤ A.count n + d := by
  constructor
  · intro h n
    exact (B.count_le_iff _ _).2 (((A.count_le_iff n _).1 le_rfl).trans (h (A.count n)))
  · intro h i
    apply (B.count_le_iff _ _).1
    simpa only [A.count_position] using h (A.position i)

/-- The lower pattern may have a bounded deficit of marks relative to the upper one. -/
instance : Preorder Pattern where
  le A B := ∃ d, ∀ n, B.count n ≤ A.count n + d
  le_refl A := ⟨0, fun _ => by omega⟩
  le_trans A B C := by
    rintro ⟨d, hd⟩ ⟨e, he⟩
    exact ⟨d + e, fun n => by have := hd n; have := he n; omega⟩

/-- Equivalence identifies two sets whose prefix counts differ by a bounded amount. -/
abbrev CountClass := Antisymmetrization Pattern (· ≤ ·)

def countClass (A : Pattern) : CountClass := toAntisymmetrization (· ≤ ·) A

/-- Logarithmic height of a function at a dyadic input. Adding one allows zero values. -/
def sample (f : Rate) (i : ℕ) : ℕ := Nat.log 2 (f (2 ^ i) + 1)

private theorem sample_mono (f : Rate) : Monotone (sample f) := fun _ _ h =>
  Nat.log_mono_right (Nat.add_le_add_right (f.mono (Nat.pow_le_pow_right (by decide) h)) 1)

private theorem log_mul_two_pow (v d : ℕ) (hv : v ≠ 0) :
    Nat.log 2 (v * 2 ^ d) = Nat.log 2 v + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.log_mul_base (by decide)
      (Nat.mul_ne_zero hv (Nat.two_pow_pos d).ne'), ih, Nat.add_assoc]

private theorem sample_shift_iff (f g : Rate) :
    AffineLE f g ↔ ∃ d, ∀ i, sample f i ≤ sample g (i + d) + d := by
  constructor
  · rintro ⟨c, _, h⟩
    let d := 2 * c + 1
    have hpow : d < 2 ^ d := Nat.lt_two_pow_self
    have hc₂ : 2 * c ≤ 2 ^ d := by dsimp [d] at hpow ⊢; omega
    have hc₁ : c + 1 ≤ 2 ^ d := by dsimp [d] at hpow ⊢; omega
    refine ⟨d, fun i => ?_⟩
    have hx : 1 ≤ 2 ^ i := Nat.two_pow_pos i
    have hc : c ≤ 2 ^ i * c := by simpa using (Nat.mul_le_mul_right c hx)
    have hin : c * 2 ^ i + c ≤ 2 ^ (i + d) := calc
      c * 2 ^ i + c ≤ 2 ^ i * (2 * c) := by
        rw [two_mul c, Nat.mul_add, Nat.mul_comm c]; omega
      _ ≤ 2 ^ i * 2 ^ d := Nat.mul_le_mul_left _ hc₂
      _ = 2 ^ (i + d) := (Nat.pow_add ..).symm
    let y := g (2 ^ (i + d))
    have hval : f (2 ^ i) ≤ c * y + c :=
      (h _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left c (g.mono hin)) c)
    have hout : f (2 ^ i) + 1 ≤ (y + 1) * 2 ^ d := calc
      f (2 ^ i) + 1 ≤ (y + 1) * (c + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_comm y c]
        omega
      _ ≤ (y + 1) * 2 ^ d := Nat.mul_le_mul_left _ hc₁
    exact (Nat.log_mono_right hout).trans_eq (log_mul_two_pow _ _ (Nat.succ_ne_zero y))
  · rintro ⟨d, hd⟩
    let c := 2 ^ (d + 1)
    refine ⟨c, Nat.two_pow_pos _, fun n => ?_⟩
    let j := Nat.log 2 (n + 1) + 1
    have hn : n ≤ 2 ^ j := (Nat.le_succ n).trans (Nat.lt_pow_succ_log_self (by decide) (n + 1)).le
    have hin : 2 ^ (j + d) ≤ c * n + c := calc
      2 ^ (j + d) = 2 ^ Nat.log 2 (n + 1) * c := by
        dsimp [j, c]; rw [← Nat.pow_add]; congr 1; omega
      _ ≤ (n + 1) * c := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
      _ = c * n + c := by ring
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (f (2 ^ j) + 1)
    calc
      f n ≤ f (2 ^ j) := f.mono hn
      _ ≤ 2 ^ (sample f j + 1) := (Nat.le_succ _).trans hlog.le
      _ ≤ 2 ^ (sample g (j + d) + (d + 1)) :=
        Nat.pow_le_pow_right (by decide) (by have := hd j; omega)
      _ = 2 ^ sample g (j + d) * c := Nat.pow_add ..
      _ ≤ (g (2 ^ (j + d)) + 1) * c :=
        Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
      _ ≤ (g (c * n + c) + 1) * c :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (g.mono hin) 1)
      _ = c * g (c * n + c) + c := by ring

private def tick (f : Rate) (i : ℕ) := i + sample f i

private theorem tick_strict (f : Rate) : StrictMono (tick f) :=
  fun _ _ h => Nat.add_lt_add_of_lt_of_le h (sample_mono f h.le)

/-- Marks for an arbitrary rate. -/
def marks (f : Rate) : Pattern := ofSequence (tick f) (tick_strict f)

theorem marks_position (f : Rate) (i : ℕ) :
    (marks f).position i = i + sample f i := position_ofSequence ..

theorem affineLE_iff_counts (f g : Rate) :
    AffineLE f g ↔ ∃ d, ∀ n, (marks g).count n ≤ (marks f).count n + d := by
  rw [sample_shift_iff]
  apply exists_congr
  intro d
  rw [← shift_iff_counts]
  simp only [marks_position]
  exact forall_congr' fun i => by omega

private theorem residual_mono (A : Pattern) : Monotone (fun i => A.position i - i) := by
  apply monotone_nat_of_le_succ
  intro i
  change A.position i - i ≤ A.position (i + 1) - (i + 1)
  have h : A.position i < A.position (i + 1) := A.position_strict (Nat.lt_succ_self i)
  omega

/-- Recover a representative from the increasing enumeration of any infinite set. -/
noncomputable def decode (A : Pattern) : Rate where
  toFun n := 2 ^ (A.position (Nat.log 2 n) - Nat.log 2 n) - 1
  mono := fun _ _ h => Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (residual_mono A (Nat.log_mono_right h))) 1

theorem marks_decode (A : Pattern) : marks (decode A) = A := by
  have h (i : ℕ) : tick (decode A) i = A.position i := by
    have hi : i ≤ A.position i := A.position_strict.id_le i
    change i + Nat.log 2 ((2 ^ (A.position (Nat.log 2 (2 ^ i)) - Nat.log 2 (2 ^ i)) - 1) + 1) = _
    rw [Nat.log_pow (by decide), Nat.sub_add_cancel (Nat.two_pow_pos _), Nat.log_pow (by decide)]
    omega
  apply Pattern.ext
  change Set.range (tick (decode A)) = A.carrier
  rw [funext h, A.range_position]

noncomputable def encode : Growth → CountClass :=
  Quotient.map marks fun f g h =>
    ⟨(affineLE_iff_counts f g).1 h.1, (affineLE_iff_counts g f).1 h.2⟩

theorem encode_classOf (f : Rate) : encode (classOf f) = countClass (marks f) := rfl

theorem encode_le_iff (x y : Growth) : encode x ≤ encode y ↔ x ≤ y := by
  induction x, y using Quotient.inductionOn₂ with
  | _ f g => exact (affineLE_iff_counts f g).symm

private theorem encode_surjective : Function.Surjective encode := by
  intro a
  induction a using Quotient.inductionOn with
  | _ A => exact ⟨classOf (decode A), (encode_classOf _).trans (congrArg countClass (marks_decode A))⟩

/-- The entire affine growth order is isomorphic to infinite subsets of the naturals
ordered by a uniformly bounded deficit of prefix counts. -/
noncomputable def growthOrderIso : Growth ≃o CountClass :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff encode encode_le_iff) encode_surjective

/-- Positions of the positive powers of two, beginning with one. -/
def powers : Pattern :=
  ofSequence (fun i => 2 ^ i) (fun _ _ h => Nat.pow_lt_pow_right (by decide) h)

private theorem powers_position (i : ℕ) : powers.position i = 2 ^ i := position_ofSequence ..

/-- The monomial of degree `k`. -/
def monomial (k : ℕ) : Rate := ⟨fun n => n ^ k, fun _ _ h => Nat.pow_le_pow_left h k⟩

/-- One mark every `k + 1` positions, starting at zero. -/
def progression (k : ℕ) : Pattern :=
  ofSequence (fun i => (k + 1) * i) (fun _ _ h => Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_succ k))

/-- Polynomial degree `k` corresponds to the multiples of `k + 1`. -/
theorem monomial_image (k : ℕ) : growthOrderIso (classOf (monomial k)) = countClass (progression k) := by
  have hp (i : ℕ) : (progression k).position i = (k + 1) * i := position_ofSequence ..
  have hs (i : ℕ) : i * k ≤ sample (monomial k) i ∧ sample (monomial k) i ≤ i * k + 1 := by
    change _ ≤ Nat.log 2 ((2 ^ i) ^ k + 1) ∧ Nat.log 2 ((2 ^ i) ^ k + 1) ≤ _
    rw [← Nat.pow_mul]
    have lt := Nat.two_pow_pos (i * k)
    constructor
    · calc
        i * k = Nat.log 2 (2 ^ (i * k)) := (Nat.log_pow (by decide) _).symm
        _ ≤ _ := Nat.log_mono_right (Nat.le_succ _)
    · calc
        _ ≤ Nat.log 2 (2 ^ (i * k + 1)) := Nat.log_mono_right (by rw [Nat.pow_succ]; omega)
        _ = _ := Nat.log_pow (by decide) _
  change countClass (marks (monomial k)) = countClass (progression k)
  apply le_antisymm
  · refine ⟨1, (shift_iff_counts _ _ 1).1 fun i => ?_⟩
    rw [marks_position, hp, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_comm k i]
    have := (hs i).2
    omega
  · refine ⟨0, (shift_iff_counts _ _ 0).1 fun i => ?_⟩
    simp only [hp, marks_position, Nat.add_zero, Nat.add_mul, Nat.one_mul, Nat.mul_comm k i]
    have := (hs i).1
    omega

private theorem exponential_position (i : ℕ) : (marks exponential).position i = i + 2 ^ i := by
  rw [marks_position]
  congr 1
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact Nat.le_succ _
  · change 2 ^ (2 ^ i) + 1 < 2 ^ (2 ^ i + 1)
    rw [Nat.pow_succ]
    have h : 2 ^ 1 ≤ 2 ^ (2 ^ i) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos i)
    rw [Nat.pow_one] at h
    omega

/-- The exponential class corresponds to the set of powers of two. -/
theorem exponential_image : growthOrderIso (classOf exponential) = countClass powers := by
  change countClass (marks exponential) = countClass powers
  apply le_antisymm
  · refine ⟨1, (shift_iff_counts _ _ 1).1 fun i => ?_⟩
    rw [exponential_position, powers_position, Nat.pow_succ]
    have := Nat.lt_two_pow_self (n := i)
    omega
  · refine ⟨0, (shift_iff_counts _ _ 0).1 fun i => ?_⟩
    rw [powers_position, Nat.add_zero, exponential_position]
    omega

/-- A rate is at most exponential exactly when its counts stay within a fixed
one-sided bound of the counts of powers of two. -/
theorem below_exponential_iff (f : Rate) :
    AffineLE f exponential ↔ ∃ d, ∀ n, powers.count n ≤ (marks f).count n + d := by
  change classOf f ≤ classOf exponential ↔ growthOrderIso (classOf f) ≤ countClass powers
  rw [← exponential_image, growthOrderIso.le_iff_le]

/-- An exact order type for the subposet asked for in part one of the question. -/
noncomputable def belowExponentialOrderIso :
    Set.Iic (classOf exponential) ≃o Set.Iic (countClass powers) where
  toFun x := ⟨growthOrderIso x.val, exponential_image ▸ growthOrderIso.monotone x.property⟩
  invFun a := ⟨growthOrderIso.symm a.val, by
    apply growthOrderIso.le_iff_le.mp
    rw [OrderIso.apply_symm_apply, exponential_image]
    exact a.property⟩
  left_inv x := Subtype.ext (growthOrderIso.symm_apply_apply _)
  right_inv a := Subtype.ext (growthOrderIso.apply_symm_apply _)
  map_rel_iff' := growthOrderIso.le_iff_le

/-- A finite prefix of one rate can be followed by a tail in any prescribed
affine growth class. -/
theorem finite_prefix_realizes (f g : Rate) (N : ℕ) :
    ∃ h : Rate, (∀ n ≤ N, h n = f n) ∧ classOf h = classOf g := by
  let h : Rate :=
    { toFun := fun n => if n ≤ N then f n else f N + g n
      mono := by
        intro a b hab
        by_cases hb : b ≤ N
        · simpa [hb, hab.trans hb] using f.mono hab
        · by_cases ha : a ≤ N
          · simpa [hb, ha] using (f.mono ha).trans (Nat.le_add_right (f N) (g b))
          · simpa [hb, ha] using Nat.add_le_add_left (g.mono hab) (f N) }
  let c := f N + N + 1
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hcN : N < c := by dsimp [c]; omega
  have hcf : f N ≤ c := by dsimp [c]; omega
  have hmul (v : ℕ) : v ≤ c * v := by simpa using Nat.mul_le_mul_right v hc
  refine ⟨h, fun n hn => by simp [h, hn], le_antisymm ?_ ?_⟩
  all_goals
    refine ⟨c, hc, fun n => ?_⟩
    have hscale : n ≤ c * n + c := (hmul n).trans (Nat.le_add_right _ _)
    have hg := g.mono hscale
  · have hout := hmul (g (c * n + c))
    change (if n ≤ N then f n else f N + g n) ≤ _
    split_ifs with hn
    · exact (f.mono hn).trans (hcf.trans (Nat.le_add_left _ _))
    · omega
  · have hn : ¬ c * n + c ≤ N := by omega
    change g n ≤ c * (if c * n + c ≤ N then f (c * n + c) else f N + g (c * n + c)) + c
    simp only [hn, ↓reduceIte]
    have hout := hmul (f N + g (c * n + c))
    omega

/-- One precise interpretation of finite observability. If any finite prefix
forces the value of a growth invariant, the invariant is constant everywhere
below exponential. -/
theorem finite_observation_forces_constant {β : Type*}
    (I : Set.Iic (classOf exponential) → β) (f : Rate)
    (hf : classOf f ≤ classOf exponential) (N : ℕ)
    (determined : ∀ (g : Rate) (hg : classOf g ≤ classOf exponential),
      (∀ n ≤ N, g n = f n) → I ⟨classOf g, hg⟩ = I ⟨classOf f, hf⟩)
    (x : Set.Iic (classOf exponential)) : I x = I ⟨classOf f, hf⟩ := by
  have rep (y : Growth) : ∃ g : Rate, classOf g = y := by
    induction y using Antisymmetrization.ind with
    | _ g => exact ⟨g, rfl⟩
  obtain ⟨g, hg⟩ := rep x.val
  obtain ⟨h, hpref, he⟩ := finite_prefix_realizes f g N
  have hclass := he.trans hg
  have hle : classOf h ≤ classOf exponential := hclass ▸ x.property
  have hsub : (⟨classOf h, hle⟩ : Set.Iic (classOf exponential)) = x := Subtype.ext hclass
  exact (congrArg I hsub.symm).trans (determined h hle hpref)

end OrderType

end GrowthInterval

namespace GrowthInterval.FormalReview

/-- Growth types at most exponential in the affine order of the question. -/
abbrev BelowExp := Set.Iic (classOf exponential)

private def zeroRate : Rate := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

private theorem bounded_iff (f : Rate) :
    classOf f ≤ classOf zeroRate ↔ ∃ k : ℕ, ∀ n, f n ≤ k := by
  rw [classOf_le_iff]
  change (∃ c : ℕ, 0 < c ∧ ∀ n, f n ≤ c * 0 + c) ↔ _
  simp only [Nat.mul_zero, Nat.zero_add]
  constructor
  · rintro ⟨c, _, h⟩
    exact ⟨c, h⟩
  · rintro ⟨k, h⟩
    exact ⟨k + 1, Nat.zero_lt_succ _, fun n => (h n).trans (Nat.le_succ k)⟩

private theorem inf_bounded (x y : Growth) :
    x ⊓ y ≤ classOf zeroRate ↔ x ≤ classOf zeroRate ∨ y ≤ classOf zeroRate := by
  induction x using Antisymmetrization.ind with
  | _ f =>
    induction y using Antisymmetrization.ind with
    | _ g =>
      change classOf (f.pointwiseMin g) ≤ _ ↔ classOf f ≤ _ ∨ classOf g ≤ _
      rw [bounded_iff, bounded_iff, bounded_iff]
      constructor
      · rintro ⟨k, h⟩
        by_cases hf : ∀ n, f n ≤ k
        · exact Or.inl ⟨k, hf⟩
        · obtain ⟨i, hi⟩ := not_forall.mp hf
          refine Or.inr ⟨k, fun j => ?_⟩
          have hb : min (f (max i j)) (g (max i j)) ≤ k := h (max i j)
          have hfi := f.mono (le_max_left i j)
          have hgj := g.mono (le_max_right i j)
          omega
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · exact ⟨k, fun n => (min_le_left (f n) (g n)).trans (hk n)⟩
        · exact ⟨k, fun n => (min_le_right (f n) (g n)).trans (hk n)⟩

private noncomputable def unboundedBit (x : Growth) : Bool := by
  classical
  exact if x ≤ classOf zeroRate then false else true

/-- Bounded growth maps to false and unbounded growth to true. -/
private noncomputable def toTwo : LatticeHom BelowExp Bool where
  toFun x := unboundedBit x.val
  map_sup' x y := by
    change unboundedBit (x.val ⊔ y.val) = unboundedBit x.val ⊔ unboundedBit y.val
    by_cases hx : x.val ≤ classOf zeroRate <;> by_cases hy : y.val ≤ classOf zeroRate <;>
      simp [unboundedBit, sup_le_iff, hx, hy]
  map_inf' x y := by
    change unboundedBit (x.val ⊓ y.val) = unboundedBit x.val ⊓ unboundedBit y.val
    by_cases hx : x.val ≤ classOf zeroRate <;> by_cases hy : y.val ≤ classOf zeroRate <;>
      simp [unboundedBit, inf_bounded, hx, hy]

/-- Even requiring the map to attain both values of a two-element chain is possible. -/
theorem exists_surjective_chain_hom :
    ∃ h : LatticeHom BelowExp Bool, Function.Surjective h := by
  refine ⟨toTwo, ?_⟩
  intro b
  cases b with
  | false =>
    have h : classOf zeroRate ≤ classOf exponential :=
      ⟨1, by decide, fun _ => Nat.zero_le _⟩
    refine ⟨⟨classOf zeroRate, h⟩, ?_⟩
    change unboundedBit (classOf zeroRate) = false
    simp [unboundedBit]
  | true =>
    have h : classOf linear ≤ classOf exponential :=
      polynomial_interval.1.le.trans polynomial_interval.2
    have hu : ¬ classOf linear ≤ classOf zeroRate := by
      intro hb
      obtain ⟨k, hk⟩ := (bounded_iff linear).1 hb
      exact Nat.not_succ_le_self k (hk (k + 1))
    refine ⟨⟨classOf linear, h⟩, ?_⟩
    change unboundedBit (classOf linear) = true
    simp [unboundedBit, hu]

end GrowthInterval.FormalReview

namespace GrowthInterval

namespace Consequences

open Filter

private def evenPositions : AlmostSet := Germ.ofFun (fun n : ℕ => n % 2 = 0)

private theorem evenPositions_strict : ⊥ < evenPositions ∧ evenPositions < ⊤ := by
  constructor
  · apply lt_of_le_not_ge bot_le
    intro h
    change (Germ.ofFun (fun n : ℕ => n % 2 = 0) : AlmostSet) ≤ Germ.ofFun (fun _ => False) at h
    obtain ⟨n, hn⟩ := eventually_atTop.1 (Germ.coe_le.1 h)
    exact hn (2 * n) (by omega) (by omega)
  · apply lt_of_le_not_ge le_top
    intro h
    change (Germ.ofFun (fun _ : ℕ => True) : AlmostSet) ≤ Germ.ofFun (fun n => n % 2 = 0) at h
    obtain ⟨n, hn⟩ := eventually_atTop.1 (Germ.coe_le.1 h)
    have he : (2 * n + 1) % 2 = 0 := hn (2 * n + 1) (by omega) trivial
    omega

/-- In every nontrivial interval below exponential, a lattice map to any
chain identifies two strictly comparable growth types. -/
theorem comparable_in_same_fiber {L : Type*} [LinearOrder L]
    (φ : LatticeHom (Set.Iic (classOf exponential)) L) (x y : Growth)
    (hxy : x < y) (hy : y ≤ classOf exponential) :
    ∃ a b : Set.Iic (classOf exponential),
      x ≤ a.val ∧ a < b ∧ b.val ≤ y ∧ φ a = φ b := by
  obtain ⟨e, _, he⟩ := interval_embedding x y hxy
  let inclusion : LatticeHom (Set.Icc x y) (Set.Iic (classOf exponential)) :=
    { toFun := fun a => ⟨a.val, a.property.2.trans hy⟩
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl }
  let k := inclusion.comp e
  have hk : StrictMono k := by
    intro a b hab
    change e a < e b
    exact lt_of_le_not_ge ((he a b).2 hab.le) fun h => hab.not_ge ((he b a).1 h)
  rcases chain_image (φ.comp k) evenPositions with h | h
  · exact ⟨k ⊥, k evenPositions, (e ⊥).property.1, hk evenPositions_strict.1,
      (e evenPositions).property.2, h.symm⟩
  · exact ⟨k evenPositions, k ⊤, (e evenPositions).property.1, hk evenPositions_strict.2,
      (e ⊤).property.2, h⟩

private def repeatBits (A : Set ℕ) : AlmostSet := Germ.ofFun (fun n : ℕ =>
  (Nat.unpair (Nat.unpair n).1).1 ∈ A ↔ (Nat.unpair (Nat.unpair n).1).2 = 0)

private theorem repeatBits_le_iff (A B : Set ℕ) : repeatBits A ≤ repeatBits B ↔ A = B := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := eventually_atTop.1 (Germ.coe_le.1 h)
    have hcol (i b : ℕ) : (i ∈ A ↔ b = 0) → (i ∈ B ↔ b = 0) := by
      change (i ∈ A ↔ b = 0) ≤ (i ∈ B ↔ b = 0)
      simpa only [Nat.unpair_pair] using hn (Nat.pair (Nat.pair i b) n) (Nat.right_le_pair _ _)
    ext i
    have h₀ := hcol i 0
    have h₁ := hcol i 1
    simp at h₀ h₁
    tauto
  · rintro rfl
    exact le_rfl

/-- Every strict interval contains a family indexed by all subsets of the
naturals in which two members are comparable exactly when the indices agree. -/
theorem interval_antichain (x y : Growth) (hxy : x < y) :
    ∃ e : Set ℕ → Set.Icc x y, ∀ A B, e A ≤ e B ↔ A = B := by
  obtain ⟨e, _, he⟩ := interval_embedding x y hxy
  exact ⟨fun A => e (repeatBits A), fun A B => (he _ _).trans (repeatBits_le_iff A B)⟩

/-- No countable family of growth types exhausts even the interior of a strict interval. -/
theorem interval_escapes_countable {ι : Type*} [Countable ι] (F : ι → Growth)
    (x y : Growth) (hxy : x < y) : ∃ z ∈ Set.Ioo x y, ∀ i, z ≠ F i := by
  classical
  obtain ⟨e, he⟩ := interval_antichain x y hxy
  have hinterior (A : Set ℕ) : (e A).val ∈ Set.Ioo x y := by
    obtain ⟨B, hB⟩ := exists_ne A
    constructor
    · apply lt_of_le_not_ge (e A).property.1
      intro hx
      exact hB ((he _ _).1 (show (e A).val ≤ (e B).val from hx.trans (e B).property.1)).symm
    · apply lt_of_le_not_ge (e A).property.2
      intro hy
      exact hB ((he _ _).1 (show (e B).val ≤ (e A).val from (e B).property.2.trans hy))
  by_contra h
  have hall (A : Set ℕ) : ∃ i, (e A).val = F i := by
    by_contra! hn
    exact h ⟨(e A).val, hinterior A, hn⟩
  choose idx hidx using hall
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat ι
  apply Function.cantor_injective (code ∘ idx)
  intro A B hAB
  have heq : idx A = idx B := hcode hAB
  apply (he A B).1
  change (e A).val ≤ (e B).val
  rw [hidx A, hidx B, heq]

end Consequences

end GrowthInterval

namespace GrowthInterval.Dehn

theorem IsDehnFunction.unique {α : Type*} {R : Set (FreeGroup α)} {f g : ℕ → ℕ}
    (hf : IsDehnFunction R f) (hg : IsDehnFunction R g) : f = g := by
  funext n
  exact le_antisymm ((hf n _).2 ((hg n _).1 le_rfl)) ((hg n _).2 ((hf n _).1 le_rfl))

def RealizedByFinitePresentation (x : Growth) : Prop :=
  ∃ (P : PresentationCode) (f : Rate), IsDehnFunction (relators P) f ∧ classOf f = x

/-- There are growth types in the interior of every strict interval that cannot be
realized by any finite presentation. This applies to intervals above exponential too. -/
theorem unrealized_in_every_interval (x y : Growth) (h : x < y) :
    ∃ z ∈ Set.Ioo x y, ¬ RealizedByFinitePresentation z := by
  classical
  let chooseRate (P : PresentationCode) : Rate :=
    if hex : ∃ f : Rate, IsDehnFunction (relators P) f then hex.choose else linear
  obtain ⟨z, hz, havoid⟩ := Consequences.interval_escapes_countable
    (fun P => classOf (chooseRate P)) x y h
  refine ⟨z, hz, ?_⟩
  rintro ⟨P, f, hf, rfl⟩
  have hex : ∃ g : Rate, IsDehnFunction (relators P) g := ⟨f, hf⟩
  have hchosen : IsDehnFunction (relators P) (chooseRate P) := by
    simpa [chooseRate, hex] using hex.choose_spec
  have hfun := hf.unique hchosen
  exact havoid P (congrArg classOf (by
    have extRate {a b : Rate} (hab : a.toFun = b.toFun) : a = b := by
      cases a; cases b; congr
    exact extRate hfun))

end GrowthInterval.Dehn

namespace GrowthInterval.Dehn

private theorem Filling.product {α : Type*} {R : Set (FreeGroup α)}
    {g h : FreeGroup α} {k l : ℕ} (hg : Filling R g k) (hh : Filling R h l) :
    Filling R (g * h) (k + l) := by
  induction hg with
  | empty => simpa using hh
  | cons u r b hr _ ih =>
    simpa only [Nat.succ_add, mul_assoc] using Filling.cons u r b hr ih

private theorem Filling.single {α : Type*} {R : Set (FreeGroup α)}
    (u r : FreeGroup α) (b : Bool) (hr : r ∈ R) :
    Filling R (u * (if b then r else r⁻¹) * u⁻¹) 1 := by
  simpa only [mul_one] using Filling.cons u r b hr Filling.empty

private theorem Filling.inverse {α : Type*} {R : Set (FreeGroup α)}
    {g : FreeGroup α} {k : ℕ} (hg : Filling R g k) : Filling R g⁻¹ k := by
  induction hg with
  | empty => simpa only [inv_one] using (Filling.empty : Filling R 1 0)
  | cons u r b hr _ ih =>
    have h := ih.product (Filling.single u r (!b) hr)
    cases b <;> simpa [mul_assoc] using h

/-- A null word is precisely a free-group product of conjugates of signed relators. -/
theorem null_iff_filling {α : Type*} (R : Set (FreeGroup α)) (g : FreeGroup α) :
    PresentedGroup.mk R g = 1 ↔ ∃ k, Filling R g k := by
  constructor
  · intro hg
    have h := PresentedGroup.mk_eq_one_iff.mp hg
    refine Subgroup.closure_induction (fun x hx => ?_) ⟨0, Filling.empty⟩
      (fun _ _ _ _ ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, hk.product hl⟩)
      (fun _ _ ⟨k, hk⟩ => ⟨k, hk.inverse⟩) h
    obtain ⟨r, hr, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨u, rfl⟩ := isConj_iff.1 hc
    exact ⟨1, Filling.single u r true hr⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | empty => exact map_one _
    | cons u r b hr _ ih =>
      cases b <;> simp [PresentedGroup.one_of_mem hr, ih]

namespace FiniteTable

theorem mem_words {d : ℕ} (w : Word d) (n : ℕ) : w ∈ words d n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w => simp [words, ih]

def relSet {d : ℕ} (S : Word d → Bool) : Set (FreeGroup (Fin d)) :=
  {r | ∃ w, S w = true ∧ FreeGroup.mk w = r}

private theorem cert_fills {d : ℕ} (S : Word d → Bool) (cs : Certificate d)
    (h : allowed S cs = true) : Filling (relSet S) (evaluate cs) cs.length := by
  induction cs with
  | nil => exact Filling.empty
  | cons a cs ih =>
    obtain ⟨u, r, b⟩ := a
    have hb : S r = true ∧ allowed S cs = true := by simpa [allowed] using h
    exact Filling.cons (FreeGroup.mk u) (FreeGroup.mk r) b ⟨r, hb.1, rfl⟩ (ih hb.2)

private theorem filling_has_cert {d : ℕ} {S : Word d → Bool} {g : FreeGroup (Fin d)} {k : ℕ}
    (h : Filling (relSet S) g k) :
    ∃ cs : Certificate d, allowed S cs = true ∧ evaluate cs = g ∧ cs.length = k := by
  induction h with
  | empty => exact ⟨[], rfl, rfl, rfl⟩
  | cons u r b hr _ ih =>
    obtain ⟨v, hv, rfl⟩ := hr
    obtain ⟨cs, hallow, heval, hlen⟩ := ih
    refine ⟨(u.toWord, v, b) :: cs, ?_, ?_, ?_⟩
    · simpa [allowed, hv] using hallow
    · simp only [evaluate, FreeGroup.mk_toWord, heval]
    · simp [hlen]

theorem certified_iff {d : ℕ} (S : Word d → Bool) (g : FreeGroup (Fin d)) :
    Certified S g ↔ PresentedGroup.mk (relSet S) g = 1 := by
  rw [null_iff_filling]
  constructor
  · rintro ⟨cs,h,rfl⟩
    exact ⟨_,cert_fills S cs h⟩
  · rintro ⟨_,h⟩
    obtain ⟨cs,ha,he,_⟩ := filling_has_cert h
    exact ⟨cs,ha,he⟩

private theorem costs_sound {d : ℕ} {S : Word d → Bool} {w : Word d} {t k : ℕ}
    (h : k ∈ costs S w t) : Filling (relSet S) (FreeGroup.mk w) k := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 h
  unfold testCode at hj
  split at hj
  · simp at hj
  · rename_i cs hcs
    split at hj
    · rename_i ha
      obtain ⟨ha, he⟩ := ha
      have hk := Finset.mem_singleton.mp hj
      exact he ▸ hk ▸ cert_fills S cs ha
    · simp at hj

private theorem costs_complete {d : ℕ} {S : Word d → Bool} {w : Word d} {k : ℕ}
    (h : Filling (relSet S) (FreeGroup.mk w) k) : ∃ T, ∀ t ≥ T, k ∈ costs S w t := by
  obtain ⟨cs, ha, he, hl⟩ := filling_has_cert h
  refine ⟨Encodable.encode cs + 1, fun t ht => Finset.mem_biUnion.2
    ⟨Encodable.encode cs, Finset.mem_range.2 (by omega), ?_⟩⟩
  simp [testCode, Encodable.encodek, ha, he, hl]

noncomputable def leastCost {d : ℕ} (S : Word d → Bool) (w : Word d) : ℕ := by
  classical
  exact if h : ∃ k, Filling (relSet S) (FreeGroup.mk w) k then Nat.find h else 0

private theorem cost_stabilizes {d : ℕ} (S : Word d → Bool) (w : Word d) :
    ∃ T, ∀ t ≥ T, stageCost S w t = leastCost S w := by
  classical
  by_cases h : ∃ k, Filling (relSet S) (FreeGroup.mk w) k
  · obtain ⟨T, hT⟩ := costs_complete (Nat.find_spec h)
    refine ⟨T, fun t ht => ?_⟩
    have hm := hT t ht
    have hn : (costs S w t).Nonempty := ⟨_, hm⟩
    simp [stageCost, hn, leastCost, h]
    exact le_antisymm (Finset.min'_le _ _ hm) (Nat.find_min' h (costs_sound (Finset.min'_mem _ hn)))
  · refine ⟨0, fun t _ => ?_⟩
    have he : ¬ (costs S w t).Nonempty := fun ⟨k, hk⟩ => h ⟨k, costs_sound hk⟩
    simp [stageCost, he, leastCost, h]

noncomputable def exactRate {d : ℕ} (S : Word d → Bool) : Rate where
  toFun n := (words d n).sup (leastCost S)
  mono := by
    intro a b hab
    apply Finset.sup_le
    intro w hw
    exact Finset.le_sup (f := leastCost S) ((mem_words _ _).2 (((mem_words _ _).1 hw).trans hab))

theorem table_stabilizes {d : ℕ} (S : Word d → Bool) (n : ℕ) :
    ∃ T, ∀ t ≥ T, table S n t = exactRate S n := by
  classical
  choose τ hτ using cost_stabilizes S
  refine ⟨(words d n).sup τ, fun t ht => ?_⟩
  apply Finset.sup_congr rfl
  intro w hw
  exact hτ w t ((Finset.le_sup hw).trans ht)

theorem exactRate_isDehn {d : ℕ} (S : Word d → Bool) :
    IsDehnFunction (relSet S) (exactRate S) := by
  classical
  intro n k
  constructor
  · intro h w hw hnull
    have hex := (null_iff_filling _ _).1 hnull
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    have hle := Finset.le_sup (f := leastCost S) ((mem_words w n).2 hw)
    exact (show Nat.find hex ≤ exactRate S n by simpa [leastCost, hex, exactRate] using hle).trans h
  · intro h
    apply Finset.sup_le
    intro w hw
    by_cases hex : ∃ j, Filling (relSet S) (FreeGroup.mk w) j
    · obtain ⟨j, hj, hfill⟩ := h w ((mem_words _ _).1 hw) ((null_iff_filling _ _).2 hex)
      simpa [leastCost, hex] using (Nat.find_min' hex hfill).trans hj
    · simp [leastCost, hex]

theorem matches_iff {f g : Rate} {D : ℕ → ℕ → ℕ}
    (hD : ∀ n, ∃ T, ∀ t ≥ T, D n t = g n) : Matches f D ↔ classOf g = classOf f := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have bounds (n : ℕ) : f n ≤ a * g (a * n + a) + a ∧ g n ≤ b * f (b * n + b) + b := by
      obtain ⟨s, hs⟩ := h n
      obtain ⟨u, hu⟩ := hD (a * n + a)
      obtain ⟨v, hv⟩ := hD n
      let t := max s (max u v)
      have hpair := hs t (le_max_left _ _)
      rw [hu t ((le_max_left _ _).trans (le_max_right _ _)),
        hv t ((le_max_right _ _).trans (le_max_right _ _))] at hpair
      exact hpair
    exact le_antisymm ((classOf_le_iff g f).2 ⟨b, hb, fun n => (bounds n).2⟩)
      ((classOf_le_iff f g).2 ⟨a, ha, fun n => (bounds n).1⟩)
  · intro h
    obtain ⟨a, ha, hfg⟩ := (classOf_le_iff f g).1 h.ge
    obtain ⟨b, hb, hgf⟩ := (classOf_le_iff g f).1 h.le
    refine ⟨a, b, ha, hb, fun n => ?_⟩
    obtain ⟨s, hs⟩ := hD (a * n + a)
    obtain ⟨u, hu⟩ := hD n
    refine ⟨max s u, fun t ht => ?_⟩
    rw [hs t ((le_max_left _ _).trans ht), hu t ((le_max_right _ _).trans ht)]
    exact ⟨hfg n, hgf n⟩

/-- A necessary and sufficient numerical criterion with only number quantifiers.
The right side uses finite word and free-reduction computations. -/
theorem finite_realization_iff (f : Rate) :
    RealizedByFinitePresentation (classOf f) ↔ ∃ e : ℕ, Matches f (numberTable e) := by
  have hrel (P : PresentationCode) :
      relSet (fun w => decide (w ∈ P.2)) = relators P := by
    ext r
    simp [relSet, relators]
  constructor
  · rintro ⟨P, g, hg, hx⟩
    refine ⟨Encodable.encode P, ?_⟩
    have hp : readPresentation (Encodable.encode P) = P := by simp [readPresentation, Encodable.encodek]
    rw [numberTable, hp]
    let S := fun w => decide (w ∈ P.2)
    have hdehn : IsDehnFunction (relators P) (exactRate S) := hrel P ▸ exactRate_isDehn S
    apply (matches_iff (g := g) (fun n => ?_)).2 hx
    change ∃ T, ∀ t ≥ T, table S n t = g n
    simpa only [show (exactRate S).toFun = g.toFun from hdehn.unique hg] using table_stabilizes S n
  · rintro ⟨e, he⟩
    let P := readPresentation e
    let S := fun w => decide (w ∈ P.2)
    exact ⟨P, exactRate S, hrel P ▸ exactRate_isDehn S, (matches_iff (table_stabilizes S)).1 he⟩

/-- Allow an arbitrary set of relators on a finite alphabet, with no exponential bound. -/
def RealizedByPresentation (x : Growth) : Prop :=
  ∃ (d : ℕ) (R : Set (FreeGroup (Fin d))) (g : Rate), IsDehnFunction R g ∧ classOf g = x

theorem realization_iff_oracle_table (f : Rate) :
    RealizedByPresentation (classOf f) ↔ ∃ (d : ℕ) (S : Word d → Bool), Matches f (table S) := by
  classical
  constructor
  · rintro ⟨d, R, g, hg, hx⟩
    let S := fun w : Word d => decide (FreeGroup.mk w ∈ R)
    have hR : relSet S = R := by
      ext r
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [S] using hw
      · intro hr
        exact ⟨r.toWord, by simpa [S, FreeGroup.mk_toWord] using hr, FreeGroup.mk_toWord⟩
    have hdehn : IsDehnFunction R (exactRate S) := hR ▸ exactRate_isDehn S
    refine ⟨d, S, (matches_iff (g := g) (fun n => ?_)).2 hx⟩
    simpa only [show (exactRate S).toFun = g.toFun from hdehn.unique hg] using table_stabilizes S n
  · rintro ⟨d, S, h⟩
    exact ⟨d, relSet S, exactRate S, exactRate_isDehn S, (matches_iff (table_stabilizes S)).1 h⟩

end FiniteTable

end GrowthInterval.Dehn

namespace GrowthInterval.Dehn.FiniteTable

private theorem list_relators {d : ℕ} (L : List (Word d)) :
    relSet (listOracle L) = L.toFinset.image FreeGroup.mk := by
  classical ext r; simp [relSet,listOracle]

theorem finite_quotient_iff {α : Type*} (rels : Set (FreeGroup α)) (isNull : List (α × Bool) → Prop)
    (correct : ∀ w, isNull w ↔ PresentedGroup.mk rels (FreeGroup.mk w) = 1) :
    FiniteQuotientCode isNull ↔ Group.IsFinitelyPresented (PresentedGroup rels) := by
  classical
  constructor
  · rintro ⟨m,L,F,hker,hsur⟩
    let R := relSet (listOracle L)
    let ψ := (PresentedGroup.mk R).comp (substitution F)
    have null (w : FreeGroup α) : PresentedGroup.mk rels w = 1 ↔ ψ w = 1 := by
      simpa only [correct,certified_iff,FreeGroup.mk_toWord,ψ,R,MonoidHom.comp_apply] using hker w.toWord
    have sur : Function.Surjective ψ := by
      intro z
      obtain ⟨v,rfl⟩ := PresentedGroup.mk_surjective R z
      obtain ⟨w,hw⟩ := hsur v.toWord
      refine ⟨FreeGroup.mk w,?_⟩
      have hx := (certified_iff ..).1 hw
      rw [FreeGroup.mk_toWord,map_mul,map_inv,mul_inv_eq_one] at hx
      exact hx
    have he : Subgroup.normalClosure rels = ψ.ker := by
      ext g
      exact PresentedGroup.mk_eq_one_iff.symm.trans (null g)
    have iso : PresentedGroup rels ≃* PresentedGroup R :=
      (QuotientGroup.quotientMulEquivOfEq he).trans (QuotientGroup.quotientKerEquivOfSurjective ψ sur)
    have hrf : R.Finite := by rw [show R = _ from list_relators L]; exact Finset.finite_toSet _
    let _ : Finite R := hrf
    exact Group.IsFinitelyPresented.equiv iso.symm
  · intro hf
    let _ := hf
    obtain ⟨m,R,hr,⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup
      (G := PresentedGroup rels)
    let L := hr.toFinset.toList.map FreeGroup.toWord
    have heq : relSet (listOracle L) = R := by
      ext r
      simp [relSet,listOracle,L,FreeGroup.mk_toWord]
    let φ := e.toMonoidHom.comp (PresentedGroup.mk rels)
    choose p hp using fun i : α => PresentedGroup.mk_surjective R (φ (FreeGroup.of i))
    let F (i : α) := (p i).toWord
    have same : (PresentedGroup.mk R).comp (substitution F) = φ := by
      ext i
      simpa [substitution,F,FreeGroup.mk_toWord] using hp i
    have ev (w : FreeGroup α) : PresentedGroup.mk R (substitution F w) = e (PresentedGroup.mk rels w) :=
      DFunLike.congr_fun same w
    refine ⟨m,L,F,?_,?_⟩
    · intro w
      rw [correct,certified_iff,heq,ev,MulEquiv.map_eq_one_iff]
    · intro z
      obtain ⟨g,hg⟩ := (e.surjective.comp (PresentedGroup.mk_surjective rels)) (PresentedGroup.mk R (FreeGroup.mk z))
      refine ⟨g.toWord,?_⟩
      apply (certified_iff ..).2
      rw [heq,map_mul,map_inv,mul_inv_eq_one,FreeGroup.mk_toWord,ev]
      exact hg

theorem finite_model_iff {d : ℕ} (S : Word d → Bool) :
    HasFiniteModel S ↔ Group.IsFinitelyPresented (PresentedGroup (relSet S)) :=
  finite_quotient_iff (relSet S) _ (fun w => certified_iff S (FreeGroup.mk w))

theorem abstract_fp_realization_iff (f : Rate) :
    (∃ (d : ℕ) (R : Set (FreeGroup (Fin d))) (g : Rate),
      Group.IsFinitelyPresented (PresentedGroup R) ∧ IsDehnFunction R g ∧ classOf g = classOf f) ↔
      ∃ (d : ℕ) (S : Word d → Bool), HasFiniteModel S ∧ Matches f (table S) := by
  classical
  constructor
  · rintro ⟨d,R,g,hfp,hg,hc⟩
    let S (w : Word d) := decide (FreeGroup.mk w ∈ R)
    have hR : relSet S = R := by
      ext r
      constructor
      · rintro ⟨w,hw,rfl⟩
        simpa [S] using hw
      · intro hr
        exact ⟨r.toWord,by simpa [S,FreeGroup.mk_toWord] using hr,FreeGroup.mk_toWord⟩
    have hdehn : IsDehnFunction R (exactRate S) := hR ▸ exactRate_isDehn S
    refine ⟨d,S,(finite_model_iff S).2 (hR ▸ hfp),(matches_iff (g := g) (fun n => ?_)).2 hc⟩
    simpa only [show (exactRate S).toFun = g.toFun from hdehn.unique hg] using table_stabilizes S n
  · rintro ⟨d,S,hm,h⟩
    exact ⟨d,relSet S,exactRate S,(finite_model_iff S).1 hm,exactRate_isDehn S,
      (matches_iff (table_stabilizes S)).1 h⟩

end GrowthInterval.Dehn.FiniteTable

namespace GrowthInterval.Consistency

namespace Query

@[simp] theorem run_pure {α : Type} (a : ℕ → ℕ) (x : α) :
    (pure x : Query α).run a = x := rfl

@[simp] theorem run_bind {α β : Type} (a : ℕ → ℕ) (q : Query α) (f : α → Query β) :
    (q >>= f).run a = (f (q.run a)).run a := by
  induction q with
  | pure => rfl
  | read i next ih => exact ih (a i)

@[simp] theorem run_get (a : ℕ → ℕ) (i : ℕ) : (get i).run a = a i := rfl

theorem run_congr {α : Type} (q : Query α) {a a' b : ℕ → ℕ} (ha : ∀ i, a i ≤ b i)
    (h : ∀ i < q.radius b, a i = a' i) : q.run a = q.run a' := by
  induction q with
  | pure => rfl
  | read i next ih =>
    have hi : a i = a' i := h i ((Nat.lt_succ_self i).trans_le (le_max_left _ _))
    change (next (a i)).run a = (next (a' i)).run a'
    rw [← hi]
    apply ih
    intro j hj
    apply h j
    exact hj.trans_le ((Finset.le_sup (f := fun k => (next k).radius b)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (ha i)))).trans (le_max_right _ _))

end Query

instance (tests : ℕ → Query Bool) (b : ℕ → ℕ) (n : ℕ) : Decidable (FinitePass tests b n) :=
  inferInstanceAs (Decidable (∃ p : (i : Fin (prefixLength tests b n)) → Fin (b i + 1),
    ∀ j : Fin n, (tests j).run (padded p) = true))

private def Node (tests : ℕ → Query Bool) (b : ℕ → ℕ) (n : ℕ) :=
  {p : (i : Fin n) → Fin (b i + 1) //
    ∃ a : ℕ → ℕ, (∀ i, a i ≤ b i) ∧ (∀ j < n, (tests j).run a = true) ∧
      ∀ i : Fin n, a i = p i}

private instance (tests : ℕ → Query Bool) (b : ℕ → ℕ) (n : ℕ) : Finite (Node tests b n) := by
  unfold Node
  infer_instance

private def restrict {tests : ℕ → Query Bool} {b : ℕ → ℕ} {i j : ℕ} (h : i ≤ j)
    (p : Node tests b j) : Node tests b i := by
  refine ⟨fun t => p.val (t.castLE h), ?_⟩
  obtain ⟨a, hb, ha, hp⟩ := p.property
  exact ⟨a, hb, fun k hk => ha k (hk.trans_le h), fun t => hp (t.castLE h)⟩

/-- A global numerical model exists exactly when some coordinate bounds make
every finite test problem feasible. No compatibility is assumed of the finite witnesses. -/
theorem model_iff_finite (tests : ℕ → Query Bool) :
    (∃ a : ℕ → ℕ, ∀ j, (tests j).run a = true) ↔
      ∃ b : ℕ → ℕ, ∀ n, FinitePass tests b n := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun n => ?_⟩
    let m := prefixLength tests a n
    let p (i : Fin m) : Fin (a i + 1) := ⟨a i, Nat.lt_succ_self _⟩
    refine ⟨p, fun j => ?_⟩
    rw [← ha j]
    symm
    refine (tests j).run_congr (b := a) (fun _ => le_rfl) (fun i hi => ?_)
    have hj : (tests j).radius a ≤ m :=
      Finset.le_sup (f := fun i => (tests i).radius a) (Finset.mem_range.2 j.isLt)
    have hi' : i < prefixLength tests a n := hi.trans_le hj
    simp [padded, p, hi']
  · rintro ⟨b, hpass⟩
    have nz (n : ℕ) : Nonempty (Node tests b n) := by
      obtain ⟨p, hp⟩ := hpass n
      let a := padded p
      have hbound (j : ℕ) : a j ≤ b j := by
        dsimp [a, padded]
        split
        · rename_i hj
          exact Nat.le_of_lt_succ (p ⟨j, hj⟩).isLt
        · exact Nat.zero_le _
      exact ⟨⟨fun i => ⟨a i, Nat.lt_succ_of_le (hbound i)⟩,
        a, hbound, fun j hj => hp ⟨j,hj⟩, fun _ => rfl⟩⟩
    let (n : ℕ) : Nonempty (Node tests b n) := nz n
    obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := Node tests b)
      (fun h p => restrict h p) (by intro i p; exact Subtype.ext rfl)
      (by intro i j k hij hjk p; exact Subtype.ext rfl) (fun _ _ => Set.toFinite _)
    let a (i : ℕ) : ℕ := (f (i+1)).val (Fin.last i)
    have hab (i : ℕ) : a i ≤ b i := Nat.le_of_lt_succ ((f (i+1)).val (Fin.last i)).isLt
    have agree {i n : ℕ} (hi : i < n) : a i = (f n).val ⟨i,hi⟩ := by
      exact (congrArg (fun z : Node tests b (i+1) => ((z.val (Fin.last i)).val))
        (hf (show i+1 ≤ n from hi))).symm
    refine ⟨a, fun j => ?_⟩
    let n := max (j+1) ((tests j).radius b)
    obtain ⟨u, _, hu, hmatch⟩ := (f n).property
    have heq : (tests j).run a = (tests j).run u :=
      (tests j).run_congr hab fun i hi => by
        have hin : i < n := hi.trans_le (le_max_right _ _)
        exact (agree hin).trans (hmatch ⟨i,hin⟩).symm
    exact heq.trans (hu j ((Nat.lt_succ_self _).trans_le (le_max_left _ _)))

end GrowthInterval.Consistency

namespace GrowthInterval.Cheeger

def Witness {V : Type*} (boundary : Finset V → ℕ) (k v : ℕ) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ A.card ≤ v ∧ k * boundary A ≤ A.card

/-- Count each edge crossing the boundary at its unique endpoint inside the finite set. -/
noncomputable def edgeBoundary {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (A : Finset V) : ℕ := A.sum fun u => (G.neighborFinset u \ A).card

end GrowthInterval.Cheeger

namespace GrowthInterval.Cheeger.Realization

open Consistency

structure Space where
  d : ℕ → ℕ → ℕ
  zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  finite_ball : ∀ x r, {y | d x y ≤ r}.Finite

noncomputable def Space.ball (X : Space) (x r : ℕ) : Finset ℕ :=
  (X.finite_ball x r).toFinset

@[simp] theorem Space.mem_ball (X : Space) (x r y : ℕ) : y ∈ X.ball x r ↔ X.d x y ≤ r :=
  (X.finite_ball x r).mem_toFinset

noncomputable def Space.boundary (X : Space) (A : Finset ℕ) : ℕ :=
  A.sum fun x => (X.ball x 1 \ A).card

/-- A common quasi-isometry constant works for maps carrying any chosen
point onto any other. Both distortion bounds and coarse surjectivity are required. -/
def Space.Homogeneous (X : Space) (C : ℕ) : Prop :=
  ∀ x y, ∃ m : ℕ → ℕ, m x = y ∧
    (∀ u v, X.d (m u) (m v) ≤ C * X.d u v + C ∧ X.d u v ≤ C * X.d (m u) (m v) + C) ∧
    ∀ v, ∃ u, X.d (m u) v ≤ C

def Realizes (W : ℕ → ℕ → Bool) : Prop :=
  ∃ (X : Space) (C : ℕ), 0 < C ∧ X.Homogeneous C ∧
    ∀ k v, W k v = true ↔ Witness X.boundary k v

def encodeSet (A : Finset ℕ) : ℕ := Encodable.encode (A.sort (· ≤ ·))

@[simp] theorem decode_encode (A : Finset ℕ) : decodeSet (encodeSet A) = A := by
  simp [decodeSet, encodeSet]

def key (tag x y z : ℕ) : ℕ := Nat.pair tag (Nat.pair x (Nat.pair y z))

structure Tables where
  dist : ℕ → ℕ → ℕ
  cap : ℕ → ℕ → ℕ
  move : ℕ → ℕ → ℕ → ℕ
  pre : ℕ → ℕ → ℕ → ℕ
  row : ℕ → ℕ
  witness : ℕ → ℕ → ℕ

def tables (a : ℕ → ℕ) : Tables :=
  ⟨fun x y => a (key 0 x y 0), fun x r => a (key 1 x r 0),
   fun x y u => a (key 2 x y u), fun x y v => a (key 3 x y v),
   fun x => a (key 4 x 0 0), fun k v => a (key 5 k v 0)⟩

def pack (B : Tables) (j : ℕ) : ℕ :=
  let (t,w) := j.unpair
  let (x,w') := w.unpair
  let (y,z) := w'.unpair
  match t with
  | 0 => B.dist x y
  | 1 => B.cap x y
  | 2 => B.move x y z
  | 3 => B.pre x y z
  | 4 => B.row x
  | 5 => B.witness x y
  | _ => 0

@[simp] theorem tables_pack (B : Tables) : tables (pack B) = B := by
  cases B
  simp [tables, pack, key, Nat.unpair_pair]

def Tables.boundary (B : Tables) (A : Finset ℕ) : ℕ := A.sum fun x => (decodeSet (B.row x) \ A).card

def Admissible (b : Finset ℕ → ℕ) (k v : ℕ) (A : Finset ℕ) : Prop :=
  A.Nonempty ∧ A.card ≤ v ∧ k * b A ≤ A.card

structure Good (C : ℕ) (W : ℕ → ℕ → Bool) (B : Tables) : Prop where
  metric : ∀ x y z, (B.dist x y = 0 ↔ x = y) ∧ B.dist x y = B.dist y x ∧
    B.dist x z ≤ B.dist x y + B.dist y z
  bounded : ∀ x r y, B.dist x y ≤ r → y ≤ B.cap x r
  sends : ∀ x y, B.move x y x = y
  controls : ∀ x y u v, B.dist (B.move x y u) (B.move x y v) ≤ C * B.dist u v + C ∧
    B.dist u v ≤ C * B.dist (B.move x y u) (B.move x y v) + C
  onto : ∀ x y v, B.dist (B.move x y (B.pre x y v)) v ≤ C
  neighbors : ∀ x y, y ∈ decodeSet (B.row x) ↔ B.dist x y ≤ 1
  attains : ∀ k v, W k v = true → Admissible B.boundary k v (decodeSet (B.witness k v))
  rules_out : ∀ k v j, Admissible B.boundary k v (decodeSet j) → W k v = true

def readField (t x y z : ℕ) := Query.get (key t x y z)

@[simp] private theorem run_return {α : Type} (a : ℕ → ℕ) (x : α) :
    (pure x : Query α).run a = x := rfl

private def sumRows (A : Finset ℕ) : List ℕ → Query ℕ
  | [] => pure 0
  | x :: xs => do
    let j ← readField 4 x 0 0
    let s ← sumRows A xs
    pure ((decodeSet j \ A).card + s)

private theorem run_sumRows (a : ℕ → ℕ) (A : Finset ℕ) (xs : List ℕ) (hx : xs.Nodup) :
    (sumRows A xs).run a = xs.toFinset.sum (fun x => (decodeSet ((tables a).row x) \ A).card) := by
  induction xs with
  | nil => simp [sumRows]
  | cons x xs ih =>
    obtain ⟨hn, hs⟩ := List.nodup_cons.1 hx
    simp [sumRows, readField, ih hs, Finset.sum_insert, hn, tables]

private def admissibleTest (k v j : ℕ) : Query Bool := do
  let A := decodeSet j
  let s ← sumRows A (A.sort (· ≤ ·))
  pure (decide (A.Nonempty ∧ A.card ≤ v ∧ k * s ≤ A.card))

private theorem run_admissible (a : ℕ → ℕ) (k v j : ℕ) :
    (admissibleTest k v j).run a = true ↔ Admissible (tables a).boundary k v (decodeSet j) := by
  simp [admissibleTest, run_sumRows a _ _ (Finset.sort_nodup _ _), Tables.boundary, Admissible]

def test (C : ℕ) (W : ℕ → ℕ → Bool) (t x y u v : ℕ) : Query Bool :=
  match t with
  | 0 => do
    let d ← readField 0 x y 0
    let d' ← readField 0 y x 0
    let e ← readField 0 x u 0
    let f ← readField 0 y u 0
    pure (decide ((d = 0 ↔ x = y) ∧ d = d' ∧ e ≤ d + f))
  | 1 => do
    let d ← readField 0 x u 0
    let b ← readField 1 x y 0
    pure (decide (d ≤ y → u ≤ b))
  | 2 => do
    let m ← readField 2 x y x
    pure (decide (m = y))
  | 3 => do
    let mu ← readField 2 x y u
    let mv ← readField 2 x y v
    let d ← readField 0 u v 0
    let e ← readField 0 mu mv 0
    pure (decide (e ≤ C*d+C ∧ d ≤ C*e+C))
  | 4 => do
    let p ← readField 3 x y u
    let m ← readField 2 x y p
    let d ← readField 0 m u 0
    pure (decide (d ≤ C))
  | 5 => do
    let j ← readField 4 x 0 0
    let d ← readField 0 x y 0
    pure (decide (y ∈ decodeSet j ↔ d ≤ 1))
  | 6 => do
    let j ← readField 5 x y 0
    let ok ← admissibleTest x y j
    pure (decide (W x y = true → ok = true))
  | 7 => do
    let ok ← admissibleTest x y u
    pure (decide (ok = true → W x y = true))
  | _ => pure true

def tests (C : ℕ) (W : ℕ → ℕ → Bool) (j : ℕ) : Query Bool :=
  let (t,r) := j.unpair
  let (x,s) := r.unpair
  let (y,w) := s.unpair
  let (u,v) := w.unpair
  test C W t x y u v

private theorem run_tests (C : ℕ) (W : ℕ → ℕ → Bool) (a : ℕ → ℕ) :
    (∀ j, (tests C W j).run a = true) ↔ Good C W (tables a) := by
  have all : (∀ j, (tests C W j).run a = true) ↔
      ∀ t x y u v, (test C W t x y u v).run a = true := by
    constructor
    · intro h t x y u v
      simpa only [tests, key, Nat.unpair_pair] using h (Nat.pair t (key x y u v))
    · intro h j
      exact h _ _ _ _ _
  rw [all]
  constructor
  · intro h
    constructor
    · exact fun x y z => of_decide_eq_true (h 0 x y z 0)
    · exact fun x r y => of_decide_eq_true (h 1 x r y 0)
    · exact fun x y => of_decide_eq_true (h 2 x y 0 0)
    · exact fun x y u v => of_decide_eq_true (h 3 x y u v)
    · exact fun x y v => of_decide_eq_true (h 4 x y v 0)
    · exact fun x y => of_decide_eq_true (h 5 x y 0 0)
    · intro k v
      simpa only [test, readField, Query.run_bind, Query.run_get, run_return, decide_eq_true_eq,
        run_admissible, tables] using h 6 k v 0 0
    · intro k v j
      simpa only [test, Query.run_bind, run_return, decide_eq_true_eq, run_admissible] using h 7 k v j 0
  · intro h t x y u v
    match t with
    | 0 => exact decide_eq_true (h.metric x y u)
    | 1 => exact decide_eq_true (h.bounded x y u)
    | 2 => exact decide_eq_true (h.sends x y)
    | 3 => exact decide_eq_true (h.controls x y u v)
    | 4 => exact decide_eq_true (h.onto x y u)
    | 5 => exact decide_eq_true (h.neighbors x y)
    | 6 => simpa only [test, readField, Query.run_bind, Query.run_get, run_return, decide_eq_true_eq,
        run_admissible, tables] using h.attains x y
    | 7 => simpa only [test, Query.run_bind, run_return, decide_eq_true_eq, run_admissible]
        using h.rules_out x y u
    | _+8 => rfl

private theorem good_of_space (X : Space) (C : ℕ) (W : ℕ → ℕ → Bool) (hm : X.Homogeneous C)
    (hw : ∀ k v, W k v = true ↔ Witness X.boundary k v) :
    ∃ B : Tables, Good C W B ∧ B.dist = X.d ∧ ∀ x, decodeSet (B.row x) = X.ball x 1 := by
  classical
  choose m hm using hm
  choose pre hp using fun x y => (hm x y).2.2
  have hwit (k v : ℕ) : ∃ A : Finset ℕ, W k v = true → Admissible X.boundary k v A := by
    by_cases h : W k v = true
    · obtain ⟨A, hA⟩ := (hw k v).1 h
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose s hs using hwit
  let B : Tables := ⟨X.d, fun x r => (X.ball x r).sup id, m, pre,
    fun x => encodeSet (X.ball x 1), fun k v => encodeSet (s k v)⟩
  have beq : B.boundary = X.boundary := by
    funext A
    simp [Tables.boundary, Space.boundary, B]
  refine ⟨B, ?_, rfl, fun x => decode_encode _⟩
  constructor
  · exact fun x y z => ⟨X.zero_iff x y, X.symm x y, X.triangle x y z⟩
  · exact fun x r y h => Finset.le_sup (f := id) ((X.mem_ball x r y).2 h)
  · exact fun x y => (hm x y).1
  · exact fun x y => (hm x y).2.1
  · exact hp
  · intro x y
    simp [B]
  · intro k v
    rw [beq]
    simpa [B] using hs k v
  · intro k v j h
    rw [beq] at h
    exact (hw k v).2 ⟨decodeSet j, h⟩

private theorem space_of_good {C : ℕ} {W : ℕ → ℕ → Bool} (B : Tables) (h : Good C W B) :
    ∃ X : Space, X.Homogeneous C ∧ (∀ k v, W k v = true ↔ Witness X.boundary k v) ∧
      X.d = B.dist ∧ ∀ x, X.ball x 1 = decodeSet (B.row x) := by
  let X : Space := {
    d := B.dist
    zero_iff := fun x y => (h.metric x y 0).1
    symm := fun x y => (h.metric x y 0).2.1
    triangle := fun x y z => (h.metric x y z).2.2
    finite_ball := fun x r => (Finset.range (B.cap x r + 1)).finite_toSet.subset
      (fun y hy => Finset.mem_range.2 (Nat.lt_succ_of_le (h.bounded x r y hy))) }
  have roweq (x : ℕ) : X.ball x 1 = decodeSet (B.row x) := by
    ext y
    exact (X.mem_ball x 1 y).trans (h.neighbors x y).symm
  have beq : X.boundary = B.boundary := by funext A; simp [Space.boundary, Tables.boundary, roweq]
  refine ⟨X, fun x y => ⟨B.move x y, h.sends x y, h.controls x y,
    fun v => ⟨B.pre x y v, h.onto x y v⟩⟩, ?_, rfl, roweq⟩
  rw [beq]
  intro k v
  constructor
  · exact fun hw => ⟨_, h.attains k v hw⟩
  · rintro ⟨A, hA⟩
    exact h.rules_out k v (encodeSet A) (by simpa [Admissible] using hA)

/-- Exact numerical criterion. At stage n all arrays have a bounded finite
domain and bounded entries. The same bounds b must work at every stage. -/
theorem realizes_iff_finite (W : ℕ → ℕ → Bool) :
    Realizes W ↔ ∃ C > 0, ∃ b : ℕ → ℕ, ∀ n, FinitePass (tests C W) b n := by
  constructor
  · rintro ⟨X, C, hC, hm, hw⟩
    obtain ⟨B, hB, _, _⟩ := good_of_space X C W hm hw
    exact ⟨C, hC, (model_iff_finite _).1 ⟨pack B, (run_tests C W _).2 (by simpa using hB)⟩⟩
  · rintro ⟨C, hC, hfin⟩
    obtain ⟨a, ha⟩ := (model_iff_finite _).2 hfin
    obtain ⟨X, hm, hw, _, _⟩ := space_of_good (tables a) ((run_tests C W a).1 ha)
    exact ⟨X, C, hC, hm, hw⟩

/-- The closed unit balls have uniformly bounded size. Each distinct pair
admits a first step along a shortest path in the unit-distance graph. -/
def PathConditions (d : ℕ → ℕ → ℕ) (row : ℕ → Finset ℕ) (D : ℕ) : Prop :=
  (∀ x, (row x).card ≤ D) ∧ ∀ x y, x ≠ y → ∃ z ∈ row x, d z y + 1 = d x y

def unitGraph (X : Space) : SimpleGraph ℕ where
  Adj x y := X.d x y = 1
  symm := ⟨fun x y h => (X.symm y x).trans h⟩
  loopless := ⟨fun x h => Nat.zero_ne_one (((X.zero_iff x x).2 rfl).symm.trans h)⟩

private theorem metric_le_walk (X : Space) {x y : ℕ} (p : (unitGraph X).Walk x y) : X.d x y ≤ p.length := by
  induction p with
  | nil => exact ((X.zero_iff _ _).2 rfl).le
  | @cons x z y edge p ih =>
    have he : X.d x z = 1 := edge
    have h := X.triangle x z y
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem pathConditions_iff_walks (X : Space) (D : ℕ) :
    PathConditions X.d (fun x => X.ball x 1) D ↔
      (∀ x, (X.ball x 1).card ≤ D) ∧ ∀ x y, ∃ p : (unitGraph X).Walk x y, p.length = X.d x y := by
  constructor
  · rintro ⟨hd,hs⟩
    refine ⟨hd,fun x y => ?_⟩
    generalize hn : X.d x y = n
    induction n generalizing x with
    | zero =>
      obtain rfl := (X.zero_iff x y).1 hn
      exact ⟨.nil,rfl⟩
    | succ n ih =>
      have ne : x ≠ y := by rintro rfl; have h := (X.zero_iff x x).2 rfl; omega
      obtain ⟨z,hz,he⟩ := hs x y ne
      have hle := (X.mem_ball x 1 z).1 hz
      have nz : X.d x z ≠ 0 := by
        intro heq
        obtain rfl := (X.zero_iff x z).1 heq
        omega
      have hadj : (unitGraph X).Adj x z := show X.d x z = 1 by omega
      obtain ⟨p,hp⟩ := ih z (by omega)
      exact ⟨.cons hadj p,by simp [hp]⟩
  · rintro ⟨hd,hw⟩
    refine ⟨hd,fun x y hxy => ?_⟩
    obtain ⟨p,hp⟩ := hw x y
    cases p with
    | nil => exact (hxy rfl).elim
    | @cons x z y edge p =>
      have he : X.d x z = 1 := edge
      have hle := metric_le_walk X p
      have ht := X.triangle x z y
      simp only [SimpleGraph.Walk.length_cons] at hp
      exact ⟨z,(X.mem_ball x 1 z).2 he.le,by omega⟩

def PathRealizes (W : ℕ → ℕ → Bool) : Prop :=
  ∃ (X : Space) (C D : ℕ), 0 < C ∧ X.Homogeneous C ∧
    (∀ x, (X.ball x 1).card ≤ D) ∧ (∀ x y, ∃ p : (unitGraph X).Walk x y, p.length = X.d x y) ∧
    ∀ k v, W k v = true ↔ Witness X.boundary k v

def stepQuery (y length : ℕ) : List ℕ → Query Bool
  | [] => pure false
  | z :: zs => do
    let d ← readField 0 z y 0
    if d + 1 = length then pure true else stepQuery y length zs

private theorem run_step (a : ℕ → ℕ) (y length : ℕ) (zs : List ℕ) :
    (stepQuery y length zs).run a = true ↔ ∃ z ∈ zs, (tables a).dist z y + 1 = length := by
  induction zs with
  | nil => simp [stepQuery]
  | cons z zs ih =>
    by_cases h : (tables a).dist z y + 1 = length
    · simp [stepQuery,readField,tables] at h ⊢
      simp [h]
    · simp only [stepQuery,Query.run_bind,Query.run_get,readField]
      change ((if (tables a).dist z y + 1 = length then pure true else stepQuery y length zs).run a = true) ↔ _
      simp [h,ih]

def graphTest (D : ℕ) (x y : ℕ) : Query Bool := do
  let j ← readField 4 x 0 0
  let len ← readField 0 x y 0
  let ok ← stepQuery y len ((decodeSet j).sort (· ≤ ·))
  pure (decide ((decodeSet j).card ≤ D ∧ (x ≠ y → ok = true)))

def pathTests (C D : ℕ) (W : ℕ → ℕ → Bool) (j : ℕ) : Query Bool :=
  let (t,s) := j.unpair
  if t = 0 then tests C W s else graphTest D s.unpair.1 s.unpair.2

private theorem run_pathTests (C D : ℕ) (W : ℕ → ℕ → Bool) (a : ℕ → ℕ) :
    (∀ j, (pathTests C D W j).run a = true) ↔
      Good C W (tables a) ∧ PathConditions (tables a).dist (fun x => decodeSet ((tables a).row x)) D := by
  have hg (x y : ℕ) : (graphTest D x y).run a = true ↔
      (decodeSet ((tables a).row x)).card ≤ D ∧
        (x ≠ y → ∃ z ∈ decodeSet ((tables a).row x), (tables a).dist z y + 1 = (tables a).dist x y) := by
    simp only [graphTest,readField,Query.run_bind,Query.run_get,run_return]
    change _ ↔ (decodeSet (a (key 4 x 0 0))).card ≤ D ∧ _
    simp only [run_step,Finset.mem_sort,tables,decide_eq_true_eq]
  constructor
  · intro h
    have hb (j : ℕ) := h (Nat.pair 0 j)
    simp only [pathTests,Nat.unpair_pair,↓reduceIte] at hb
    have hx (x y : ℕ) := h (Nat.pair 1 (Nat.pair x y))
    simp only [pathTests,Nat.unpair_pair,Nat.one_ne_zero,↓reduceIte,hg] at hx
    exact ⟨(run_tests ..).1 hb,fun x => (hx x x).1,fun x y => (hx x y).2⟩
  · rintro ⟨hb,hd,hs⟩ j
    rcases hp : j.unpair with ⟨t,s⟩
    by_cases h : t = 0
    · simpa only [pathTests,hp,h,↓reduceIte] using (run_tests ..).2 hb s
    · simpa only [pathTests,hp,h,↓reduceIte] using (hg s.unpair.1 s.unpair.2).2 ⟨hd _,hs _ _⟩

theorem path_iff_finite (W : ℕ → ℕ → Bool) :
    PathRealizes W ↔ ∃ C > 0, ∃ D, ∃ b : ℕ → ℕ, ∀ n, FinitePass (pathTests C D W) b n := by
  constructor
  · rintro ⟨X,C,D,hC,hm,hdeg,hwalk,hw⟩
    have hp := (pathConditions_iff_walks X D).2 ⟨hdeg,hwalk⟩
    obtain ⟨B,hB,hd,hr⟩ := good_of_space X C W hm hw
    have he : (fun x => decodeSet (B.row x)) = fun x => X.ball x 1 := funext hr
    refine ⟨C,hC,D,(model_iff_finite _).1 ⟨pack B,(run_pathTests ..).2 ?_⟩⟩
    simpa only [tables_pack,he,hd] using (show Good C W B ∧ PathConditions X.d (fun x => X.ball x 1) D from ⟨hB,hp⟩)
  · rintro ⟨C,hC,D,h⟩
    obtain ⟨a,ha⟩ := (model_iff_finite _).2 h
    obtain ⟨hb,hp⟩ := (run_pathTests ..).1 ha
    obtain ⟨X,hm,hw,hd,hr⟩ := space_of_good (tables a) hb
    obtain ⟨hdeg,hwalk⟩ := (pathConditions_iff_walks X D).1 (by simpa only [hd,funext hr] using hp)
    exact ⟨X,C,D,hC,hm,hdeg,hwalk,hw⟩

end GrowthInterval.Cheeger.Realization

namespace GrowthInterval.Cheeger.GraphCuts

@[simp] theorem mem_outside {V : Type*} (G : SimpleGraph V) (A T : Finset V) (x y : V) :
    y ∈ outside G A T x ↔ y ∈ T ∧ y ∉ A ∧ G.Adj x y := by classical exact Finset.mem_filter

theorem locallyFinite_cut {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (k v : ℕ) : HasCut G k v ↔ Witness (edgeBoundary G) k v := by
  classical
  have sub (A T : Finset V) (x : V) :
      outside G A T x ⊆ G.neighborFinset x \ A := by
    intro y hy
    obtain ⟨_,hout,hadj⟩ := (mem_outside ..).1 hy
    exact Finset.mem_sdiff.2 ⟨(G.mem_neighborFinset _ _).2 hadj,hout⟩
  constructor
  · rintro ⟨A,ha,hv,h⟩
    refine ⟨A,ha,hv,?_⟩
    let T := A.biUnion (fun x => G.neighborFinset x)
    have eq : observed G A T = edgeBoundary G A := by
      apply Finset.sum_congr rfl
      intro x hx
      apply congrArg Finset.card
      apply Finset.Subset.antisymm (sub A T x)
      intro y hy
      obtain ⟨hadj,hout⟩ := Finset.mem_sdiff.1 hy
      exact (mem_outside ..).2 ⟨Finset.mem_biUnion.2 ⟨x,hx,hadj⟩,hout,(G.mem_neighborFinset _ _).1 hadj⟩
    exact eq ▸ h T
  · rintro ⟨A,ha,hv,h⟩
    exact ⟨A,ha,hv,fun T => (Nat.mul_le_mul_left k (Finset.sum_le_sum
      (fun x (_ : x ∈ A) => Finset.card_le_card (sub A T x)))).trans h⟩

theorem observed_map {V U : Type*} (G : SimpleGraph V) (e : U ↪ V) (A T : Finset U) :
    observed (G.comap e) A T = observed G (A.map e) (T.map e) := by
  classical
  unfold observed
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  have eq : (outside (G.comap e) A T x).map e = outside G (A.map e) (T.map e) (e x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨ht,ha,hg⟩ := (mem_outside ..).1 hz
      exact (mem_outside ..).2 ⟨Finset.mem_map_of_mem _ ht, by simpa using ha, hg⟩
    · intro hy
      obtain ⟨ht,ha,hg⟩ := (mem_outside ..).1 hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.1 ht
      exact Finset.mem_map.2 ⟨z,(mem_outside ..).2 ⟨hz, by simpa using ha, hg⟩,rfl⟩
  rw [← eq, Finset.card_map]

theorem countable_closure {V : Type*} (root : ℕ → Finset V) (obstruction : ℕ → Finset V → Finset V) :
    ∃ S : Set V, S.Countable ∧ (∀ i, ↑(root i) ⊆ S) ∧
      ∀ k (A : Finset V), ↑A ⊆ S → ↑(obstruction k A) ⊆ S := by
  classical
  let step (n : ℕ) (L : Finset V) := L ∪ (Finset.range (n+1)).biUnion root ∪
    L.powerset.biUnion (fun A => (Finset.range (n+1)).biUnion fun k => obstruction k A)
  let level : ℕ → Finset V := Nat.rec ∅ step
  have suc (n : ℕ) : level n ⊆ level (n+1) := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have mono : Monotone level := monotone_nat_of_le_succ suc
  let S : Set V := Set.iUnion fun n : ℕ => {x : V | x ∈ level n}
  have cofinal (A : Finset V) : ↑A ⊆ S → ∃ n, A ⊆ level n := by
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨0, Finset.empty_subset _⟩
    | @insert x A _ ih =>
      intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (h (Finset.mem_insert_self _ _))
      obtain ⟨j,hj⟩ := ih (fun y hy => h (Finset.mem_insert_of_mem hy))
      refine ⟨max i j, Finset.insert_subset ?_ (hj.trans (mono (le_max_right _ _)))⟩
      exact mono (le_max_left _ _) hi
  refine ⟨S,Set.countable_iUnion (fun n => (level n).finite_toSet.countable),?_,?_⟩
  · intro i x hx
    apply Set.mem_iUnion.2
    exact ⟨i+1,Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i,Finset.mem_range.2 (Nat.lt_succ_self i),hx⟩))⟩
  · intro k A hA x hx
    obtain ⟨j,hj⟩ := cofinal A hA
    let n := max j k
    apply Set.mem_iUnion.2
    exact ⟨n+1,Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨A,Finset.mem_powerset.2 (hj.trans (mono (le_max_left _ _))),
        Finset.mem_biUnion.2 ⟨k,Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_right _ _)),hx⟩⟩)⟩

def inclusion {V : Type*} (S : Set V) : S ↪ V := Function.Embedding.subtype _

theorem lift_set {V : Type*} {S : Set V} (A : Finset V) (hA : ↑A ⊆ S) :
    ∃ B : Finset S, B.map (inclusion S) = A := by
  classical exact ⟨A.subtype (· ∈ S), Finset.subtype_map_of_mem (fun _ h => hA h)⟩

/-- Every graph, including an uncountable graph with infinite degrees, has
a countable induced subgraph preserving the complete two-parameter cut relation. -/
theorem countable_reduction {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ∃ S : Set V, S.Nonempty ∧ S.Countable ∧ ∀ k v, HasCut (G.induce S) k v ↔ HasCut G k v := by
  classical
  have seed (k v : ℕ) : ∃ A : Finset V, HasCut G k v →
      A.Nonempty ∧ A.card ≤ v ∧ ∀ T, k * observed G A T ≤ A.card := by
    by_cases h : HasCut G k v
    · obtain ⟨A,hA⟩ := h
      exact ⟨A,fun _ => hA⟩
    · exact ⟨∅,fun h' => (h h').elim⟩
  choose P hP using seed
  have counter (k : ℕ) (A : Finset V) : ∃ T : Finset V,
      (k * observed G A T ≤ A.card) → ∀ U, k * observed G A U ≤ A.card := by
    by_cases h : ∀ U, k * observed G A U ≤ A.card
    · exact ⟨∅,fun _ => h⟩
    · obtain ⟨T,hT⟩ := not_forall.mp h
      exact ⟨T,fun ht => (hT ht).elim⟩
  choose Q hQ using counter
  let x₀ : V := Classical.arbitrary V
  let root (i : ℕ) := insert x₀ (P i.unpair.1 i.unpair.2)
  obtain ⟨S,hcount,roots,closed⟩ := countable_closure root Q
  let e := inclusion S
  refine ⟨S,⟨x₀,roots 0 (Finset.mem_insert_self _ _)⟩,hcount,fun k v => ?_⟩
  constructor
  · rintro ⟨B,hB,hv,h⟩
    let A := B.map e
    have ha : ↑A ⊆ S := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.1 hx
      exact y.property
    obtain ⟨T,he⟩ := lift_set (Q k A) (closed k A ha)
    refine ⟨A,hB.map,by simpa [A] using hv,hQ k A ?_⟩
    rw [← he]
    change k * observed G (B.map (inclusion S)) (T.map (inclusion S)) ≤ (B.map (inclusion S)).card
    rw [← observed_map, Finset.card_map]
    exact h T
  · intro hc
    obtain ⟨hp,hv,h⟩ := hP k v hc
    have hsub : ↑(P k v) ⊆ S := by
      intro x hx
      apply roots (Nat.pair k v)
      apply Finset.mem_insert_of_mem
      simpa [Nat.unpair_pair] using hx
    obtain ⟨B,hB⟩ := lift_set (P k v) hsub
    have hcard : B.card = (P k v).card := by rw [← hB, Finset.card_map]
    refine ⟨B,Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 hp),hcard.le.trans hv,fun T => ?_⟩
    change k * observed (G.comap (inclusion S)) B T ≤ B.card
    rw [observed_map, hB, hcard]
    exact h _

def Restricted {V : Type*} (G : SimpleGraph V) (D : Set V) (k v : ℕ) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ A.card ≤ v ∧ ↑A ⊆ D ∧
    ∀ T : Finset V, ↑T ⊆ D → k * observed G A T ≤ A.card

private theorem lift_range {U V : Type*} (e : U ↪ V) (A : Finset V) :
    ↑A ⊆ Set.range e → ∃ B : Finset U, B.map e = A := by
  classical
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨∅,rfl⟩
  | @insert x A _ ih =>
    intro h
    obtain ⟨y,rfl⟩ := h (Finset.mem_insert_self _ _)
    obtain ⟨B,hB⟩ := ih (fun z hz => h (Finset.mem_insert_of_mem hz))
    exact ⟨insert y B, by simp [hB]⟩

theorem comap_iff_restricted {U V : Type*} (e : U ↪ V) (G : SimpleGraph V) (k v : ℕ) :
    HasCut (G.comap e) k v ↔ Restricted G (Set.range e) k v := by
  constructor
  · rintro ⟨A,ha,hv,h⟩
    refine ⟨A.map e,ha.map,by simpa using hv,Finset.coe_map_subset_range e A,?_⟩
    intro T ht
    obtain ⟨U,rfl⟩ := lift_range e T ht
    rw [← observed_map, Finset.card_map]
    exact h U
  · rintro ⟨A,ha,hv,hr,h⟩
    obtain ⟨B,rfl⟩ := lift_range e A hr
    refine ⟨B,by simpa using ha,by simpa using hv,fun T => ?_⟩
    rw [observed_map]
    simpa using h (T.map e) (Finset.coe_map_subset_range e T)

theorem natural_labels {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    ∃ (D : Set ℕ) (H : SimpleGraph ℕ), D.Nonempty ∧
      ∀ k v, HasCut G k v ↔ Restricted H D k v := by
  obtain ⟨S,hs,hcount,hw⟩ := countable_reduction G
  obtain ⟨f,hf⟩ := hcount.exists_injective_nat
  let e : S ↪ ℕ := ⟨f,hf⟩
  refine ⟨Set.range e,(G.induce S).map e,?_,fun k v => ?_⟩
  · obtain ⟨s,h⟩ := hs
    exact ⟨_,⟨⟨s,h⟩,rfl⟩⟩
  · rw [← comap_iff_restricted, SimpleGraph.comap_map_eq]
    exact (hw k v).symm

theorem restricted_induce {V : Type*} (D : Set V) (G : SimpleGraph V) (k v : ℕ) :
    Restricted G D k v ↔ HasCut (G.induce D) k v := by
  have h : Set.range (inclusion D) = D := Subtype.range_coe
  have hc := (comap_iff_restricted (inclusion D) G k v).symm
  rw [h] at hc
  exact hc

end GrowthInterval.Cheeger.GraphCuts

namespace GrowthInterval.Cheeger.GraphCuts

open Consistency

open Realization (decodeSet encodeSet decode_encode)

def CheckAt {V : Type*} (D : Set V) (G : SimpleGraph V) (k v : ℕ) (A T : Finset V) : Prop :=
  A.Nonempty ∧ A.card ≤ v ∧ ↑A ⊆ D ∧ (↑T ⊆ D → k * observed G A T ≤ A.card)

theorem restricted_checks {V : Type*} (D : Set V) (G : SimpleGraph V) (k v : ℕ) :
    Restricted G D k v ↔ ∃ A, ∀ T, CheckAt D G k v A T := by
  constructor
  · rintro ⟨A,ha,hv,hd,h⟩
    exact ⟨A,fun T => ⟨ha,hv,hd,h T⟩⟩
  · rintro ⟨A,h⟩
    exact ⟨A,(h ∅).1,(h ∅).2.1,(h ∅).2.2.1,fun T => (h T).2.2.2⟩

def domain (a : ℕ → ℕ) : Set ℕ := {x | 0 < a (domainKey x)}

def graph (a : ℕ → ℕ) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ 0 < a (edgeKey x y)
  symm := ⟨fun x y ⟨h,h'⟩ => ⟨h.symm, by simpa only [edgeKey, min_comm y x, max_comm y x] using h'⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem sample_eq (a : ℕ → ℕ) (A T : Finset ℕ) : sample a A T = observed (graph a) A T := by
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter, mem_outside, graph]

private theorem testAt_iff (a : ℕ → ℕ) (k v : ℕ) (A T : Finset ℕ) :
    testAt a k v A T = true ↔ CheckAt (domain a) (graph a) k v A T := by
  unfold testAt
  rw [decide_eq_true_eq, sample_eq]
  rfl

private theorem testAt_congr {a a' : ℕ → ℕ} (k v : ℕ) (A T : Finset ℕ)
    (h : ∀ i ∈ keys A T, a i = a' i) : testAt a k v A T = testAt a' k v A T := by
  have bits (x : ℕ) (hx : x ∈ A ∪ T) : a (domainKey x) = a' (domainKey x) :=
    h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have vertices (U : Finset ℕ) (hu : U ⊆ A ∪ T) :
      (∀ x ∈ U, 0 < a (domainKey x)) ↔ ∀ x ∈ U, 0 < a' (domainKey x) :=
    forall_congr' fun x => forall_congr' fun hx => by rw [bits x (hu hx)]
  have cells (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ T) : a (edgeKey x y) = a' (edgeKey x y) :=
    h _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x,hx,Finset.mem_image_of_mem _ hy⟩))
  have eq : sample a A T = sample a' A T := by
    apply Finset.sum_congr rfl
    intro x hx
    apply congrArg Finset.card
    exact Finset.filter_congr fun y hy => by rw [cells x hx y hy]
  apply Bool.eq_iff_iff.2
  unfold testAt
  simp only [decide_eq_true_eq, vertices A Finset.subset_union_left,
    vertices T Finset.subset_union_right, eq]

@[simp] private theorem run_return {α : Type} (a : ℕ → ℕ) (x : α) : (pure x : Query α).run a = x := rfl

private theorem readList_eq (a : ℕ → ℕ) (xs : List ℕ) (j : ℕ) (h : j ∈ xs) :
    (readList xs).run a j = a j := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    by_cases hj : j = i
    · simp [readList,hj]
    · simp [readList,hj,ih (List.mem_cons.mp h |>.resolve_left hj)]

private theorem run_check (a : ℕ → ℕ) (k v : ℕ) (A T : Finset ℕ) :
    (checkQuery k v A T).run a = testAt a k v A T := by
  simp only [checkQuery, Query.run_bind, run_return]
  exact testAt_congr k v A T (fun j hj => readList_eq a _ j (by simpa using hj))

private theorem run_tests (W : ℕ → ℕ → Bool) (a : ℕ → ℕ) :
    (∀ i, (cutTests W i).run a = true) ↔
      (∀ k v t, W k v = true → testAt a k v (decodeSet (a (witnessKey k v))) (decodeSet t) = true) ∧
      (∀ k v j, W k v = false → testAt a k v (decodeSet j) (decodeSet (a (counterKey k v j))) = false) := by
  have all : (∀ i, (cutTests W i).run a = true) ↔ ∀ k v j t, (cutTest W k v j t).run a = true := by
    constructor
    · intro h k v j t
      simpa only [cutTests,Nat.unpair_pair] using h (Nat.pair k (Nat.pair v (Nat.pair j t)))
    · exact fun h i => h _ _ _ _
  rw [all]
  constructor
  · intro h
    exact ⟨fun k v t hw => by simpa [cutTest, hw, run_check] using h k v 0 t,
      fun k v j hw => by simpa [cutTest, hw, run_check] using h k v j 0⟩
  · rintro ⟨hp,hn⟩ k v j t
    cases hw : W k v with
    | false => simp [cutTest,hw,run_check,hn k v j hw]
    | true => simp [cutTest,hw,run_check,hp k v t hw]

private noncomputable def pack (D : Set ℕ) (G : SimpleGraph ℕ) (P : ℕ → ℕ → Finset ℕ)
    (N : ℕ → ℕ → ℕ → Finset ℕ) (i : ℕ) : ℕ := by
  classical
  let (t,s) := i.unpair
  exact match t with
  | 0 => if s ∈ D then 1 else 0
  | 1 => if G.Adj s.unpair.1 s.unpair.2 then 1 else 0
  | 2 => encodeSet (P s.unpair.1 s.unpair.2)
  | 3 => encodeSet (N s.unpair.1 s.unpair.2.unpair.1 s.unpair.2.unpair.2)
  | _ => 0

private theorem domain_pack (D : Set ℕ) (G : SimpleGraph ℕ) (P N) : domain (pack D G P N) = D := by
  classical
  ext x
  by_cases hx : x ∈ D <;> simp [domain,pack,domainKey,Nat.unpair_pair,hx]

private theorem graph_pack (D : Set ℕ) (G : SimpleGraph ℕ) (P N) : graph (pack D G P N) = G := by
  classical
  ext x y
  change (x ≠ y ∧ _) ↔ G.Adj x y
  have hs : G.Adj (min x y) (max x y) ↔ G.Adj x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,SimpleGraph.adj_comm]
  by_cases h : G.Adj x y
  · simp [pack,edgeKey,Nat.unpair_pair,hs,h,h.ne]
  · simp [pack,edgeKey,Nat.unpair_pair,hs,h]

def Labeled (W : ℕ → ℕ → Bool) : Prop :=
  ∃ (D : Set ℕ) (G : SimpleGraph ℕ), D.Nonempty ∧ ∀ k v, W k v = true ↔ Restricted G D k v

theorem labeled_iff_finite (W : ℕ → ℕ → Bool) :
    Labeled W ↔ W 0 1 = true ∧ ∃ b : ℕ → ℕ, ∀ n, FinitePass (cutTests W) b n := by
  classical
  rw [← model_iff_finite]
  constructor
  · rintro ⟨D,G,⟨x,hx⟩,hw⟩
    have zeroOne : W 0 1 = true := (hw 0 1).2 ⟨{x},Finset.singleton_nonempty _,by simp,
      by simpa using hx, by simp⟩
    have pos (k v : ℕ) : ∃ A : Finset ℕ, W k v = true → ∀ T, CheckAt D G k v A T := by
      by_cases h : W k v = true
      · obtain ⟨A,hA⟩ := (restricted_checks ..).1 ((hw k v).1 h)
        exact ⟨A,fun _ => hA⟩
      · exact ⟨∅,fun h' => (h h').elim⟩
    have neg (k v j : ℕ) : ∃ T : Finset ℕ, W k v = false → ¬ CheckAt D G k v (decodeSet j) T := by
      by_cases h : W k v = false
      · have hh : ¬ ∀ T, CheckAt D G k v (decodeSet j) T := fun H =>
          Bool.noConfusion (h.symm.trans ((hw k v).2 ((restricted_checks ..).2 ⟨_,H⟩)))
        obtain ⟨T,hT⟩ := not_forall.mp hh
        exact ⟨T,fun _ => hT⟩
      · exact ⟨∅,fun h' => (h h').elim⟩
    choose P hP using pos
    choose N hN using neg
    refine ⟨zeroOne,pack D G P N,(run_tests ..).2 ⟨?_,?_⟩⟩
    · intro k v t h
      rw [testAt_iff, domain_pack, graph_pack]
      simpa [pack,witnessKey,Nat.unpair_pair] using hP k v h (decodeSet t)
    · intro k v j h
      apply Bool.eq_false_iff.2
      intro ht
      have hh := (testAt_iff ..).1 ht
      rw [domain_pack,graph_pack] at hh
      apply hN k v j h
      simpa [pack,counterKey,Nat.unpair_pair] using hh
  · rintro ⟨hz,a,ha⟩
    obtain ⟨hp,hn⟩ := (run_tests ..).1 ha
    have cuts (k v : ℕ) : W k v = true ↔ Restricted (graph a) (domain a) k v := by
      rw [restricted_checks]
      constructor
      · intro h
        exact ⟨_,fun T => (testAt_iff ..).1 (by simpa using hp k v (encodeSet T) h)⟩
      · rintro ⟨A,hA⟩
        cases hw : W k v with
        | true => rfl
        | false =>
          have bad := hn k v (encodeSet A) hw
          rw [decode_encode] at bad
          have good := (testAt_iff ..).2 (hA (decodeSet (a (counterKey k v (encodeSet A)))))
          exact Bool.noConfusion (bad.symm.trans good)
    obtain ⟨A,⟨x,hx⟩,_,hd,_⟩ := (cuts 0 1).1 hz
    exact ⟨domain a,graph a,⟨x,hd hx⟩,cuts⟩

end GrowthInterval.Cheeger.GraphCuts

namespace GrowthInterval.Cheeger.MetricGeometry

open GraphCuts

noncomputable def twoDist {V : Type*} (G : SimpleGraph V) (x y : V) : ℝ := by
  classical exact if x = y then 0 else if G.Adj x y then 1 else 2

private theorem twoDist_le_two {V : Type*} (G : SimpleGraph V) (x y : V) : twoDist G x y ≤ 2 := by
  classical unfold twoDist; split_ifs <;> norm_num

private theorem one_le_twoDist {V : Type*} (G : SimpleGraph V) {x y : V} (h : x ≠ y) :
    1 ≤ twoDist G x y := by classical simp only [twoDist, h, ↓reduceIte]; split_ifs <;> norm_num

noncomputable abbrev graphMetric {V : Type*} (G : SimpleGraph V) : MetricSpace V where
  dist := twoDist G
  dist_self x := by simp [twoDist]
  dist_comm x y := by
    classical
    by_cases h : x = y
    · subst y; rfl
    · simp only [twoDist, h, Ne.symm h, ↓reduceIte, G.adj_comm (u := x) (v := y)]
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst y; simp [twoDist]
    by_cases hyz : y = z
    · subst z; simp [twoDist]
    have h := add_le_add (one_le_twoDist G hxy) (one_le_twoDist G hyz)
    norm_num at h
    exact (twoDist_le_two G x z).trans h
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hn
    have p := one_le_twoDist G hn
    rw [h] at p
    norm_num at p

private theorem graph_discrete {V : Type*} (G : SimpleGraph V) :
    let _ := graphMetric G
    DiscreteTopology V := by
  let _ := graphMetric G
  refine discreteTopology_iff_isOpen_singleton.2 fun x => Metric.isOpen_iff.2 ?_
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst y
  refine ⟨1,by norm_num,fun z hz => ?_⟩
  change twoDist G z x < 1 at hz
  exact Set.mem_singleton_iff.2 (by by_contra hn; exact hz.not_ge (one_le_twoDist G hn))

private theorem graph_homogeneous {V : Type*} (G : SimpleGraph V) :
    let _ := graphMetric G
    QuasiHomogeneous V := by
  let _ := graphMetric G
  refine ⟨2,by norm_num,fun x y => ⟨fun _ => y,rfl,fun u v => ?_,fun v => ⟨x,twoDist_le_two G y v⟩⟩⟩
  rw [dist_self, mul_zero, zero_add]
  exact ⟨by positivity,twoDist_le_two G u v⟩

theorem graph_at_one {V : Type*} (G : SimpleGraph V) :
    let _ := graphMetric G
    atScale V 1 = G := by
  classical
  let _ := graphMetric G
  ext x y
  change (x ≠ y ∧ twoDist G x y ≤ 1) ↔ G.Adj x y
  by_cases h : x = y
  · subst y; simp
  · by_cases hadj : G.Adj x y <;> norm_num [twoDist, h, hadj]

theorem geometric_iff_graphs (W : ℕ → ℕ → Bool) :
    Geometric W ↔ ∃ (V : Type) (G : SimpleGraph V), Nonempty V ∧
      ∀ k v, W k v = true ↔ HasCut G k v := by
  constructor
  · rintro ⟨V,m,hv,_,_,r,_,h⟩
    exact ⟨V,atScale V r,hv,h⟩
  · rintro ⟨V,G,hv,h⟩
    let _ := graphMetric G
    exact ⟨V,graphMetric G,hv,graph_discrete G,graph_homogeneous G,1,by norm_num,
      by simpa only [graph_at_one] using h⟩

end GrowthInterval.Cheeger.MetricGeometry

namespace GrowthInterval.Dehn.CountableAlphabet

def rename {α β : Type*} (e : α → β) (w : Words α) : Words β := w.map fun p => (e p.1,p.2)

noncomputable def support {α : Type*} (w : Words α) : Finset α := by classical exact (w.map Prod.fst).toFinset

private theorem liftWord {α : Type*} (S : Set α) (w : Words α) (hw : ↑(support w) ⊆ S) :
    ∃ v : Words S, rename Subtype.val v = w := by
  classical
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨x,b⟩ := a
    have hx : x ∈ S := hw (by simp [support])
    obtain ⟨v,hv⟩ := ih (fun y hy => hw (by simpa [support] using Or.inr hy : y ∈ support ((x,b)::w)))
    exact ⟨(⟨x,hx⟩,b)::v, by change (x,b)::rename Subtype.val v = _; rw [hv]⟩

private theorem liftElement {α : Type*} (g : FreeGroup α) : ∃ A : Finset α, ∀ S : Set α,
    ↑A ⊆ S → ∃ v : FreeGroup S, FreeGroup.map Subtype.val v = g := by
  classical
  refine ⟨support g.toWord,fun S h => ?_⟩
  obtain ⟨v,hv⟩ := liftWord S _ h
  exact ⟨FreeGroup.mk v,(congrArg FreeGroup.mk hv).trans FreeGroup.mk_toWord⟩

private theorem push {α β : Type*} (e : α → β) {R : Set (FreeGroup β)} {g : FreeGroup α} {k : ℕ}
    (h : Filling ((FreeGroup.map e) ⁻¹' R) g k) : Filling R (FreeGroup.map e g) k := by
  induction h with
  | empty => simpa using (Filling.empty : Filling R 1 0)
  | cons u r b hr _ ih =>
    have hr' : FreeGroup.map e r ∈ R := hr
    have p := Filling.cons (R := R) (FreeGroup.map e u) (FreeGroup.map e r) b hr' ih
    cases b <;> simpa using p

private theorem liftFilling {α : Type*} {R : Set (FreeGroup α)} {g : FreeGroup α} {k : ℕ}
    (h : Filling R g k) : ∃ A : Finset α, ∀ S : Set α, ↑A ⊆ S →
      ∃ v : FreeGroup S, FreeGroup.map Subtype.val v = g ∧ Filling ((FreeGroup.map Subtype.val) ⁻¹' R) v k := by
  classical
  induction h with
  | empty => exact ⟨∅,fun S _ => ⟨1,map_one _,Filling.empty⟩⟩
  | cons u r b hr _ ih =>
    obtain ⟨U,hU⟩ := liftElement u
    obtain ⟨R',hR⟩ := liftElement r
    obtain ⟨A,hA⟩ := ih
    refine ⟨U ∪ R' ∪ A,fun S hs => ?_⟩
    obtain ⟨u',hu'⟩ := hU S (fun _ hx => hs (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    obtain ⟨r',hr'⟩ := hR S (fun _ hx => hs (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    obtain ⟨v,hv,hf⟩ := hA S (fun _ hx => hs (Finset.mem_union_right _ hx))
    have hrS : r' ∈ (FreeGroup.map Subtype.val) ⁻¹' R := by
      change FreeGroup.map Subtype.val r' ∈ R
      rwa [hr']
    exact ⟨_,by cases b <;> simp [hu',hr',hv],Filling.cons u' r' b hrS hf⟩

private theorem enumerate_words {α : Type*} (A : Finset α) :
    ∃ f : ℕ → Words α, ∀ w, support w ⊆ A → ∃ j, f j = w := by
  classical
  obtain ⟨c,hc⟩ := exists_surjective_nat (List (↥A × Bool))
  refine ⟨fun j => rename Subtype.val (c j),fun w h => ?_⟩
  obtain ⟨v,hv⟩ := liftWord (↑A : Set α) w h
  obtain ⟨j,hj⟩ := hc v
  exact ⟨j,(congrArg (rename Subtype.val) hj).trans hv⟩

/-- No finiteness hypothesis on the original alphabet or relation set. -/
theorem countable_hull {α : Type*} (R : Set (FreeGroup α)) (f : ℕ → ℕ) (hf : IsDehnFunction R f)
    (seeds : ℕ → Finset α) : ∃ S : Set α, S.Countable ∧ (∀ i, ↑(seeds i) ⊆ S) ∧
      (∀ g : FreeGroup S, PresentedGroup.mk ((FreeGroup.map Subtype.val) ⁻¹' R) g = 1 ↔
        PresentedGroup.mk R (FreeGroup.map Subtype.val g) = 1) ∧
      IsDehnFunction ((FreeGroup.map (Subtype.val : S → α)) ⁻¹' R) f := by
  classical
  have lower (n k : ℕ) : ∃ w : Words α, ¬ f n ≤ k → w.length ≤ n ∧
      PresentedGroup.mk R (FreeGroup.mk w) = 1 ∧ ¬ ∃ m ≤ k, Filling R (FreeGroup.mk w) m := by
    by_cases h : f n ≤ k
    · exact ⟨[],fun hh => (hh h).elim⟩
    · have hh := mt (hf n k).2 h
      push Not at hh
      obtain ⟨w,hl,hn,hm⟩ := hh
      exact ⟨w,fun _ => ⟨hl,hn,fun ⟨m,hk,H⟩ => hm m hk H⟩⟩
  choose root hroot using lower
  choose enumerate henum using @enumerate_words α
  have lift (w : Words α) (k : ℕ) : ∃ A : Finset α, Filling R (FreeGroup.mk w) k →
      ∀ S : Set α, ↑A ⊆ S → ∃ v : FreeGroup S, FreeGroup.map Subtype.val v = FreeGroup.mk w ∧
        Filling ((FreeGroup.map Subtype.val) ⁻¹' R) v k := by
    by_cases h : Filling R (FreeGroup.mk w) k
    · obtain ⟨A,ha⟩ := liftFilling h
      exact ⟨A,fun _ => ha⟩
    · exact ⟨∅,fun h' => (h h').elim⟩
  choose extra hextra using lift
  obtain ⟨S,hcount,hroots,hclosed⟩ := Cheeger.GraphCuts.countable_closure
    (fun i => support (root i.unpair.1 i.unpair.2) ∪ seeds i)
    (fun i A => extra (enumerate A i.unpair.1) i.unpair.2)
  let e := (Subtype.val : S → α)
  let R' := (FreeGroup.map e) ⁻¹' R
  have fills (w : Words S) (k : ℕ) : Filling R' (FreeGroup.mk w) k ↔ Filling R (FreeGroup.mk (rename e w)) k := by
    constructor
    · exact push e
    · intro h
      let u := rename e w
      let A := support u
      obtain ⟨j,hj⟩ := henum A u Finset.Subset.rfl
      have ha : ↑A ⊆ S := by
        intro x hx
        change x ∈ support (rename e w) at hx
        simp only [support,rename,List.mem_toFinset,List.map_map,List.mem_map] at hx
        obtain ⟨a,_,ha⟩ := hx
        change e a.1 = x at ha
        exact ha ▸ a.1.property
      have hb := hclosed (Nat.pair j k) A ha
      simp only [Nat.unpair_pair,hj] at hb
      obtain ⟨v,he,hv⟩ := hextra u k h S hb
      have ve : v = FreeGroup.mk w := FreeGroup.map_injective (f := e) Subtype.val_injective he
      exact ve ▸ hv
  refine ⟨S,hcount,fun i _ h => hroots i (Finset.mem_union_right _ h),?_,fun n k => ⟨?_,?_⟩⟩
  · intro g
    rw [null_iff_filling,null_iff_filling]
    apply exists_congr
    intro k
    have HH := fills g.toWord k
    change Filling R' (FreeGroup.mk g.toWord) k ↔ Filling R (FreeGroup.map e (FreeGroup.mk g.toWord)) k at HH
    simpa only [FreeGroup.mk_toWord] using HH
  · intro h w hw hn
    obtain ⟨z,hz⟩ := (null_iff_filling ..).1 hn
    have hu : PresentedGroup.mk R (FreeGroup.mk (rename e w)) = 1 := (null_iff_filling ..).2 ⟨z,(fills w z).1 hz⟩
    obtain ⟨m,hm,hf'⟩ := (hf n k).1 h (rename e w) (by simpa [rename] using hw) hu
    exact ⟨m,hm,(fills w m).2 hf'⟩
  · intro h
    by_contra hn
    obtain ⟨hl,hnull,hnf⟩ := hroot n k hn
    have hsub := hroots (Nat.pair n k)
    simp only [Nat.unpair_pair] at hsub
    obtain ⟨w,hw⟩ := liftWord S (root n k) (fun _ h => hsub (Finset.mem_union_left _ h))
    have he : rename e w = root n k := hw
    obtain ⟨m,hm⟩ := (null_iff_filling ..).1 hnull
    have hnull' : PresentedGroup.mk R' (FreeGroup.mk w) = 1 :=
      (null_iff_filling ..).2 ⟨m,(fills w m).2 (he ▸ hm)⟩
    have hlen : w.length ≤ n := by simpa [← he,rename] using hl
    obtain ⟨j,hj,hfill⟩ := h w hlen hnull'
    exact hnf ⟨j,hj,he ▸ (fills w j).1 hfill⟩

theorem countable_subpresentation {α : Type*} (R : Set (FreeGroup α)) (f : ℕ → ℕ) (hf : IsDehnFunction R f) :
    ∃ S : Set α, S.Countable ∧ IsDehnFunction ((FreeGroup.map (Subtype.val : S → α)) ⁻¹' R) f := by
  obtain ⟨S,hS,_,_,h⟩ := countable_hull R f hf (fun _ => ∅)
  exact ⟨S,hS,h⟩

/-- If the presented group is countable, the same construction also preserves
its isomorphism type. Seed the hull with word representatives of every element. -/
theorem countable_group_hull {α : Type*} (R : Set (FreeGroup α)) [Countable (PresentedGroup R)]
    (f : ℕ → ℕ) (hf : IsDehnFunction R f) :
    ∃ S : Set α, S.Countable ∧
      Nonempty (PresentedGroup ((FreeGroup.map (Subtype.val : S → α)) ⁻¹' R) ≃* PresentedGroup R) ∧
      IsDehnFunction ((FreeGroup.map (Subtype.val : S → α)) ⁻¹' R) f := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat (PresentedGroup R)
  choose w hw using fun i => PresentedGroup.mk_surjective R (g i)
  obtain ⟨S,hS,hseeds,hnull,hdehn⟩ := countable_hull R f hf (fun i => support (w i).toWord)
  let e := (Subtype.val : S → α)
  let R' := (FreeGroup.map e) ⁻¹' R
  let ψ := (PresentedGroup.mk R).comp (FreeGroup.map e)
  have sur : Function.Surjective ψ := by
    intro z
    obtain ⟨i,rfl⟩ := hg z
    obtain ⟨u,hu⟩ := liftWord S _ (hseeds i)
    exact ⟨FreeGroup.mk u,(congrArg (PresentedGroup.mk R) ((congrArg FreeGroup.mk hu).trans FreeGroup.mk_toWord)).trans (hw i)⟩
  have ker : Subgroup.normalClosure R' = ψ.ker := by
    ext a
    exact PresentedGroup.mk_eq_one_iff.symm.trans (hnull a)
  exact ⟨S,hS,⟨(QuotientGroup.quotientMulEquivOfEq ker).trans (QuotientGroup.quotientKerEquivOfSurjective ψ sur)⟩,hdehn⟩

theorem dehn_rename {α β : Type*} (e : β ≃ α) (R : Set (FreeGroup α)) (f : ℕ → ℕ)
    (hf : IsDehnFunction R f) : IsDehnFunction ((FreeGroup.map e) ⁻¹' R) f := by
  let R' := (FreeGroup.map e) ⁻¹' R
  have back (g : FreeGroup α) : FreeGroup.map e (FreeGroup.map e.symm g) = g := by
    simp [FreeGroup.map.comp]
  have forth (g : FreeGroup β) : FreeGroup.map e.symm (FreeGroup.map e g) = g := by
    simp [FreeGroup.map.comp]
  have hre : (FreeGroup.map e.symm) ⁻¹' R' = R := by ext g; change _ ∈ R ↔ _; rw [back]
  have fill (g : FreeGroup β) (k : ℕ) : Filling R' g k ↔ Filling R (FreeGroup.map e g) k := by
    refine ⟨push e,fun h => ?_⟩
    have p := push (R := R') e.symm (g := FreeGroup.map e g) (k := k) (hre ▸ h)
    rwa [forth] at p
  have null (g : FreeGroup β) :
      PresentedGroup.mk R' g = 1 ↔ PresentedGroup.mk R (FreeGroup.map e g) = 1 := by
    simpa only [null_iff_filling] using exists_congr (fill g)
  intro n k
  rw [hf n k]
  constructor
  · intro h w hw hn
    obtain ⟨m,hm,H⟩ := h (rename e w) (by simpa [rename] using hw) ((null _).1 hn)
    exact ⟨m,hm,(fill _ _).2 H⟩
  · intro h w hw hn
    let v := rename e.symm w
    have he : FreeGroup.map e (FreeGroup.mk v) = FreeGroup.mk w := back (FreeGroup.mk w)
    obtain ⟨m,hm,H⟩ := h v (by simpa [v,rename] using hw) ((null _).2 (he ▸ hn))
    exact ⟨m,hm,he ▸ (fill _ _).1 H⟩

def relSet (S : Words ℕ → Bool) : Set (FreeGroup ℕ) := {r | ∃ w, S w = true ∧ FreeGroup.mk w = r}

theorem traces {S : Words ℕ → Bool} {x : FreeGroup ℕ} {k : ℕ} :
    (∃ t : Trace, (t.all fun p => S p.2.1) = true ∧ value t = x ∧ t.length = k) ↔ Filling (relSet S) x k := by
  constructor
  · rintro ⟨t,ha,rfl,rfl⟩
    induction t with
    | nil => exact Filling.empty
    | cons p t ih =>
      obtain ⟨u,r,b⟩ := p
      have hh : S r = true ∧ (t.all fun p => S p.2.1) = true := by simpa using ha
      obtain ⟨hr,ht⟩ := hh
      exact Filling.cons (FreeGroup.mk u) (FreeGroup.mk r) b ⟨r,hr,rfl⟩ (ih ht)
  · intro h
    induction h with
    | empty => exact ⟨[],rfl,rfl,rfl⟩
    | cons u r b hr _ ih =>
      obtain ⟨w,hw,rfl⟩ := hr
      obtain ⟨t,ha,he,hl⟩ := ih
      exact ⟨(u.toWord,w,b)::t,by simp [hw,ha],by simp only [value,FreeGroup.mk_toWord,he],by simp [hl]⟩

theorem wordTest_iff (S : Words ℕ → Bool) (g : ℕ → ℕ) :
    WordTest S g ↔ IsDehnFunction (relSet S) g := by
  have rep (w : Words ℕ) (j : ℕ) : reports S w j ↔ Filling (relSet S) (FreeGroup.mk w) j := traces
  constructor
  · rintro ⟨hu,hl⟩ n k
    constructor
    · intro h w hw hn
      obtain ⟨j,hj,H⟩ := hu w n hw ((exists_congr (rep w)).2 ((null_iff_filling ..).1 hn))
      exact ⟨j,hj.trans h,(rep ..).1 H⟩
    · intro h
      by_contra! hk
      obtain ⟨w,hw,hn,hm⟩ := hl n k hk
      obtain ⟨j,hj,H⟩ := h w hw ((null_iff_filling ..).2 ((exists_congr (rep w)).1 hn))
      exact hm j hj ((rep ..).2 H)
  · intro h
    constructor
    · intro w n hw hn
      obtain ⟨j,hj,H⟩ := (h n (g n)).1 le_rfl w hw ((null_iff_filling ..).2 ((exists_congr (rep w)).1 hn))
      exact ⟨j,hj,(rep ..).2 H⟩
    · intro n k hk
      have hneg := mt (h n k).2 hk.not_ge
      push Not at hneg
      obtain ⟨w,hw,hn,hm⟩ := hneg
      exact ⟨w,hw,(exists_congr (rep w)).2 ((null_iff_filling ..).1 hn),fun j hj H => hm j hj ((rep ..).1 H)⟩

theorem arbitrary_realization_iff (f : Rate) :
    (∃ (α : Type) (R : Set (FreeGroup α)) (g : Rate), IsDehnFunction R g ∧ classOf g = classOf f) ↔
      (∃ (d : ℕ) (S : FiniteTable.Word d → Bool), FiniteTable.Matches f (FiniteTable.table S)) ∨
        ∃ (S : Words ℕ → Bool) (g : Rate), WordTest S g ∧ classOf g = classOf f := by
  classical
  constructor
  · rintro ⟨α,R,g,hg,he⟩
    obtain ⟨S,hct,hS⟩ := countable_subpresentation R g hg
    let Q := (FreeGroup.map (Subtype.val : S → α)) ⁻¹' R
    rcases finite_or_infinite S with hfin | hinf
    · let _ := Fintype.ofFinite S
      let e := (Fintype.equivFin S).symm
      exact Or.inl ((FiniteTable.realization_iff_oracle_table f).1 ⟨_,_,g,dehn_rename e Q g hS,he⟩)
    · let _ := hct.to_subtype
      obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ S))
      let P := (FreeGroup.map e) ⁻¹' Q
      let M (w : Words ℕ) := decide (FreeGroup.mk w ∈ P)
      have hM : relSet M = P := by
        ext r
        constructor
        · rintro ⟨w,hw,rfl⟩
          simpa [M] using hw
        · intro hr
          exact ⟨r.toWord,by simpa [M,FreeGroup.mk_toWord] using hr,FreeGroup.mk_toWord⟩
      exact Or.inr ⟨M,g,(wordTest_iff M g).2 (hM ▸ dehn_rename e Q g hS),he⟩
  · rintro (H | ⟨S,g,H,he⟩)
    · obtain ⟨d,R,g,hg,he⟩ := (FiniteTable.realization_iff_oracle_table f).2 H
      exact ⟨Fin d,R,g,hg,he⟩
    · exact ⟨ℕ,relSet S,g,(wordTest_iff S g).1 H,he⟩

private theorem fp_code (S : Words ℕ → Bool) :
    FiniteModel S ↔ Group.IsFinitelyPresented (PresentedGroup (relSet S)) := by
  apply FiniteTable.finite_quotient_iff
  intro w
  exact (exists_congr (fun k => traces (x := FreeGroup.mk w) (k := k))).trans (null_iff_filling ..).symm

private theorem fp_rename {α β : Type*} (e : β ≃ α) (R : Set (FreeGroup α))
    [Group.IsFinitelyPresented (PresentedGroup R)] :
    Group.IsFinitelyPresented (PresentedGroup ((FreeGroup.map e) ⁻¹' R)) := by
  have eq : (FreeGroup.map e) ⁻¹' R = (FreeGroup.freeGroupCongr e.symm) '' R := by
    ext g
    constructor
    · intro h
      exact ⟨FreeGroup.map e g,h,(FreeGroup.freeGroupCongr e).symm_apply_apply g⟩
    · rintro ⟨a,ha,rfl⟩
      change FreeGroup.map e (FreeGroup.map e.symm a) ∈ R
      simpa [FreeGroup.map.comp] using ha
  rw [eq]
  exact Group.IsFinitelyPresented.equiv (PresentedGroup.equivPresentedGroup R e.symm)

theorem arbitrary_fp_iff (f : Rate) :
    (∃ (α : Type) (R : Set (FreeGroup α)) (g : Rate), Group.IsFinitelyPresented (PresentedGroup R) ∧
      IsDehnFunction R g ∧ classOf g = classOf f) ↔
      (∃ (d : ℕ) (S : FiniteTable.Word d → Bool), FiniteTable.HasFiniteModel S ∧ FiniteTable.Matches f (FiniteTable.table S)) ∨
        ∃ (S : Words ℕ → Bool) (g : Rate), FiniteModel S ∧ WordTest S g ∧ classOf g = classOf f := by
  classical
  constructor
  · rintro ⟨α,R,g,hfp,hg,he⟩
    let _ := hfp
    obtain ⟨m,T,_,⟨isom⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := PresentedGroup R)
    have : Countable (FreeGroup (Fin m)) := by
      change Countable (Quot (FreeGroup.Red.Step (α := Fin m)))
      infer_instance
    have : Countable (PresentedGroup T) := (PresentedGroup.mk_surjective T).countable
    have : Countable (PresentedGroup R) := isom.injective.countable
    obtain ⟨S,hct,⟨egrp⟩,hS⟩ := countable_group_hull R g hg
    let Q := (FreeGroup.map (Subtype.val : S → α)) ⁻¹' R
    have : Group.IsFinitelyPresented (PresentedGroup Q) := Group.IsFinitelyPresented.equiv egrp.symm
    rcases finite_or_infinite S with hfin | hinf
    · let _ := Fintype.ofFinite S
      let e := (Fintype.equivFin S).symm
      exact Or.inl ((FiniteTable.abstract_fp_realization_iff f).1 ⟨_,_,g,fp_rename e Q,dehn_rename e Q g hS,he⟩)
    · let _ := hct.to_subtype
      obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ S))
      let P := (FreeGroup.map e) ⁻¹' Q
      let M (w : Words ℕ) := decide (FreeGroup.mk w ∈ P)
      have hM : relSet M = P := by
        ext r
        constructor
        · rintro ⟨w,hw,rfl⟩
          simpa [M] using hw
        · intro hr
          exact ⟨r.toWord,by simpa [M,FreeGroup.mk_toWord] using hr,FreeGroup.mk_toWord⟩
      exact Or.inr ⟨M,g,(fp_code M).2 (hM ▸ fp_rename e Q),(wordTest_iff M g).2 (hM ▸ dehn_rename e Q g hS),he⟩
  · rintro (H | ⟨S,g,F,H,he⟩)
    · obtain ⟨d,R,g,hfp,hg,he⟩ := (FiniteTable.abstract_fp_realization_iff f).2 H
      exact ⟨Fin d,R,g,hfp,hg,he⟩
    · exact ⟨ℕ,relSet S,g,(fp_code S).1 F,(wordTest_iff S g).1 H,he⟩

end GrowthInterval.Dehn.CountableAlphabet

namespace GrowthInterval.Answer

open Dehn Dehn.FiniteTable Cheeger Cheeger.GraphCuts Cheeger.MetricGeometry Consistency

/-- Two consequences about possible growth, expressed directly on rates. -/
def RealizationBounds : Prop :=
  (∀ x y : Rate, AffineLE x y → ¬ AffineLE y x →
    ∃ z : Rate, AffineLE x z ∧ ¬ AffineLE z x ∧ AffineLE z y ∧ ¬ AffineLE y z ∧
      ∀ (P : PresentationCode) (g : Rate), IsDehnFunction (relators P) g → ¬ Equivalent g z) ∧
  ∀ g : Rate, Geometric (cuts false g) → ∀ n, g n ≤ n

private theorem class_eq (f g : Rate) : classOf f = classOf g ↔ Equivalent f g :=
  ⟨fun h => ⟨h.le,h.ge⟩,fun h => le_antisymm h.1 h.2⟩

theorem order_description : OrderDescription := by
  refine ⟨fun f g _ _ => OrderType.affineLE_iff_counts f g,?_,OrderType.below_exponential_iff⟩
  intro A hA hcut
  let p : OrderType.Pattern := ⟨A,hA⟩
  have he : positions (OrderType.decode p) = A := congrArg OrderType.Pattern.carrier (OrderType.marks_decode p)
  have hc : deficit (positions (OrderType.decode p)) (Set.range (fun i : ℕ => 2^i)) := by rwa [he]
  exact ⟨OrderType.decode p,(OrderType.below_exponential_iff _).2 hc,he⟩

private noncomputable def rep (x : Growth) : Rate := ofAntisymmetrization (· ≤ ·) x

private theorem rep_class (x : Growth) : classOf (rep x) = x := toAntisymmetrization_ofAntisymmetrization _ _

private theorem below_rep (x : FormalReview.BelowExp) : below (rep x.val) := by
  change classOf (rep x.val) ≤ classOf exponential
  rw [rep_class]
  exact x.property

private theorem below_max {f g : Rate} (hf : below f) (hg : below g) : below (f.pointwiseMax g) := by
  change classOf (f.pointwiseMax g) ≤ classOf exponential
  rw [classOf_pointwiseMax]
  exact sup_le hf hg

private theorem below_min {f g : Rate} (hf : below f) : below (f.pointwiseMin g) := by
  change classOf (f.pointwiseMin g) ≤ classOf exponential
  rw [classOf_pointwiseMin]
  exact inf_le_left.trans hf

theorem chain_description : ChainDescription := by
  classical
  constructor
  · obtain ⟨φ,hφ⟩ := FormalReview.exists_surjective_chain_hom
    let H (f : Rate) := if h : below f then φ ⟨classOf f,h⟩ else false
    refine ⟨H,?_,?_⟩
    · intro f g hf hg
      let x : FormalReview.BelowExp := ⟨classOf f,hf⟩
      let y : FormalReview.BelowExp := ⟨classOf g,hg⟩
      have hm : below (f.pointwiseMax g) := below_max hf hg
      have hn : below (f.pointwiseMin g) := below_min hf
      simp only [H,hf,hg,hm,hn,↓reduceDIte]
      exact ⟨fun h => OrderHomClass.mono φ (show x ≤ y from h),map_sup φ x y,map_inf φ x y⟩
    · intro b
      obtain ⟨x,hx⟩ := hφ b
      refine ⟨rep x.val,below_rep x,?_⟩
      simp only [H,below_rep x,↓reduceDIte]
      exact (congrArg φ (Subtype.ext (rep_class x.val))).trans hx
  · intro L _ H hH
    have same (f g : Rate) (hf : below f) (hg : below g) (he : classOf f = classOf g) : H f = H g :=
      le_antisymm ((hH f g hf hg).1 he.le) ((hH g f hg hf).1 he.ge)
    let φ : LatticeHom FormalReview.BelowExp L :=
      { toFun x := H (rep x.val)
        map_sup' x y := by
          let f := rep x.val
          let g := rep y.val
          have h : classOf (rep (x ⊔ y).val) = classOf (f.pointwiseMax g) := by
            simp only [rep_class,classOf_pointwiseMax,f,g]
            rfl
          have hfg : below (f.pointwiseMax g) := below_max (below_rep x) (below_rep y)
          exact (same _ _ (below_rep (x ⊔ y)) hfg h).trans ((hH f g (below_rep x) (below_rep y)).2.1)
        map_inf' x y := by
          let f := rep x.val
          let g := rep y.val
          have h : classOf (rep (x ⊓ y).val) = classOf (f.pointwiseMin g) := by
            simp only [rep_class,classOf_pointwiseMin,f,g]
            rfl
          have hfg : below (f.pointwiseMin g) := below_min (below_rep x)
          exact (same _ _ (below_rep (x ⊓ y)) hfg h).trans ((hH f g (below_rep x) (below_rep y)).2.2) }
    obtain ⟨x,y,_,hxy,_,he⟩ := Consequences.comparable_in_same_fiber φ
      (classOf linear) (classOf quadratic) polynomial_interval.1 polynomial_interval.2
    refine ⟨rep x.val,rep y.val,below_rep x,below_rep y,?_,?_,he⟩
    · change classOf (rep x.val) ≤ classOf (rep y.val)
      simpa only [rep_class] using (show x.val ≤ y.val from hxy.le)
    · change ¬ classOf (rep y.val) ≤ classOf (rep x.val)
      simpa only [rep_class] using (show ¬ y.val ≤ x.val from hxy.not_ge)

theorem dehn_description : DehnDescription := by
  intro f
  simpa only [DehnDescription,RealizedByPresentation,RealizedByFinitePresentation,class_eq] using
    And.intro (CountableAlphabet.arbitrary_realization_iff f) (And.intro (realization_iff_oracle_table f)
      (And.intro (finite_realization_iff f) (And.intro (abstract_fp_realization_iff f) (CountableAlphabet.arbitrary_fp_iff f))))

theorem geometric_tests (W : ℕ → ℕ → Bool) :
    Geometric W ↔ W 0 1 = true ∧ ∃ b : ℕ → ℕ, ∀ n, FinitePass (cutTests W) b n := by
  rw [geometric_iff_graphs, ← labeled_iff_finite]
  constructor
  · rintro ⟨V,G,hv,hw⟩
    let _ := hv
    obtain ⟨D,H,hd,h⟩ := natural_labels G
    exact ⟨D,H,hd,fun k v => (hw k v).trans (h k v)⟩
  · rintro ⟨D,G,hd,h⟩
    exact ⟨D,G.induce D,hd.to_subtype,fun k v => (h k v).trans (restricted_induce D G k v)⟩

theorem cheeger_description : CheegerDescription := by
  exact fun f q => exists_congr (fun g => and_congr_right fun _ => geometric_tests (cuts q g))

theorem realization_bounds : RealizationBounds := by
  constructor
  · intro x y hxy hyx
    obtain ⟨z,hz,hno⟩ := unrealized_in_every_interval (classOf x) (classOf y) (lt_of_le_not_ge hxy hyx)
    have hx : classOf x < classOf (rep z) := (rep_class z).symm ▸ hz.1
    have hy : classOf (rep z) < classOf y := (rep_class z).symm ▸ hz.2
    refine ⟨rep z,hx.le,hx.not_ge,hy.le,hy.not_ge,?_⟩
    intro P g hg he
    exact hno ⟨P,g,hg,((class_eq g (rep z)).2 he).trans (rep_class z)⟩
  · intro g h n
    obtain ⟨V,G,_,hw⟩ := (geometric_iff_graphs _).1 h
    by_cases hn : g n = 0
    · simp [hn]
    have cut : HasCut G (g n) n := (hw (g n) n).1 (by simp [cuts,Realization.volumeCuts,hn])
    obtain ⟨A,ha,hsize,hbound⟩ := cut
    by_contra! hbig
    have zero (T : Finset V) : observed G A T = 0 := by
      by_contra nz
      have hs := Nat.mul_le_mul_left (g n) (Nat.one_le_iff_ne_zero.2 nz)
      rw [Nat.mul_one] at hs
      exact hbig.not_ge (hs.trans ((hbound T).trans hsize))
    have jump := (hw (g n + 1) n).2 ⟨A,ha,hsize,fun T => by simp [zero T]⟩
    simp [cuts,Realization.volumeCuts] at jump

theorem finite_description : FiniteDescription := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f t _
    simp only [markTest,decide_eq_true_eq,positions,Set.mem_range]
    constructor
    · rintro ⟨i,h⟩; exact ⟨i,h⟩
    · rintro ⟨i,h⟩; exact ⟨⟨i,by omega⟩,h⟩
  · intro u hu hcut
    let p := OrderType.ofSequence u hu
    have he : positions (OrderType.decode p) = Set.range u := congrArg OrderType.Pattern.carrier (OrderType.marks_decode p)
    have hc : deficit (positions (OrderType.decode p)) (Set.range (fun i : ℕ => 2^i)) := by rwa [he]
    refine ⟨OrderType.decode p,(OrderType.below_exponential_iff _).2 hc,?_,he⟩
    funext n
    exact congrArg (fun x => 2^(x-Nat.log 2 n)-1) (OrderType.position_ofSequence u hu (Nat.log 2 n))
  · intro L _ q hq f g hf hg hfg hgf
    exact le_antisymm (hq f g hf hg ((order_description.1 f g hf hg).2 hfg))
      (hq g f hg hf ((order_description.1 g f hg hf).2 hgf))
  · intro f g N _ hg
    obtain ⟨h,hp,he⟩ := OrderType.finite_prefix_realizes f g N
    exact ⟨h,show classOf h ≤ classOf exponential from he.le.trans hg,hp,(class_eq h g).1 he⟩

theorem answer : OrderDescription ∧ ChainDescription ∧ DehnDescription ∧ CheegerDescription ∧ FiniteDescription :=
  ⟨order_description,chain_description,dehn_description,cheeger_description,finite_description⟩

end GrowthInterval.Answer

end OMA.S_mo_429662

theorem OMA.solution : type_of% @OMA.S_mo_429662.main := by
  exact OMA.S_mo_429662.GrowthInterval.Answer.answer
