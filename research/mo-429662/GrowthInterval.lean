import Mathlib.Data.Nat.Find
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.LatticeIntervals
import Mathlib.Tactic.Ring

/-! An interval theorem for the growth order in Denis T's MathOverflow question 429662.
The functions in this file are arbitrary nondecreasing natural-valued functions.
For a related separated-scale construction, see the density lemma in section 1 of
Marek Badura, “Prescribing growth type of complete Riemannian manifolds of bounded
geometry”, Annales Polonici Mathematici 75 (2000), pp. 167–175. -/

namespace GrowthInterval

open Filter

/-- The affine comparison in the question, with the smaller function first. -/
def AffineLE (f g : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ n, f n ≤ c * g (c * n + c) + c

/-- A representative of a growth type. -/
structure Rate where
  toFun : ℕ → ℕ
  mono : Monotone toFun

instance : CoeFun Rate (fun _ => ℕ → ℕ) := ⟨Rate.toFun⟩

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

/-- Pointwise maximum of two representatives. -/
def Rate.pointwiseMax (f g : Rate) : Rate :=
  ⟨fun n => max (f n) (g n), fun _ _ h => max_le_max (f.mono h) (g.mono h)⟩

/-- Pointwise minimum of two representatives. -/
def Rate.pointwiseMin (f g : Rate) : Rate :=
  ⟨fun n => min (f n) (g n), fun _ _ h => min_le_min (f.mono h) (g.mono h)⟩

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

/-! Successive markers leave a whole affine rescaling inside one block. Each new
height defeats the lower rate and the previous height at the current scale. -/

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
