import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Spanning trees of two graphs joined at a root

The two-copy construction identifies the roots of two copies of a finite connected
graph. Its minimum spanning-tree diameter is twice the original root eccentricity.
Packing trees that attain this diameter is equivalent to packing minimum-depth
trees in the original rooted graph.

Juho posed the packing question at https://mathoverflow.net/questions/194201.
The rooted depth-two hardness inputs come from Theorem 2 of Bermond and
Fraigniaud, *Broadcasting and NP-Completeness* (Alon's proof), and Lemma 7.3 of
Lee, Lin, Tsai and Wu, https://arxiv.org/html/2611.05043v1#S7.Thmlemma3.
The declarations below formalize the graph-theoretic transfer.

Lean formalization by @Groundfrontdev.
-/

namespace SimpleGraph.RootDouble

variable {V : Type*}

/-- Two copies of the vertex type, with their roots identified at `(r, r)`. -/
abbrev Vertices (r : V) := {p : V × V // p.2 = r ∨ p.1 = r}

/-- The vertex in the left copy. -/
def left (r x : V) : Vertices r := ⟨(x, r), Or.inl rfl⟩

/-- The vertex in the right copy. -/
def right (r x : V) : Vertices r := ⟨(r, x), Or.inr rfl⟩

theorem left_root (r : V) : left r r = right r r := rfl

instance (r : V) : Inhabited (Vertices r) := ⟨left r r⟩

/-- Put the edges of `A` on the left and those of `B` on the right. -/
def glue (r : V) (A B : SimpleGraph V) : SimpleGraph (Vertices r) where
  Adj x y := (x.val.2 = r ∧ y.val.2 = r ∧ A.Adj x.val.1 y.val.1) ∨
    (x.val.1 = r ∧ y.val.1 = r ∧ B.Adj x.val.2 y.val.2)
  symm := ⟨by
    rintro x y (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
    · exact Or.inl ⟨hy, hx, h.symm⟩
    · exact Or.inr ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨by rintro x (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h.ne rfl⟩

variable {r : V} {A B G : SimpleGraph V}

@[simp] theorem adj_left {x y : V} :
    (glue r A B).Adj (left r x) (left r y) ↔ A.Adj x y := by
  simp [glue, left]

@[simp] theorem adj_right {x y : V} :
    (glue r A B).Adj (right r x) (right r y) ↔ B.Adj x y := by
  simp [glue, right]

private def leftHom (r : V) (A B : SimpleGraph V) : A →g glue r A B :=
  ⟨left r, fun h ↦ adj_left.mpr h⟩

private def rightHom (r : V) (A B : SimpleGraph V) : B →g glue r A B :=
  ⟨right r, fun h ↦ adj_right.mpr h⟩

private theorem eq_left {x : Vertices r} (h : x.val.2 = r) :
    x = left r x.val.1 := Subtype.ext (Prod.ext rfl h)

private theorem eq_right {x : Vertices r} (h : x.val.1 = r) :
    x = right r x.val.2 := Subtype.ext (Prod.ext h rfl)

/-- A walk projects to two walks whose lengths add to its length. -/
theorem split_walk {x y : Vertices r} (p : (glue r A B).Walk x y) :
    ∃ a : A.Walk x.val.1 y.val.1, ∃ b : B.Walk x.val.2 y.val.2,
      a.length + b.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, .nil, rfl⟩
  | cons h p ih =>
    obtain ⟨a, b, hab⟩ := ih
    rcases h with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩
    · refine ⟨.cons h a, b.copy (hy.trans hx.symm) rfl, ?_⟩
      change _ = p.length + 1
      simp only [Walk.length_cons, Walk.length_copy]
      omega
    · refine ⟨a.copy (hy.trans hx.symm) rfl, .cons h b, ?_⟩
      change _ = p.length + 1
      simp only [Walk.length_cons, Walk.length_copy]
      omega

private theorem connected_glue (ha : A.Connected) (hb : B.Connected) :
    (glue r A B).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨left r r, fun x ↦ ?_⟩
  rcases x.property with hx | hx
  · rw [eq_left hx]
    exact (ha r x.val.1).map (leftHom r A B)
  · rw [eq_right hx, left_root]
    exact (hb r x.val.2).map (rightHom r A B)

private theorem connected_halves (h : (glue r A B).Connected) : A.Connected ∧ B.Connected := by
  constructor
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨r, fun x ↦ ?_⟩
    obtain ⟨p⟩ := h (left r r) (left r x)
    obtain ⟨a, _, _⟩ := split_walk p
    exact ⟨a⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨r, fun x ↦ ?_⟩
    obtain ⟨p⟩ := h (right r r) (right r x)
    obtain ⟨_, b, _⟩ := split_walk p
    exact ⟨b⟩

theorem glue_mono {A' B' : SimpleGraph V} (ha : A ≤ A') (hb : B ≤ B') :
    glue r A B ≤ glue r A' B' := by
  rintro x y (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
  · exact Or.inl ⟨hx, hy, ha h⟩
  · exact Or.inr ⟨hx, hy, hb h⟩

/-- Every spanning subgraph of the glued graph is determined by its two restrictions. -/
theorem glue_restrictions {T : SimpleGraph (Vertices r)} (ht : T ≤ glue r A B) :
    glue r (T.comap (left r)) (T.comap (right r)) = T := by
  ext x y
  constructor
  · rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
    · exact (eq_left hx).symm ▸ (eq_left hy).symm ▸ h
    · exact (eq_right hx).symm ▸ (eq_right hy).symm ▸ h
  · intro h
    rcases ht h with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩
    · refine Or.inl ⟨hx, hy, ?_⟩
      change T.Adj (left r x.val.1) (left r y.val.1)
      rwa [← eq_left hx, ← eq_left hy]
    · refine Or.inr ⟨hx, hy, ?_⟩
      change T.Adj (right r x.val.2) (right r y.val.2)
      rwa [← eq_right hx, ← eq_right hy]

private theorem left_le {T : SimpleGraph (Vertices r)} (h : T ≤ glue r A B) :
    T.comap (left r) ≤ A := fun _ _ e ↦ adj_left.mp (h e)

private theorem right_le {T : SimpleGraph (Vertices r)} (h : T ≤ glue r A B) :
    T.comap (right r) ≤ B := fun _ _ e ↦ adj_right.mp (h e)

/-- A one-vertex union is a tree exactly when both of its halves are trees. -/
theorem isTree_glue_iff : (glue r A B).IsTree ↔ A.IsTree ∧ B.IsTree := by
  constructor
  · intro ht
    obtain ⟨ha, hb⟩ := connected_halves ht.connected
    exact ⟨⟨ha, ht.isAcyclic.comap (leftHom r A B)
      (fun _ _ e ↦ congrArg (fun z : Vertices r ↦ z.val.1) e)⟩,
      ⟨hb, ht.isAcyclic.comap (rightHom r A B)
      (fun _ _ e ↦ congrArg (fun z : Vertices r ↦ z.val.2) e)⟩⟩
  · rintro ⟨ha, hb⟩
    refine isTree_of_minimal_connected ⟨connected_glue ha.connected hb.connected, ?_⟩
    intro S hs hle
    have heq := glue_restrictions hle
    obtain ⟨hl, hr⟩ := connected_halves (heq.symm ▸ hs)
    have el := (isTree_iff_minimal_connected.mp ha).eq_of_le hl (left_le hle)
    have er := (isTree_iff_minimal_connected.mp hb).eq_of_le hr (right_le hle)
    rw [el, er] at heq
    exact heq.le

private theorem disjoint_glue {A' B' : SimpleGraph V}
    (ha : Disjoint A A') (hb : Disjoint B B') :
    Disjoint (glue r A B) (glue r A' B') := by
  rw [SimpleGraph.disjoint_left] at *
  rintro x y (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩) (⟨hx', hy', h'⟩ | ⟨hx', hy', h'⟩)
  · exact ha _ _ h h'
  · exact h.ne (hx'.trans hy'.symm)
  · exact h.ne (hx'.trans hy'.symm)
  · exact hb _ _ h h'

private theorem cross_le_diam [Finite V] (hc : (glue r A B).Connected) (x y : V) :
    A.dist x r + B.dist r y ≤ (glue r A B).diam := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (left r x) (right r y)
  obtain ⟨a, b, hab⟩ := split_walk p
  calc
    A.dist x r + B.dist r y ≤ a.length + b.length := add_le_add (A.dist_le a) (B.dist_le b)
    _ = (glue r A B).dist (left r x) (right r y) := hab.trans hp
    _ ≤ _ := SimpleGraph.dist_le_diam (connected_iff_ediam_ne_top.mp hc)

private theorem dist_map_le {U : Type*} {H : SimpleGraph U} (f : A →g H)
    {x y : V} (h : A.Reachable x y) : H.dist (f x) (f y) ≤ A.dist x y := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  simpa only [Walk.length_map, hp] using H.dist_le (p.map f)

private theorem diam_le_twice (ha : A.Connected) (hb : B.Connected) {d : ℕ}
    (hA : ∀ x, A.dist r x ≤ d) (hB : ∀ x, B.dist r x ≤ d) :
    (glue r A B).diam ≤ 2 * d := by
  let W := glue r A B
  have hc : W.Connected := connected_glue ha hb
  have hroot (z : Vertices r) : W.dist (left r r) z ≤ d := by
    rcases z.property with hz | hz
    · rw [eq_left hz]
      exact (dist_map_le (leftHom r A B) (ha r z.val.1)).trans (hA _)
    · rw [eq_right hz, left_root]
      exact (dist_map_le (rightHom r A B) (hb r z.val.2)).trans (hB _)
  obtain ⟨x, y, hxy⟩ := W.exists_dist_eq_diam
  change W.diam ≤ _
  rw [← hxy]
  have h := hc.dist_triangle (u := x) (v := left r r) (w := y)
  rw [W.dist_comm (u := x) (v := left r r)] at h
  have hx := hroot x
  have hy := hroot y
  omega

/-- A finite connected graph has a spanning tree preserving all distances to a given root. -/
theorem exists_distance_preserving_tree [Finite V] (hc : G.Connected) (r : V) :
    ∃ T ≤ G, T.IsTree ∧ ∀ x, T.dist x r = G.dist x r := by
  classical
  have closer (v : {x : V // x ≠ r}) :
      ∃ w, G.Adj v.val w ∧ G.dist w r < G.dist v.val r := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v.val r
    obtain ⟨w, h, q, rfl⟩ := Walk.exists_eq_cons_of_ne v.property p
    refine ⟨w, h, ?_⟩
    rw [← hp, Walk.length_cons]
    exact Nat.lt_succ_of_le (G.dist_le q)
  choose parent hadj hcloser using closer
  let edge (v : {x : V // x ≠ r}) : Sym2 V := s(v.val, parent v)
  let T : SimpleGraph V := fromEdgeSet (Set.range edge)
  have hle : T ≤ G := by
    change fromEdgeSet (Set.range edge) ≤ G
    rw [fromEdgeSet_le]
    rintro e ⟨⟨v, rfl⟩, _⟩
    exact hadj v
  have step (v : {x : V // x ≠ r}) : T.Adj v.val (parent v) :=
    ⟨⟨v, rfl⟩, (hadj v).ne⟩
  have paths (x : V) : ∃ p : T.Walk x r, p.length ≤ G.dist x r := by
    generalize he : G.dist x r = n
    induction n using Nat.strong_induction_on generalizing x
    rename_i n ih
    by_cases hx : x = r
    · subst x
      exact ⟨.nil, Nat.zero_le _⟩
    · let v : {x : V // x ≠ r} := ⟨x, hx⟩
      have hlt : G.dist (parent v) r < n := (hcloser v).trans_eq he
      obtain ⟨p, hp⟩ := ih _ hlt (parent v) rfl
      refine ⟨.cons (step v) p, ?_⟩
      rw [Walk.length_cons]
      omega
  have hconn : T.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨r, fun x ↦ ?_⟩
    obtain ⟨p, _⟩ := paths x
    exact p.reverse.reachable
  have hedge : T.edgeSet.ncard ≤ Nat.card {x : V // x ≠ r} := by
    calc
      T.edgeSet.ncard ≤ (Set.range edge).ncard := by
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rw [show T = fromEdgeSet (Set.range edge) from rfl, edgeSet_fromEdgeSet]
        exact Set.sdiff_subset
      _ ≤ _ := by
        rw [← Set.image_univ, ← Set.ncard_univ]
        exact Set.ncard_image_le
  have hcard : Nat.card {x : V // x ≠ r} + 1 = Nat.card V := by
    change Nat.card ↥(({r} : Set V)ᶜ) + 1 = Nat.card V
    rw [Nat.card_coe_set_eq]
    simpa only [Set.ncard_singleton, Set.ncard_univ] using
      Set.ncard_compl_add_ncard ({r} : Set V)
  have ht : T.IsTree := isTree_iff_connected_and_card.mpr ⟨hconn,
    le_antisymm ((Nat.add_le_add_right hedge 1).trans_eq hcard) hconn.card_vert_le_card_edgeSet_add_one⟩
  refine ⟨T, hle, ht, fun x ↦ ?_⟩
  obtain ⟨p, hp⟩ := paths x
  exact le_antisymm ((T.dist_le p).trans hp) (Reachable.dist_anti hle (hconn x r))

private theorem farthest [Finite V] (G : SimpleGraph V) (r : V) :
    ∃ y, G.dist r y = (G.eccent r).toNat := by
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite r
  exact ⟨y, congrArg ENat.toNat hy⟩

private theorem dist_le_height [Finite V] (hc : G.Connected) (r x : V) :
    G.dist r x ≤ (G.eccent r).toNat := by
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite r
  apply ENat.toNat_le_toNat edist_le_eccent
  rw [← hy]
  exact edist_ne_top_iff_reachable.mpr (hc r y)

private theorem coe_height [Finite V] (hc : G.Connected) (r : V) :
    ((G.eccent r).toNat : ℕ∞) = G.eccent r := by
  obtain ⟨y, hy⟩ := G.exists_edist_eq_eccent_of_finite r
  rw [← hy]
  exact (hc r y).coe_dist_eq_edist

private theorem twice_le_tree_diam [Finite V] (hc : G.Connected)
    {T : SimpleGraph (Vertices r)} (hle : T ≤ glue r G G) (ht : T.IsTree) :
    2 * (G.eccent r).toNat ≤ T.diam := by
  obtain ⟨y, hy⟩ := farthest G r
  have h := cross_le_diam (r := r) (connected_glue hc hc) y y
  rw [G.dist_comm (u := y) (v := r), hy, ← two_mul] at h
  exact h.trans (diam_anti_of_ediam_ne_top hle (connected_iff_ediam_ne_top.mp ht.connected))

/-- The smallest diameter of a spanning tree of the double is twice the root eccentricity. -/
theorem minimum_diameter [Finite V] (hc : G.Connected) (r : V) :
    IsLeast {d : ℕ | ∃ T ≤ glue r G G, T.IsTree ∧ T.diam = d} (2 * (G.eccent r).toNat) := by
  obtain ⟨T, hle, ht, hdist⟩ := exists_distance_preserving_tree hc r
  have hdepth (x : V) : T.dist r x ≤ (G.eccent r).toNat := by
    rw [T.dist_comm (u := r) (v := x), hdist, G.dist_comm (u := x) (v := r)]
    exact dist_le_height hc r x
  have hgl : glue r T T ≤ glue r G G := glue_mono hle hle
  have htree : (glue r T T).IsTree := isTree_glue_iff.mpr ⟨ht, ht⟩
  constructor
  · exact ⟨glue r T T, hgl, htree, le_antisymm (diam_le_twice ht.connected ht.connected hdepth hdepth)
      (twice_le_tree_diam hc hgl htree)⟩
  · rintro _ ⟨S, hS, hst, rfl⟩
    exact twice_le_tree_diam hc hS hst

/-- A family of pairwise edge-disjoint spanning trees whose members satisfy `P`. -/
def Packs {U : Type*} (H : SimpleGraph U) (k : ℕ) (P : SimpleGraph U → Prop) : Prop :=
  ∃ T : Fin k → SimpleGraph U, (∀ i, T i ≤ H ∧ (T i).IsTree ∧ P (T i)) ∧
    Pairwise fun i j ↦ Disjoint (T i) (T j)

/-- Each member of the packing must attain the single-tree optimum. -/
def HasMinimumDiameter {U : Type*} (H T : SimpleGraph U) : Prop :=
  ∀ S ≤ H, S.IsTree → T.diam ≤ S.diam

/-- A spanning tree of the double is optimal exactly when its diameter attains the bound. -/
theorem optimal_diameter_iff [Finite V] (hc : G.Connected) {T : SimpleGraph (Vertices r)}
    (hle : T ≤ glue r G G) (ht : T.IsTree) :
    HasMinimumDiameter (glue r G G) T ↔ T.diam = 2 * (G.eccent r).toNat := by
  obtain ⟨S, hleS, htreeS, hdiamS⟩ := (minimum_diameter hc r).1
  constructor
  · intro hopt
    exact le_antisymm ((hopt S hleS htreeS).trans_eq hdiamS) (twice_le_tree_diam hc hle ht)
  · intro heq U hu hut
    rw [heq]
    exact twice_le_tree_diam hc hu hut

private theorem restriction_depth [Finite V] (hc : G.Connected)
    {T : SimpleGraph (Vertices r)} (hle : T ≤ glue r G G) (ht : T.IsTree)
    (hopt : HasMinimumDiameter (glue r G G) T) (x : V) :
    (T.comap (left r)).dist r x ≤ (G.eccent r).toNat := by
  let A := T.comap (left r)
  let B := T.comap (right r)
  have heq : glue r A B = T := glue_restrictions hle
  have halves : A.IsTree ∧ B.IsTree := isTree_glue_iff.mp (heq.symm ▸ ht)
  have hdiam := (optimal_diameter_iff hc hle ht).mp hopt
  obtain ⟨y, hy⟩ := farthest G r
  have hr : G.dist r y ≤ B.dist r y :=
    Reachable.dist_anti (right_le hle) (halves.2.connected r y)
  have h := cross_le_diam (heq.symm ▸ ht.connected) x y
  rw [heq, A.dist_comm (u := x) (v := r)] at h
  change A.dist r x ≤ _
  omega

/-- Optimal-diameter tree packings in the double correspond to minimum-depth tree
packings at the prescribed root. The equality on the right compares eccentricities
of the tree and the original graph. -/
theorem packing_iff [Finite V] (hc : G.Connected) (r : V) (k : ℕ) :
    Packs (glue r G G) k (HasMinimumDiameter (glue r G G)) ↔
      Packs G k (fun T ↦ T.eccent r = G.eccent r) := by
  constructor
  · rintro ⟨T, hT, hd⟩
    refine ⟨fun i ↦ (T i).comap (left r), ?_, ?_⟩
    · intro i
      obtain ⟨hle, ht, hopt⟩ := hT i
      let A := (T i).comap (left r)
      have hleA : A ≤ G := left_le hle
      have htA : A.IsTree := (isTree_glue_iff.mp ((glue_restrictions hle).symm ▸ ht)).1
      refine ⟨hleA, htA, ?_⟩
      change A.eccent r = G.eccent r
      rw [← coe_height htA.connected r, ← coe_height hc r]
      apply congrArg (fun n : ℕ ↦ (n : ℕ∞))
      apply le_antisymm
      · obtain ⟨x, hx⟩ := farthest A r
        exact hx ▸ restriction_depth hc hle ht hopt x
      · obtain ⟨y, hy⟩ := farthest G r
        rw [← hy]
        exact (Reachable.dist_anti hleA (htA.connected r y)).trans (dist_le_height htA.connected r y)
    · intro i j hij
      exact SimpleGraph.disjoint_left.mpr fun x y ↦
        SimpleGraph.disjoint_left.mp (hd hij) (left r x) (left r y)
  · rintro ⟨T, hT, hd⟩
    refine ⟨fun i ↦ glue r (T i) (T i), ?_, fun _ _ hij ↦ disjoint_glue (hd hij) (hd hij)⟩
    intro i
    obtain ⟨hle, ht, hh⟩ := hT i
    have hb (x : V) : (T i).dist r x ≤ (G.eccent r).toNat :=
      (dist_le_height ht.connected r x).trans_eq (congrArg ENat.toNat hh)
    refine ⟨glue_mono hle hle, isTree_glue_iff.mpr ⟨ht, ht⟩, fun S hS hs ↦ ?_⟩
    exact (diam_le_twice ht.connected ht.connected hb hb).trans (twice_le_tree_diam hc hS hs)

/-- The depth-two instances used in the hardness reduction give diameter-four instances. -/
theorem packing_diameter_four_iff [Finite V] (hc : G.Connected) (r : V)
    (hr : G.eccent r = 2) (k : ℕ) :
    Packs (glue r G G) k (fun T ↦ T.diam = 4) ↔ Packs G k (fun T ↦ T.eccent r = 2) := by
  have transfer := packing_iff hc r k
  rw [hr] at transfer
  refine Iff.trans ?_ transfer
  unfold Packs
  apply exists_congr
  intro T
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply and_congr_right
  intro hle
  apply and_congr_right
  intro ht
  simpa [hr] using (optimal_diameter_iff hc hle ht).symm

end SimpleGraph.RootDouble
