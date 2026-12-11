import HeTree.Move

/-! # The multi-branch move (He, Section 2.3, with `h = |Z|` branches at once), used by Theorem 2 -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ===== New material: Theorem 2 of He's preprint (Goubko's Conjecture 1) =====

Zixuan He, "Greedy breadth-first trees minimise distance spectral radii" (Zenodo,
doi:10.5281/zenodo.24871086), Theorem 2: for every realisable degree multiset of a tree on
`n ≥ 2` vertices, the greedy breadth-first tree is the unique minimiser of the distance spectral
radius among trees with that multiset, up to isomorphism.  The theorem and its proof are He's; the
conjecture is M. Goubko's (arXiv:1507.01733v2, Conjecture 1).  Below: the multi-branch move of
He's Section 2.3 (`h = |Z|` branches at once), the counting lemmas of the last paragraph of the
proof of Theorem 2, the greedy tree, and the assembly. -/

namespace HeTree

open Finset Matrix

section MultiMove

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- He, Section 2.3 with `h = |Z|` branches: move the branches at the children `z ∈ Z` of `v`
to `u` at once (delete every edge `v z`, `z ∈ Z`, and add every edge `u z`). -/
def mmove (G : SimpleGraph V) (v : V) (Z : Finset V) (u : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((G.Adj a b ∧ ¬(a = v ∧ b ∈ Z) ∧ ¬(a ∈ Z ∧ b = v)) ∨ (a = u ∧ b ∈ Z) ∨
    (a ∈ Z ∧ b = u))
  symm := by
    have key : ∀ a b : V,
        (a ≠ b ∧ ((G.Adj a b ∧ ¬(a = v ∧ b ∈ Z) ∧ ¬(a ∈ Z ∧ b = v)) ∨ (a = u ∧ b ∈ Z) ∨
          (a ∈ Z ∧ b = u))) →
        (b ≠ a ∧ ((G.Adj b a ∧ ¬(b = v ∧ a ∈ Z) ∧ ¬(b ∈ Z ∧ a = v)) ∨ (b = u ∧ a ∈ Z) ∨
          (b ∈ Z ∧ a = u))) := by
      rintro a b ⟨hne, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hne.symm, Or.inl ⟨h1.symm, fun h => h3 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩⟩⟩
      · exact ⟨hne.symm, Or.inr (Or.inr ⟨h2, h1⟩)⟩
      · exact ⟨hne.symm, Or.inr (Or.inl ⟨h2, h1⟩)⟩
    first
      | exact ⟨key⟩
      | exact fun a b h => key a b h
  loopless := by
    first
      | exact ⟨fun a h => h.1 rfl⟩
      | exact fun a h => h.1 rfl

theorem mmove_adj {G : SimpleGraph V} {v u a b : V} {Z : Finset V} :
    (mmove G v Z u).Adj a b ↔
      a ≠ b ∧ ((G.Adj a b ∧ ¬(a = v ∧ b ∈ Z) ∧ ¬(a ∈ Z ∧ b = v)) ∨ (a = u ∧ b ∈ Z) ∨
        (a ∈ Z ∧ b = u)) :=
  Iff.rfl

/-- Pointwise comparison of the adjacency of the moved graph with that of `G`. -/
theorem mm_pt {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V} {Z : Finset V}
    [DecidableRel (mmove G v Z u).Adj]
    (hZ : ∀ z ∈ Z, G.Adj v z) (huZ : u ∉ Z) (hnu : ∀ z ∈ Z, ¬ G.Adj u z) (huv : u ≠ v)
    (f : V → V → ℝ) (i j : V) :
    (if (mmove G v Z u).Adj i j then f i j else 0)
      = (if G.Adj i j then f i j else 0) + (if i = u ∧ j ∈ Z then f u j else 0)
        + (if i ∈ Z ∧ j = u then f i u else 0) - (if i = v ∧ j ∈ Z then f v j else 0)
        - (if i ∈ Z ∧ j = v then f i v else 0) := by
  have hvZ : v ∉ Z := fun h => (hZ v h).ne rfl
  have hvu : v ≠ u := fun h => huv h.symm
  by_cases h1 : i = u ∧ j ∈ Z
  · obtain ⟨hi, hj⟩ := h1
    rw [hi]
    have hA : (mmove G v Z u).Adj u j :=
      ⟨fun h => huZ (by rw [h]; exact hj), Or.inr (Or.inl ⟨rfl, hj⟩)⟩
    rw [if_pos hA, if_neg (hnu j hj), if_pos (show u = u ∧ j ∈ Z from ⟨rfl, hj⟩),
      if_neg (fun h : u ∈ Z ∧ j = u => huZ h.1), if_neg (fun h : u = v ∧ j ∈ Z => huv h.1),
      if_neg (fun h : u ∈ Z ∧ j = v => huZ h.1)]
    ring
  by_cases h2 : i ∈ Z ∧ j = u
  · obtain ⟨hi, hj⟩ := h2
    rw [hj]
    have hA : (mmove G v Z u).Adj i u :=
      ⟨fun h => huZ (by rw [← h]; exact hi), Or.inr (Or.inr ⟨hi, rfl⟩)⟩
    have hG : ¬ G.Adj i u := fun h => hnu i hi h.symm
    rw [if_pos hA, if_neg hG, if_neg (fun h : i = u ∧ u ∈ Z => huZ h.2),
      if_pos (show i ∈ Z ∧ u = u from ⟨hi, rfl⟩), if_neg (fun h : i = v ∧ u ∈ Z => huZ h.2),
      if_neg (fun h : i ∈ Z ∧ u = v => huv h.2)]
    ring
  by_cases h3 : i = v ∧ j ∈ Z
  · obtain ⟨hi, hj⟩ := h3
    rw [hi]
    have hA : ¬ (mmove G v Z u).Adj v j := by
      intro h
      rcases mmove_adj.mp h with ⟨_, ⟨_, h5, _⟩ | ⟨h5, _⟩ | ⟨h5, _⟩⟩
      · exact h5 ⟨rfl, hj⟩
      · exact hvu h5
      · exact hvZ h5
    rw [if_neg hA, if_pos (hZ j hj), if_neg (fun h : v = u ∧ j ∈ Z => hvu h.1),
      if_neg (fun h : v ∈ Z ∧ j = u => hvZ h.1), if_pos (show v = v ∧ j ∈ Z from ⟨rfl, hj⟩),
      if_neg (fun h : v ∈ Z ∧ j = v => hvZ h.1)]
    ring
  by_cases h4 : i ∈ Z ∧ j = v
  · obtain ⟨hi, hj⟩ := h4
    rw [hj]
    have hA : ¬ (mmove G v Z u).Adj i v := by
      intro h
      rcases mmove_adj.mp h with ⟨_, ⟨_, _, h5⟩ | ⟨_, h5⟩ | ⟨_, h5⟩⟩
      · exact h5 ⟨hi, rfl⟩
      · exact hvZ h5
      · exact hvu h5
    rw [if_neg hA, if_pos (hZ i hi).symm, if_neg (fun h : i = u ∧ v ∈ Z => hvZ h.2),
      if_neg (fun h : i ∈ Z ∧ v = u => hvu h.2), if_neg (fun h : i = v ∧ v ∈ Z => hvZ h.2),
      if_pos (show i ∈ Z ∧ v = v from ⟨hi, rfl⟩)]
    ring
  have hiff : (mmove G v Z u).Adj i j ↔ G.Adj i j := by
    constructor
    · intro h
      rcases mmove_adj.mp h with ⟨_, ⟨h5, _, _⟩ | h5 | h5⟩
      · exact h5
      · exact absurd h5 h1
      · exact absurd h5 h2
    · intro h
      exact ⟨h.ne, Or.inl ⟨h, h3, h4⟩⟩
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  by_cases hG : G.Adj i j
  · rw [if_pos (hiff.mpr hG), if_pos hG]; ring
  · rw [if_neg (fun h => hG (hiff.mp h)), if_neg hG]; ring

theorem sum_and_mem (P : Prop) [Decidable P] (Z : Finset V) (g : V → ℝ) :
    ∑ j, (if P ∧ j ∈ Z then g j else 0) = if P then ∑ j ∈ Z, g j else 0 := by
  by_cases hP : P
  · rw [if_pos hP, ← Finset.sum_filter]
    congr 1
    ext j
    simp [hP]
  · rw [if_neg hP]
    exact Finset.sum_eq_zero (fun j _ => if_neg (fun h => hP h.1))

theorem sum_and_eq (P : Prop) [Decidable P] (q : V) (c : ℝ) :
    ∑ j, (if P ∧ j = q then c else 0) = if P then c else 0 := by
  by_cases hP : P
  · rw [if_pos hP, Finset.sum_eq_single q (fun b _ hb => if_neg (fun h => hb h.2))
      (fun h => absurd (Finset.mem_univ q) h), if_pos (show P ∧ q = q from ⟨hP, rfl⟩)]
  · rw [if_neg hP]
    exact Finset.sum_eq_zero (fun j _ => if_neg (fun h => hP h.1))

theorem dsum_eq_mem (p : V) (Z : Finset V) (g : V → ℝ) :
    ∑ i, ∑ j, (if i = p ∧ j ∈ Z then g j else 0) = ∑ j ∈ Z, g j := by
  rw [Finset.sum_eq_single p (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_univ p) h), sum_and_mem, if_pos (rfl : p = p)]

theorem dsum_mem_eq (Z : Finset V) (q : V) (g : V → ℝ) :
    ∑ i, ∑ j, (if i ∈ Z ∧ j = q then g i else 0) = ∑ i ∈ Z, g i := by
  rw [Finset.sum_congr rfl (fun i _ => sum_and_eq (i ∈ Z) q (g i)), ← Finset.sum_filter]
  congr 1
  ext i
  simp

theorem mm_sum2 {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V} {Z : Finset V}
    [DecidableRel (mmove G v Z u).Adj]
    (hZ : ∀ z ∈ Z, G.Adj v z) (huZ : u ∉ Z) (hnu : ∀ z ∈ Z, ¬ G.Adj u z) (huv : u ≠ v)
    (f : V → V → ℝ) :
    ∑ i, ∑ j, (if (mmove G v Z u).Adj i j then f i j else 0)
      = ∑ i, ∑ j, (if G.Adj i j then f i j else 0) + ∑ z ∈ Z, f u z + ∑ z ∈ Z, f z u
        - ∑ z ∈ Z, f v z - ∑ z ∈ Z, f z v := by
  have e := fun i j => mm_pt hZ huZ hnu huv f i j
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, dsum_eq_mem, dsum_mem_eq]

theorem mm_sum1 {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V} {Z : Finset V}
    [DecidableRel (mmove G v Z u).Adj]
    (hZ : ∀ z ∈ Z, G.Adj v z) (huZ : u ∉ Z) (hnu : ∀ z ∈ Z, ¬ G.Adj u z) (huv : u ≠ v)
    (g : V → ℝ) (a : V) :
    ∑ j, (if (mmove G v Z u).Adj a j then g j else 0)
      = ∑ j, (if G.Adj a j then g j else 0) + (if a = u then ∑ z ∈ Z, g z else 0)
        + (if a ∈ Z then g u else 0) - (if a = v then ∑ z ∈ Z, g z else 0)
        - (if a ∈ Z then g v else 0) := by
  have e := fun j => mm_pt hZ huZ hnu huv (fun _ j => g j) a j
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_and_mem, sum_and_eq]

/-- The multi-branch move raises the degree of `u` by `|Z|`, lowers that of `v` by `|Z|`, and
changes no other degree (He: "This exchanges the two degrees" when `|Z| = deg v - deg u`). -/
theorem mm_degree {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V} {Z : Finset V}
    [DecidableRel (mmove G v Z u).Adj]
    (hZ : ∀ z ∈ Z, G.Adj v z) (huZ : u ∉ Z) (hnu : ∀ z ∈ Z, ¬ G.Adj u z) (huv : u ≠ v)
    (a : V) :
    ((mmove G v Z u).degree a : ℝ)
      = (G.degree a : ℝ) + (if a = u then (Z.card : ℝ) else 0)
        - (if a = v then (Z.card : ℝ) else 0) := by
  have h := mm_sum1 hZ huZ hnu huv (fun _ => (1 : ℝ)) a
  rw [SimpleGraph.degree_eq_sum_if_adj (R := ℝ) (mmove G v Z u) a,
    SimpleGraph.degree_eq_sum_if_adj (R := ℝ) G a, h]
  have hc : ∑ z ∈ Z, (1 : ℝ) = (Z.card : ℝ) := by simp
  rw [hc]
  ring

/-- Moving several child branches of `v` to a vertex `u` outside them gives a tree again. -/
theorem mm_isTree {G : SimpleGraph V} (hT : G.IsTree) {v u : V} {Z : Finset V}
    (hZ : ∀ z ∈ Z, G.Adj v z) (hu : ∀ z ∈ Z, u ∉ side G v z) (huv : u ≠ v) :
    (mmove G v Z u).IsTree := by
  classical
  have huZ : u ∉ Z := fun h => hu u h (z_mem_side (hZ u h))
  have hnu : ∀ z ∈ Z, ¬ G.Adj u z := fun z hz h =>
    huv (cross_edge hT (hZ z hz) h.symm (z_mem_side (hZ z hz)) (hu z hz)).2
  -- outside the moved branches every vertex still reaches `v`
  have hout : ∀ (n : ℕ) (a : V), (∀ z ∈ Z, a ∉ side G v z) → G.dist a v = n →
      (mmove G v Z u).Reachable a v := by
    intro n
    induction n with
    | zero =>
      intro a _ hd
      have h : a = v := (hT.connected.dist_eq_zero_iff).mp hd
      subst h
      exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro a ha hd
      have hav : a ≠ v := by
        intro h
        rw [h, SimpleGraph.dist_self] at hd
        omega
      obtain ⟨c, hc, hcd⟩ := closer_exists hT hav
      have hcs : ∀ z ∈ Z, c ∉ side G v z := by
        intro z hz hcs
        exact hav (cross_edge hT (hZ z hz) hc.symm hcs (ha z hz)).2
      have haZ : a ∉ Z := fun h => ha a h (z_mem_side (hZ a h))
      have hadj : (mmove G v Z u).Adj a c :=
        ⟨hc.ne, Or.inl ⟨hc, fun h => hav h.1, fun h => haZ h.1⟩⟩
      exact hadj.reachable.trans (ih c hcs (by omega))
  -- inside the branch at `z`, every vertex reaches `z`
  have hin : ∀ z ∈ Z, ∀ (n : ℕ) (a : V), a ∈ side G v z → G.dist a z = n →
      (mmove G v Z u).Reachable a z := by
    intro z hz n
    induction n with
    | zero =>
      intro a _ hd
      have h : a = z := (hT.connected.dist_eq_zero_iff).mp hd
      subst h
      exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro a ha hd
      have haz : a ≠ z := by
        intro h
        rw [h, SimpleGraph.dist_self] at hd
        omega
      obtain ⟨c, hc, hcd⟩ := closer_exists hT haz
      have hcs : c ∈ side G v z := by
        by_contra hcs
        exact haz (cross_edge hT (hZ z hz) hc ha hcs).1
      have hav : a ≠ v := by
        rintro rfl
        exact v_not_mem_side (hZ z hz) ha
      have hcv : c ≠ v := by
        rintro rfl
        exact v_not_mem_side (hZ z hz) hcs
      have hadj : (mmove G v Z u).Adj a c :=
        ⟨hc.ne, Or.inl ⟨hc, fun h => hav h.1, fun h => hcv h.2⟩⟩
      exact hadj.reachable.trans (ih c hcs (by omega))
  have hvu : (mmove G v Z u).Reachable u v := hout _ u hu rfl
  have hall : ∀ a, (mmove G v Z u).Reachable a u := by
    intro a
    by_cases ha : ∃ z ∈ Z, a ∈ side G v z
    · obtain ⟨z, hz, haz⟩ := ha
      have hzu : (mmove G v Z u).Adj z u :=
        ⟨fun h => huZ (by rw [← h]; exact hz), Or.inr (Or.inr ⟨hz, rfl⟩)⟩
      exact (hin z hz _ a haz rfl).trans hzu.reachable
    · push_neg at ha
      exact (hout _ a ha rfl).trans hvu.symm
  have hpre : (mmove G v Z u).Preconnected := fun a b => (hall a).trans (hall b).symm
  have hconn : (mmove G v Z u).Connected := by
    first
      | exact ⟨hpre⟩
      | exact (SimpleGraph.connected_iff _).mpr ⟨hpre, ⟨u⟩⟩
  -- the same number of edges: the degree sum is unchanged
  have hdeg := mm_degree (G := G) (v := v) (u := u) (Z := Z) hZ huZ hnu huv
  have hsum : ∑ a, (mmove G v Z u).degree a = ∑ a, G.degree a := by
    have h : ∑ a, ((mmove G v Z u).degree a : ℝ) = ∑ a, (G.degree a : ℝ) := by
      rw [Finset.sum_congr rfl (fun a _ => hdeg a), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (Finset.mem_univ u), if_pos (Finset.mem_univ v)]
      ring
    exact_mod_cast h
  have e1 := (mmove G v Z u).sum_degrees_eq_twice_card_edges
  have e2 := G.sum_degrees_eq_twice_card_edges
  have hG := hT.card_edgeFinset
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  simp only [Nat.card_eq_fintype_card]
  rw [← SimpleGraph.edgeFinset_card]
  omega

/-- Two distinct child branches of `v` are disjoint. -/
theorem side_disj {G : SimpleGraph V} (hT : G.IsTree) {v z z' a : V} (hvz : G.Adj v z)
    (hvz' : G.Adj v z') (ha : a ∈ side G v z) (ha' : a ∈ side G v z') : z = z' := by
  rw [mem_side] at ha ha'
  have h1 := adj_dist hT hvz a
  have h2 := adj_dist hT hvz' a
  exact closer_unique hT hvz hvz' (b := a) (by omega) (by omega)

theorem mm_pairwise {G : SimpleGraph V} (hT : G.IsTree) {v : V} {Z : Finset V}
    (hZ : ∀ z ∈ Z, G.Adj v z) : (Z : Set V).PairwiseDisjoint (side G v) := by
  intro z hz z' hz' hne
  show Disjoint (side G v z) (side G v z')
  exact Finset.disjoint_left.mpr (fun a ha ha' => hne (side_disj hT (hZ z hz) (hZ z' hz') ha ha'))

/-- He's equation (1), summed over the moved branches: `Σ_{a ∈ M} τ_a = |Z|`. -/
theorem mm_tau_side {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {v : V}
    {Z : Finset V} (hZ : ∀ z ∈ Z, G.Adj v z) :
    ∑ a ∈ Z.biUnion (side G v), tau G a = (Z.card : ℝ) := by
  rw [Finset.sum_biUnion (mm_pairwise hT hZ),
    Finset.sum_congr rfl (fun z hz => branch_tau hT (hZ z hz))]
  simp

/-- The degree-deficit product is preserved by the multi-branch move and the shift by `-s` on
the moved branches, `s = x v - x u` (He, Section 2.3: "Thus (τ')ᵀ y = τᵀ x"). -/
theorem mm_tau_dot {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {v u : V}
    {Z : Finset V} [DecidableRel (mmove G v Z u).Adj]
    (hZ : ∀ z ∈ Z, G.Adj v z) (hu : ∀ z ∈ Z, u ∉ side G v z) (huv : u ≠ v)
    (x : V → ℝ) (s : ℝ) (hs : s = x v - x u) (y : V → ℝ)
    (hy : ∀ a, y a = if a ∈ Z.biUnion (side G v) then x a - s else x a) :
    tau (mmove G v Z u) ⬝ᵥ y = tau G ⬝ᵥ x := by
  have huZ : u ∉ Z := fun h => hu u h (z_mem_side (hZ u h))
  have hnu : ∀ z ∈ Z, ¬ G.Adj u z := fun z hz h =>
    huv (cross_edge hT (hZ z hz) h.symm (z_mem_side (hZ z hz)) (hu z hz)).2
  have hvu : v ≠ u := fun h => huv h.symm
  have huM : u ∉ Z.biUnion (side G v) := by
    rw [Finset.mem_biUnion]
    rintro ⟨z, hz, h⟩
    exact hu z hz h
  have hvM : v ∉ Z.biUnion (side G v) := by
    rw [Finset.mem_biUnion]
    rintro ⟨z, hz, h⟩
    exact v_not_mem_side (hZ z hz) h
  have hneM : ∀ a ∈ Z.biUnion (side G v), a ≠ v := by
    intro a ha h
    subst h
    exact hvM ha
  have htau' : ∀ a, tau (mmove G v Z u) a
      = tau G a - (if a = u then (Z.card : ℝ) else 0) + (if a = v then (Z.card : ℝ) else 0) := by
    intro a
    have h := mm_degree hZ huZ hnu huv a
    unfold tau
    rw [h]; ring
  have hbt := mm_tau_side hT hZ
  have e : ∀ a, tau (mmove G v Z u) a * y a
      = tau G a * x a - s * (if a ∈ Z.biUnion (side G v) then tau G a else 0)
        - (if a = u then (Z.card : ℝ) * x u else 0) + (if a = v then (Z.card : ℝ) * x v else 0) := by
    intro a
    rw [htau' a, hy a]
    by_cases ha : a ∈ Z.biUnion (side G v)
    · have hau : a ≠ u := fun h => huM (by rw [← h]; exact ha)
      have hav : a ≠ v := hneM a ha
      rw [if_pos ha, if_pos ha, if_neg hau, if_neg hav, if_neg hau, if_neg hav]; ring
    · rw [if_neg ha, if_neg ha]
      by_cases hau : a = u
      · rw [hau, if_pos (rfl : u = u), if_pos (rfl : u = u), if_neg huv, if_neg huv]; ring
      · by_cases hav : a = v
        · rw [hav, if_neg hvu, if_neg hvu, if_pos (rfl : v = v), if_pos (rfl : v = v)]; ring
        · rw [if_neg hau, if_neg hau, if_neg hav, if_neg hav]; ring
  have h1 : tau (mmove G v Z u) ⬝ᵥ y = ∑ a, tau (mmove G v Z u) a * y a := rfl
  have h2 : tau G ⬝ᵥ x = ∑ a, tau G a * x a := rfl
  rw [h1, h2, Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter, hbt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs]; ring

/-- He, equation (7) for `h = |Z|` branches: the multi-branch move with the shift by
`-s = -(x v - x u)` on the moved branches preserves the quadratic form of
`Q = D⁻¹ = -L/2 + ττᵀ/(2(n-1))`, for every vector `x`. -/
theorem mm_form {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {v u : V}
    {Z : Finset V} [DecidableRel (mmove G v Z u).Adj]
    (hZ : ∀ z ∈ Z, G.Adj v z) (hu : ∀ z ∈ Z, u ∉ side G v z) (huv : u ≠ v)
    (x : V → ℝ) (s : ℝ) (hs : s = x v - x u) (y : V → ℝ)
    (hy : ∀ a, y a = if a ∈ Z.biUnion (side G v) then x a - s else x a) :
    y ⬝ᵥ (gl (mmove G v Z u) *ᵥ y) = x ⬝ᵥ (gl G *ᵥ x) := by
  have huZ : u ∉ Z := fun h => hu u h (z_mem_side (hZ u h))
  have hnu : ∀ z ∈ Z, ¬ G.Adj u z := fun z hz h =>
    huv (cross_edge hT (hZ z hz) h.symm (z_mem_side (hZ z hz)) (hu z hz)).2
  have huM : u ∉ Z.biUnion (side G v) := by
    rw [Finset.mem_biUnion]
    rintro ⟨z, hz, h⟩
    exact hu z hz h
  have hvM : v ∉ Z.biUnion (side G v) := by
    rw [Finset.mem_biUnion]
    rintro ⟨z, hz, h⟩
    exact v_not_mem_side (hZ z hz) h
  have hneM : ∀ a ∈ Z.biUnion (side G v), a ≠ v := by
    intro a ha h
    subst h
    exact hvM ha
  have hZM : ∀ z ∈ Z, z ∈ Z.biUnion (side G v) := fun z hz =>
    Finset.mem_biUnion.mpr ⟨z, hz, z_mem_side (hZ z hz)⟩
  have yu : y u = x u := by rw [hy, if_neg huM]
  have yv : y v = x v := by rw [hy, if_neg hvM]
  have yz : ∀ z ∈ Z, y z = x z - s := fun z hz => by rw [hy, if_pos (hZM z hz)]
  -- (a) the Laplacian form is preserved
  have hpt : ∀ i j, (if G.Adj i j then (y i - y j) ^ 2 else 0)
      = (if G.Adj i j then (x i - x j) ^ 2 else 0)
        + (if i = v ∧ j ∈ Z then (y v - y j) ^ 2 - (x v - x j) ^ 2 else 0)
        + (if i ∈ Z ∧ j = v then (y i - y v) ^ 2 - (x i - x v) ^ 2 else 0) := by
    intro i j
    by_cases hij : G.Adj i j
    · rw [if_pos hij, if_pos hij]
      by_cases hi : i ∈ Z.biUnion (side G v)
      · by_cases hj : j ∈ Z.biUnion (side G v)
        · have c1 : ¬(i = v ∧ j ∈ Z) := fun h => hneM i hi h.1
          have c2 : ¬(i ∈ Z ∧ j = v) := fun h => hneM j hj h.2
          rw [if_neg c1, if_neg c2, hy i, hy j, if_pos hi, if_pos hj]; ring
        · obtain ⟨z, hz, hiz⟩ := Finset.mem_biUnion.mp hi
          have hjz : j ∉ side G v z := fun h => hj (Finset.mem_biUnion.mpr ⟨z, hz, h⟩)
          obtain ⟨h1, h2⟩ := cross_edge hT (hZ z hz) hij hiz hjz
          have c1 : ¬(i = v ∧ j ∈ Z) := fun h => hneM i hi h.1
          have c2 : i ∈ Z ∧ j = v := ⟨by rw [h1]; exact hz, h2⟩
          rw [if_neg c1, if_pos c2, h2]; ring
      · by_cases hj : j ∈ Z.biUnion (side G v)
        · obtain ⟨z, hz, hjz⟩ := Finset.mem_biUnion.mp hj
          have hiz : i ∉ side G v z := fun h => hi (Finset.mem_biUnion.mpr ⟨z, hz, h⟩)
          obtain ⟨h1, h2⟩ := cross_edge hT (hZ z hz) hij.symm hjz hiz
          have c1 : i = v ∧ j ∈ Z := ⟨h2, by rw [h1]; exact hz⟩
          have c2 : ¬(i ∈ Z ∧ j = v) := fun h => hneM j hj h.2
          rw [if_pos c1, if_neg c2, h2]; ring
        · have c1 : ¬(i = v ∧ j ∈ Z) := fun h => hj (hZM j h.2)
          have c2 : ¬(i ∈ Z ∧ j = v) := fun h => hi (hZM i h.1)
          rw [if_neg c1, if_neg c2, hy i, hy j, if_neg hi, if_neg hj]; ring
    · have c1 : ¬(i = v ∧ j ∈ Z) := fun h => hij (by rw [h.1]; exact hZ j h.2)
      have c2 : ¬(i ∈ Z ∧ j = v) := fun h => hij (by rw [h.2]; exact (hZ i h.1).symm)
      rw [if_neg hij, if_neg hij, if_neg c1, if_neg c2]; ring
  have hE : ∑ i, ∑ j, (if G.Adj i j then (y i - y j) ^ 2 else 0)
      = ∑ i, ∑ j, (if G.Adj i j then (x i - x j) ^ 2 else 0)
        + ∑ j ∈ Z, ((y v - y j) ^ 2 - (x v - x j) ^ 2)
        + ∑ i ∈ Z, ((y i - y v) ^ 2 - (x i - x v) ^ 2) := by
    simp only [hpt, Finset.sum_add_distrib, dsum_eq_mem, dsum_mem_eq]
  have hE' : ∑ i, ∑ j, (if (mmove G v Z u).Adj i j then (y i - y j) ^ 2 else 0)
      = ∑ i, ∑ j, (if G.Adj i j then (y i - y j) ^ 2 else 0) + ∑ z ∈ Z, (y u - y z) ^ 2
        + ∑ z ∈ Z, (y z - y u) ^ 2 - ∑ z ∈ Z, (y v - y z) ^ 2 - ∑ z ∈ Z, (y z - y v) ^ 2 :=
    mm_sum2 hZ huZ hnu huv (fun i j => (y i - y j) ^ 2)
  have s1 : ∑ z ∈ Z, (y u - y z) ^ 2 = ∑ z ∈ Z, (x v - x z) ^ 2 :=
    Finset.sum_congr rfl (fun z hz => by rw [yu, yz z hz, hs]; ring)
  have s2 : ∑ z ∈ Z, (y z - y u) ^ 2 = ∑ z ∈ Z, (x z - x v) ^ 2 :=
    Finset.sum_congr rfl (fun z hz => by rw [yu, yz z hz, hs]; ring)
  have s3 : ∑ j ∈ Z, ((y v - y j) ^ 2 - (x v - x j) ^ 2)
      = ∑ z ∈ Z, (y v - y z) ^ 2 - ∑ z ∈ Z, (x v - x z) ^ 2 := by
    rw [Finset.sum_sub_distrib]
  have s4 : ∑ i ∈ Z, ((y i - y v) ^ 2 - (x i - x v) ^ 2)
      = ∑ z ∈ Z, (y z - y v) ^ 2 - ∑ z ∈ Z, (x z - x v) ^ 2 := by
    rw [Finset.sum_sub_distrib]
  have hL : y ⬝ᵥ ((mmove G v Z u).lapMatrix ℝ *ᵥ y) = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    have h1 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ (mmove G v Z u) y
    have h2 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G x
    rw [Matrix.toLinearMap₂'_apply'] at h1 h2
    rw [h1, h2, hE', hE, s1, s2, s3, s4]
    ring
  -- (b) the degree-deficit product is preserved
  have hτ := mm_tau_dot hT hZ hu huv x s hs y hy
  -- (c) the `Q`-forms agree
  rw [gl_bilin, gl_bilin, hL, hτ]

/-- **The multi-branch moving lemma** (He, Section 2.3 with `h = |Z|` branches, as used in the
proof of Theorem 2).  Let `x > 0` be an eigenvector of `D(G)` for `ρ > 0`, `Z` a nonempty set of
neighbours of `v`, `u` a vertex outside all their sides, `x u ≤ x v`, and every coordinate on
those sides at least `x v`.  Then every positive eigenvalue of the distance matrix of the moved
tree is strictly smaller than `ρ`.  Tie case `x u = x v`: the `u`-coordinate of `Q'x - x/ρ`
does not vanish (by He's equation (4) on each moved edge), in place of the paper's row
comparison (8). -/
theorem mm_lt {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hpos : ∀ a, 0 < x a) {v u : V} {Z : Finset V}
    (hZ : ∀ z ∈ Z, G.Adj v z) (hZne : Z.Nonempty) (hu : ∀ z ∈ Z, u ∉ side G v z)
    (huv : u ≠ v) (hxuv : x u ≤ x v) (hM : ∀ z ∈ Z, ∀ a ∈ side G v z, x v ≤ x a)
    [DecidableRel (mmove G v Z u).Adj]
    {x' : V → ℝ} {rho' : ℝ} (hrho' : 0 < rho')
    (hx' : dm (mmove G v Z u) *ᵥ x' = rho' • x') (hx'0 : x' ≠ 0) : rho' < rho := by
  have huZ : u ∉ Z := fun h => hu u h (z_mem_side (hZ u h))
  have hnu : ∀ z ∈ Z, ¬ G.Adj u z := fun z hz h =>
    huv (cross_edge hT (hZ z hz) h.symm (z_mem_side (hZ z hz)) (hu z hz)).2
  have hT' : (mmove G v Z u).IsTree := mm_isTree hT hZ hu huv
  have hx0 : x ≠ 0 := fun h => by
    have h1 := hpos v
    rw [h] at h1
    exact lt_irrefl _ h1
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = x v - x u := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, ∀ a, y a = if a ∈ Z.biUnion (side G v) then x a - s else x a :=
    ⟨_, fun _ => rfl⟩
  have hq := mm_form hT hZ hu huv x s hs y hy
  have hqx : x ⬝ᵥ (gl G *ᵥ x) = rho⁻¹ * (x ⬝ᵥ x) := by
    rw [gl_eig G hT hn hrho hx, dotProduct_smul, smul_eq_mul]
  -- the norm does not increase
  have hterm : ∀ a, y a * y a ≤ x a * x a := by
    intro a
    rw [hy a]
    by_cases ha : a ∈ Z.biUnion (side G v)
    · obtain ⟨z, hz, haz⟩ := Finset.mem_biUnion.mp ha
      have h1 := hM z hz a haz
      have h2 := hpos u
      have h3 : 0 ≤ x a - s := by rw [hs]; linarith
      have h4 : x a - s ≤ x a := by linarith
      simp only [if_pos ha]
      exact mul_le_mul h4 h4 h3 (le_trans h3 h4)
    · simp only [if_neg ha, le_refl]
  have hnorm : y ⬝ᵥ y ≤ x ⬝ᵥ x := Finset.sum_le_sum fun a _ => hterm a
  have hc : 0 < x ⬝ᵥ x := dot_self_pos' hx0
  obtain ⟨hle, heq⟩ := test_vector (mmove G v Z u) hT' hn hrho hrho' hx' hx'0 hc
    (by rw [hq, hqx]) hnorm
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    obtain ⟨hyc, hQy⟩ := heq h
    by_cases hs1 : s = 0
    · -- the tie case `x u = x v`
      have hyx : y = x := by
        funext a
        rw [hy a, hs1]
        by_cases ha : a ∈ Z.biUnion (side G v)
        · simp only [if_pos ha, sub_zero]
        · simp only [if_neg ha]
      have hτ := mm_tau_dot hT hZ hu huv x s hs y hy
      rw [hyx] at hQy hτ
      have hdu := mm_degree hZ huZ hnu huv u
      have htu : tau (mmove G v Z u) u = tau G u - (Z.card : ℝ) := by
        unfold tau
        rw [hdu, if_pos (rfl : u = u), if_neg huv]
        ring
      have h1 := congrFun hQy u
      have h2 := congrFun (gl_eig G hT hn hrho hx) u
      rw [gl_mulVec] at h1 h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      have h3 : ∑ j, (if (mmove G v Z u).Adj u j then (x u - x j) else 0)
          = ∑ j, (if G.Adj u j then (x u - x j) else 0) + ∑ z ∈ Z, (x u - x z) := by
        have h0 := mm_sum1 hZ huZ hnu huv (fun j => x u - x j) u
        rw [if_pos (rfl : u = u), if_neg huZ, if_neg huv, if_neg huZ] at h0
        linarith
      rw [hτ, htu, lap_apply_ind, h3] at h1
      rw [lap_apply_ind] at h2
      have E1 : (tau G ⬝ᵥ x) / (2 * ((Fintype.card V : ℝ) - 1)) * (Z.card : ℝ)
          = -(1 / 2 : ℝ) * ∑ z ∈ Z, (x u - x z) := by
        linear_combination h2 - h1
      have h2N : (2 * ((Fintype.card V : ℝ) - 1)) ≠ 0 := mul_ne_zero two_ne_zero hN.ne'
      have E2 : (tau G ⬝ᵥ x) * (Z.card : ℝ)
          = -((Fintype.card V : ℝ) - 1) * ∑ z ∈ Z, (x u - x z) := by
        have h := E1
        rw [div_mul_eq_mul_div, div_eq_iff h2N] at h
        linear_combination h
      have hS : rho * (tau G ⬝ᵥ x) = ((Fintype.card V : ℝ) - 1) * ∑ b, x b := by
        have h0 := tau_dot_dm hT x
        rw [hx, dotProduct_smul, smul_eq_mul] at h0
        exact h0
      have E3 : ((Fintype.card V : ℝ) - 1) * ((∑ b, x b) * (Z.card : ℝ))
          = ((Fintype.card V : ℝ) - 1) * (-(rho * ∑ z ∈ Z, (x u - x z))) := by
        linear_combination rho * E2 - (Z.card : ℝ) * hS
      have E4 := mul_left_cancel₀ hN.ne' E3
      have hxuv' : x u = x v := by rw [hs] at hs1; linarith
      have hpot : ∀ z ∈ Z, -(∑ b, x b) < rho * (x u - x z) := by
        intro z hz
        have hP := potential_step hT (hZ z hz) x
        rw [hx] at hP
        simp only [Pi.smul_apply, smul_eq_mul] at hP
        have hMpos : 0 < ∑ a ∈ side G v z, x a :=
          Finset.sum_pos (fun a _ => hpos a) ⟨z, z_mem_side (hZ z hz)⟩
        have hexp : rho * (x v - x z) = rho * x v - rho * x z := by ring
        rw [hxuv', hexp]
        linarith
      have hsum : ∑ z ∈ Z, (-(∑ b, x b)) < ∑ z ∈ Z, rho * (x u - x z) :=
        Finset.sum_lt_sum_of_nonempty hZne hpot
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
      have h6 : (Z.card : ℝ) * (-(∑ b, x b)) = rho * ∑ z ∈ Z, (x u - x z) := by
        linear_combination -E4
      rw [h6] at hsum
      exact lt_irrefl _ hsum
    · -- the strict case `x u < x v`
      have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs1)
      obtain ⟨z, hz⟩ := hZne
      have hzM : z ∈ Z.biUnion (side G v) :=
        Finset.mem_biUnion.mpr ⟨z, hz, z_mem_side (hZ z hz)⟩
      have hzlt : y z * y z < x z * x z := by
        rw [hy z, if_pos hzM]
        have h1 := hM z hz z (z_mem_side (hZ z hz))
        have h2 := hpos u
        have h3 : 0 ≤ x z - s := by rw [hs]; linarith
        have h4 : x z - s < x z := by linarith
        exact mul_lt_mul'' h4 h4 h3 h3
      have hlt : y ⬝ᵥ y < x ⬝ᵥ x :=
        Finset.sum_lt_sum (fun a _ => hterm a) ⟨z, Finset.mem_univ z, hzlt⟩
      exact absurd hyc (ne_of_lt hlt)

/-- The multi-branch moving lemma, for the distance spectral radius. -/
theorem mm_strict {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hpos : ∀ a, 0 < x a) {v u : V} {Z : Finset V}
    (hZ : ∀ z ∈ Z, G.Adj v z) (hZne : Z.Nonempty) (hu : ∀ z ∈ Z, u ∉ side G v z)
    (huv : u ≠ v) (hxuv : x u ≤ x v) (hM : ∀ z ∈ Z, ∀ a ∈ side G v z, x v ≤ x a) {r' : ℝ}
    (hr' : IsDistSpectralRadius (mmove G v Z u) r') : r' < rho := by
  classical
  have hT' : (mmove G v Z u).IsTree := mm_isTree hT hZ hu huv
  obtain ⟨rho', x', hrho', hx'pos, hx'⟩ := tree_perron (mmove G v Z u) hT' hn
  have hx'0 : x' ≠ 0 := fun h => by
    have h1 := hx'pos v
    rw [h] at h1
    exact lt_irrefl _ h1
  rw [specRadius_eq_of_pos (mmove G v Z u) hT' hn hrho' hx' hx'0 hr']
  exact mm_lt hT hn hrho hx hpos hZ hZne hu huv hxuv hM hrho' hx' hx'0

end MultiMove

end HeTree

