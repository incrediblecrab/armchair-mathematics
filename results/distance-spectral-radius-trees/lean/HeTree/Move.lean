import HeTree.Basic

/-! # The branch move (He, Section 2.3) -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### The branch move (He, Section 2.3, with one branch, `h = 1`) -/

namespace HeTree

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_pair_row (a p q : V) (c : ℝ) :
    ∑ j, (if a = p ∧ j = q then c else 0) = if a = p then c else 0 := by
  by_cases h : a = p
  · simp [h]
  · simp [h]

theorem sum_sum_pair (p q : V) (c : ℝ) :
    ∑ i, ∑ j, (if i = p ∧ j = q then c else 0) = c := by
  simp [sum_pair_row]

/-- Adjacency indicator of the moved graph. -/
theorem move_ind {G : SimpleGraph V} [DecidableRel G.Adj] {v z u : V}
    [DecidableRel (moveGraph G v z u).Adj]
    (hvz : G.Adj v z) (huz : ¬ G.Adj u z) (huv : u ≠ v) (huz' : u ≠ z) (i j : V) :
    (if (moveGraph G v z u).Adj i j then (1 : ℝ) else 0)
      = (if G.Adj i j then (1 : ℝ) else 0) + (if i = u ∧ j = z then (1 : ℝ) else 0)
        + (if i = z ∧ j = u then (1 : ℝ) else 0) - (if i = v ∧ j = z then (1 : ℝ) else 0)
        - (if i = z ∧ j = v then (1 : ℝ) else 0) := by
  have hvz' : v ≠ z := hvz.ne
  have hzv : z ≠ v := hvz'.symm
  have hzu : z ≠ u := huz'.symm
  have hvu : v ≠ u := huv.symm
  have huz2 : ¬ G.Adj z u := fun h => huz h.symm
  by_cases h1 : i = u ∧ j = z
  · obtain ⟨hi, hj⟩ := h1
    rw [hi, hj]
    have hA : (moveGraph G v z u).Adj u z :=
      moveGraph_adj.mpr ⟨huz', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    simp [hA, huz, huv, huz', hvz']
  by_cases h2 : i = z ∧ j = u
  · obtain ⟨hi, hj⟩ := h2
    rw [hi, hj]
    have hA : (moveGraph G v z u).Adj z u :=
      moveGraph_adj.mpr ⟨hzu, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    simp [hA, huz2, huv, hzu, hzv]
  by_cases h3 : i = v ∧ j = z
  · obtain ⟨hi, hj⟩ := h3
    rw [hi, hj]
    have hA : ¬ (moveGraph G v z u).Adj v z := by
      intro h
      rcases moveGraph_adj.mp h with ⟨_, ⟨_, h5, _⟩ | ⟨h5, _⟩ | ⟨h5, _⟩⟩
      · exact h5 ⟨rfl, rfl⟩
      · exact hvu h5
      · exact hvz' h5
    simp [hA, hvz, hvu, hvz']
  by_cases h4 : i = z ∧ j = v
  · obtain ⟨hi, hj⟩ := h4
    rw [hi, hj]
    have hA : ¬ (moveGraph G v z u).Adj z v := by
      intro h
      rcases moveGraph_adj.mp h with ⟨_, ⟨_, _, h5⟩ | ⟨h5, _⟩ | ⟨_, h5⟩⟩
      · exact h5 ⟨rfl, rfl⟩
      · exact hzu h5
      · exact hvu h5
    simp [hA, hvz.symm, hvu, hzu, hzv]
  have hiff : (moveGraph G v z u).Adj i j ↔ G.Adj i j := by
    rw [moveGraph_adj]
    constructor
    · rintro ⟨_, ⟨h, _, _⟩ | h | h⟩
      · exact h
      · exact absurd h h1
      · exact absurd h h2
    · intro h
      exact ⟨h.ne, Or.inl ⟨h, h3, h4⟩⟩
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  by_cases hG : G.Adj i j
  · rw [if_pos (hiff.mpr hG), if_pos hG]; ring
  · rw [if_neg (fun h => hG (hiff.mp h)), if_neg hG]; ring

theorem move_sum2 {G : SimpleGraph V} [DecidableRel G.Adj] {v z u : V}
    [DecidableRel (moveGraph G v z u).Adj]
    (hvz : G.Adj v z) (huz : ¬ G.Adj u z) (huv : u ≠ v) (huz' : u ≠ z) (f : V → V → ℝ) :
    ∑ i, ∑ j, (if (moveGraph G v z u).Adj i j then f i j else 0)
      = ∑ i, ∑ j, (if G.Adj i j then f i j else 0) + f u z + f z u - f v z - f z v := by
  have e : ∀ i j, (if (moveGraph G v z u).Adj i j then f i j else 0)
      = (if G.Adj i j then f i j else 0) + (if i = u ∧ j = z then f u z else 0)
        + (if i = z ∧ j = u then f z u else 0) - (if i = v ∧ j = z then f v z else 0)
        - (if i = z ∧ j = v then f z v else 0) := by
    intro i j
    have h := move_ind hvz huz huv huz' i j
    have e1 : ∀ (P : Prop) [Decidable P],
        (if P then f i j else 0) = (if P then (1 : ℝ) else 0) * f i j := by
      intro P _
      by_cases hP : P
      · rw [if_pos hP, if_pos hP, one_mul]
      · rw [if_neg hP, if_neg hP, zero_mul]
    have e2 : ∀ p q : V, (if i = p ∧ j = q then f p q else 0)
        = (if i = p ∧ j = q then (1 : ℝ) else 0) * f i j := by
      intro p q
      by_cases hpq : i = p ∧ j = q
      · rw [if_pos hpq, if_pos hpq, hpq.1, hpq.2, one_mul]
      · rw [if_neg hpq, if_neg hpq, zero_mul]
    rw [e1 ((moveGraph G v z u).Adj i j), e1 (G.Adj i j), e2 u z, e2 z u, e2 v z, e2 z v, h]
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_sum_pair]

theorem move_sum1 {G : SimpleGraph V} [DecidableRel G.Adj] {v z u : V}
    [DecidableRel (moveGraph G v z u).Adj]
    (hvz : G.Adj v z) (huz : ¬ G.Adj u z) (huv : u ≠ v) (huz' : u ≠ z) (g : V → ℝ) (a : V) :
    ∑ j, (if (moveGraph G v z u).Adj a j then g j else 0)
      = ∑ j, (if G.Adj a j then g j else 0) + (if a = u then g z else 0)
        + (if a = z then g u else 0) - (if a = v then g z else 0)
        - (if a = z then g v else 0) := by
  have e : ∀ j, (if (moveGraph G v z u).Adj a j then g j else 0)
      = (if G.Adj a j then g j else 0) + (if a = u ∧ j = z then g z else 0)
        + (if a = z ∧ j = u then g u else 0) - (if a = v ∧ j = z then g z else 0)
        - (if a = z ∧ j = v then g v else 0) := by
    intro j
    have h := move_ind hvz huz huv huz' a j
    have e1 : ∀ (P : Prop) [Decidable P],
        (if P then g j else 0) = (if P then (1 : ℝ) else 0) * g j := by
      intro P _
      by_cases hP : P
      · rw [if_pos hP, if_pos hP, one_mul]
      · rw [if_neg hP, if_neg hP, zero_mul]
    have e2 : ∀ p q : V, (if a = p ∧ j = q then g q else 0)
        = (if a = p ∧ j = q then (1 : ℝ) else 0) * g j := by
      intro p q
      by_cases hpq : a = p ∧ j = q
      · rw [if_pos hpq, if_pos hpq, hpq.2, one_mul]
      · rw [if_neg hpq, if_neg hpq, zero_mul]
    rw [e1 ((moveGraph G v z u).Adj a j), e1 (G.Adj a j), e2 u z, e2 z u, e2 v z, e2 z v, h]
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_pair_row]

/-- The move raises the degree of `u` by one, lowers that of `v` by one, and changes no other. -/
theorem moveGraph_degree {G : SimpleGraph V} [DecidableRel G.Adj] {v z u : V}
    [DecidableRel (moveGraph G v z u).Adj]
    (hvz : G.Adj v z) (huz : ¬ G.Adj u z) (huv : u ≠ v) (huz' : u ≠ z) (a : V) :
    ((moveGraph G v z u).degree a : ℝ)
      = (G.degree a : ℝ) + (if a = u then 1 else 0) - (if a = v then 1 else 0) := by
  have h : ∑ j, (if (moveGraph G v z u).Adj a j then (1 : ℝ) else 0)
      = ∑ j, (if G.Adj a j then (1 : ℝ) else 0) + (if a = u then (1 : ℝ) else 0)
        + (if a = z then (1 : ℝ) else 0) - (if a = v then (1 : ℝ) else 0)
        - (if a = z then (1 : ℝ) else 0) :=
    move_sum1 hvz huz huv huz' (fun _ => (1 : ℝ)) a
  rw [SimpleGraph.degree_eq_sum_if_adj (R := ℝ) (moveGraph G v z u) a,
    SimpleGraph.degree_eq_sum_if_adj (R := ℝ) G a, h]
  ring

theorem lap_apply_ind (H : SimpleGraph V) [DecidableRel H.Adj] (w : V → ℝ) (a : V) :
    (H.lapMatrix ℝ *ᵥ w) a = ∑ j, (if H.Adj a j then (w a - w j) else 0) := by
  have hN : ∑ c ∈ H.neighborFinset a, w c = ∑ j, (if H.Adj a j then w j else 0) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp
  rw [SimpleGraph.lapMatrix_mulVec_apply, hN, SimpleGraph.degree_eq_sum_if_adj (R := ℝ) H a,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : H.Adj a j
  · rw [if_pos h, if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h, if_neg h]; ring

/-- He, equation (1): the degree deficits of a branch sum to one. -/
theorem branch_tau {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {v z : V}
    (hvz : G.Adj v z) : ∑ a ∈ side G v z, tau G a = 1 := by
  have h1 := dm_tau hT v
  have h2 := dm_tau hT z
  have h3 : ∑ a, tau G a = 2 := by
    have h0 : ∑ a, tau G a = ∑ a, ((2 : ℝ) - (G.degree a : ℝ)) := rfl
    rw [h0, Finset.sum_sub_distrib, sum_degree hT, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have h4 : ∀ a, (G.dist a v : ℝ) * tau G a - (G.dist a z : ℝ) * tau G a
      = 2 * (if a ∈ side G v z then tau G a else 0) - tau G a := by
    intro a
    have hd := adj_dist hT hvz a
    have e1 : G.dist a v = G.dist v a := SimpleGraph.dist_comm
    have e2 : G.dist a z = G.dist z a := SimpleGraph.dist_comm
    by_cases ha : a ∈ side G v z
    · have ha' : G.dist z a < G.dist v a := mem_side.mp ha
      have h5 : G.dist a v = G.dist a z + 1 := by omega
      have h6 : (G.dist a v : ℝ) = (G.dist a z : ℝ) + 1 := by exact_mod_cast h5
      rw [if_pos ha, h6]; ring
    · have ha' : ¬ G.dist z a < G.dist v a := fun h => ha (mem_side.mpr h)
      have h5 : G.dist a z = G.dist a v + 1 := by omega
      have h6 : (G.dist a z : ℝ) = (G.dist a v : ℝ) + 1 := by exact_mod_cast h5
      rw [if_neg ha, h6]; ring
  have h5 : ∑ a, ((G.dist a v : ℝ) * tau G a - (G.dist a z : ℝ) * tau G a) = 0 := by
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  rw [Finset.sum_congr rfl (fun a _ => h4 a), Finset.sum_sub_distrib, h3, ← Finset.mul_sum,
    Finset.sum_ite_mem, Finset.univ_inter] at h5
  linarith

/-- **The moving lemma** (He, Section 2.3, equations (7)–(8), one branch).  Let `x > 0` be an
eigenvector of `D(G)` for `ρ > 0`, let `z` be a neighbour of `v`, `u` a vertex outside the side
of `z` with `x u ≤ x v`, and assume every coordinate on the side of `z` is at least `x v`
(true for a descendant branch, by `branch_ge`).  Then every positive eigenvalue of the distance
matrix of the tree obtained by moving the branch from `v` to `u` is strictly smaller than `ρ`.

The tie case `x u = x v` is handled inside `Q`: the `u`-coordinate of `Q' x - x/ρ` equals
`-(Σ_{a ∈ branch} x a)/ρ ≠ 0`; the paper instead compares row `u` of `D'x` and `Dx` (equation (8)). -/
theorem move_lt {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hpos : ∀ a, 0 < x a) {v z u : V} (hvz : G.Adj v z)
    (hu : u ∉ side G v z) (huv : u ≠ v) (hxuv : x u ≤ x v)
    (hM : ∀ a ∈ side G v z, x v ≤ x a) [DecidableRel (moveGraph G v z u).Adj]
    {x' : V → ℝ} {rho' : ℝ} (hrho' : 0 < rho')
    (hx' : dm (moveGraph G v z u) *ᵥ x' = rho' • x') (hx'0 : x' ≠ 0) : rho' < rho := by
  have hz : z ∈ side G v z := z_mem_side hvz
  have hvM : v ∉ side G v z := v_not_mem_side hvz
  have huz' : u ≠ z := fun h => by subst h; exact hu hz
  have huz : ¬ G.Adj u z := fun h => huv (cross_edge hT hvz h.symm hz hu).2
  have hT' : (moveGraph G v z u).IsTree := moveGraph_isTree hT hvz hu huv
  have hx0 : x ≠ 0 := fun h => by
    have h1 := hpos v
    rw [h] at h1
    exact lt_irrefl _ h1
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = x v - x u := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, ∀ a, y a = if a ∈ side G v z then x a - s else x a :=
    ⟨_, fun _ => rfl⟩
  have yu : y u = x u := by rw [hy, if_neg hu]
  have yv : y v = x v := by rw [hy, if_neg hvM]
  have yz : y z = x z - s := by rw [hy, if_pos hz]
  -- (a) the Laplacian form is preserved
  have hpt : ∀ i j, (if G.Adj i j then (y i - y j) ^ 2 else 0)
      = (if G.Adj i j then (x i - x j) ^ 2 else 0)
        + (if i = v ∧ j = z then (y v - y z) ^ 2 - (x v - x z) ^ 2 else 0)
        + (if i = z ∧ j = v then (y v - y z) ^ 2 - (x v - x z) ^ 2 else 0) := by
    intro i j
    by_cases hij : G.Adj i j
    · rw [if_pos hij, if_pos hij]
      by_cases hi : i ∈ side G v z
      · by_cases hj : j ∈ side G v z
        · have c1 : ¬(i = v ∧ j = z) := fun h => by
            obtain ⟨h1, h2⟩ := h
            subst h1
            exact hvM hi
          have c2 : ¬(i = z ∧ j = v) := fun h => by
            obtain ⟨h1, h2⟩ := h
            subst h2
            exact hvM hj
          rw [if_neg c1, if_neg c2, hy i, hy j, if_pos hi, if_pos hj]; ring
        · obtain ⟨hiz, hjv⟩ := cross_edge hT hvz hij hi hj
          have c1 : ¬(i = v ∧ j = z) := fun h => hvz.ne (h.1.symm.trans hiz)
          rw [if_neg c1, if_pos ⟨hiz, hjv⟩, hiz, hjv]; ring
      · by_cases hj : j ∈ side G v z
        · obtain ⟨hjz, hiv⟩ := cross_edge hT hvz hij.symm hj hi
          have c2 : ¬(i = z ∧ j = v) := fun h => hvz.ne (hiv.symm.trans h.1)
          rw [if_pos ⟨hiv, hjz⟩, if_neg c2, hiv, hjz]; ring
        · have c1 : ¬(i = v ∧ j = z) := fun h => by
            obtain ⟨h1, h2⟩ := h
            subst h2
            exact hj hz
          have c2 : ¬(i = z ∧ j = v) := fun h => by
            obtain ⟨h1, h2⟩ := h
            subst h1
            exact hi hz
          rw [if_neg c1, if_neg c2, hy i, hy j, if_neg hi, if_neg hj]; ring
    · have c1 : ¬(i = v ∧ j = z) := fun h => by
        obtain ⟨h1, h2⟩ := h
        subst h1
        subst h2
        exact hij hvz
      have c2 : ¬(i = z ∧ j = v) := fun h => by
        obtain ⟨h1, h2⟩ := h
        subst h1
        subst h2
        exact hij hvz.symm
      rw [if_neg hij, if_neg hij, if_neg c1, if_neg c2]; ring
  have hE : ∑ i, ∑ j, (if G.Adj i j then (y i - y j) ^ 2 else 0)
      = ∑ i, ∑ j, (if G.Adj i j then (x i - x j) ^ 2 else 0)
        + ((y v - y z) ^ 2 - (x v - x z) ^ 2) + ((y v - y z) ^ 2 - (x v - x z) ^ 2) := by
    simp only [hpt, Finset.sum_add_distrib, sum_sum_pair]
  have hE' : ∑ i, ∑ j, (if (moveGraph G v z u).Adj i j then (y i - y j) ^ 2 else 0)
      = ∑ i, ∑ j, (if G.Adj i j then (y i - y j) ^ 2 else 0) + (y u - y z) ^ 2
        + (y z - y u) ^ 2 - (y v - y z) ^ 2 - (y z - y v) ^ 2 :=
    move_sum2 hvz huz huv huz' (fun i j => (y i - y j) ^ 2)
  have hL : y ⬝ᵥ ((moveGraph G v z u).lapMatrix ℝ *ᵥ y) = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    have h1 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ (moveGraph G v z u) y
    have h2 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G x
    rw [Matrix.toLinearMap₂'_apply'] at h1 h2
    rw [h1, h2, hE', hE, yu, yv, yz, hs]
    ring
  -- (b) the degree-deficit product is preserved
  have htau' : ∀ a, tau (moveGraph G v z u) a
      = tau G a - (if a = u then 1 else 0) + (if a = v then 1 else 0) := by
    intro a
    have h := moveGraph_degree hvz huz huv huz' a
    unfold tau
    rw [h]; ring
  have hbt := branch_tau hT hvz
  have hvu : ¬ v = u := fun h => huv h.symm
  have e : ∀ a, tau (moveGraph G v z u) a * y a
      = tau G a * x a - s * (if a ∈ side G v z then tau G a else 0)
        - (if a = u then x u else 0) + (if a = v then x v else 0) := by
    intro a
    rw [htau' a, hy a]
    by_cases ha : a ∈ side G v z
    · have hau : a ≠ u := fun h => by subst h; exact hu ha
      have hav : a ≠ v := fun h => by subst h; exact hvM ha
      rw [if_pos ha, if_pos ha, if_neg hau, if_neg hav, if_neg hau, if_neg hav]; ring
    · rw [if_neg ha, if_neg ha]
      by_cases hau : a = u
      · rw [hau, if_pos (rfl : u = u), if_pos (rfl : u = u), if_neg huv, if_neg huv]; ring
      · by_cases hav : a = v
        · rw [hav, if_neg hvu, if_neg hvu, if_pos (rfl : v = v), if_pos (rfl : v = v)]; ring
        · rw [if_neg hau, if_neg hau, if_neg hav, if_neg hav]; ring
  have hτ : tau (moveGraph G v z u) ⬝ᵥ y = tau G ⬝ᵥ x := by
    have h1 : tau (moveGraph G v z u) ⬝ᵥ y = ∑ a, tau (moveGraph G v z u) a * y a := rfl
    have h2 : tau G ⬝ᵥ x = ∑ a, tau G a * x a := rfl
    rw [h1, h2, Finset.sum_congr rfl (fun a _ => e a), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter, hbt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hs]; ring
  -- (c) the `Q`-forms agree
  have hq : y ⬝ᵥ (gl (moveGraph G v z u) *ᵥ y) = x ⬝ᵥ (gl G *ᵥ x) := by
    rw [gl_bilin, gl_bilin, hL, hτ]
  have hqx : x ⬝ᵥ (gl G *ᵥ x) = rho⁻¹ * (x ⬝ᵥ x) := by
    rw [gl_eig G hT hn hrho hx, dotProduct_smul, smul_eq_mul]
  -- (d) the norm does not increase
  have hterm : ∀ a, y a * y a ≤ x a * x a := by
    intro a
    rw [hy a]
    by_cases ha : a ∈ side G v z
    · have h1 := hM a ha
      have h2 := hpos u
      have h3 : 0 ≤ x a - s := by rw [hs]; linarith
      have h4 : x a - s ≤ x a := by linarith
      simp only [if_pos ha]
      exact mul_le_mul h4 h4 h3 (le_trans h3 h4)
    · simp only [if_neg ha, le_refl]
  have hnorm : y ⬝ᵥ y ≤ x ⬝ᵥ x := Finset.sum_le_sum fun a _ => hterm a
  have hc : 0 < x ⬝ᵥ x := dot_self_pos' hx0
  obtain ⟨hle, heq⟩ := test_vector (moveGraph G v z u) hT' hn hrho hrho' hx' hx'0 hc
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
        by_cases ha : a ∈ side G v z
        · simp only [if_pos ha, sub_zero]
        · simp only [if_neg ha]
      rw [hyx] at hQy hτ
      have h1 := congrFun hQy u
      have h2 := congrFun (gl_eig G hT hn hrho hx) u
      rw [gl_mulVec] at h1 h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      have h3 : ∑ j, (if (moveGraph G v z u).Adj u j then (x u - x j) else 0)
          = ∑ j, (if G.Adj u j then (x u - x j) else 0) + (x u - x z) := by
        have h0 : ∑ j, (if (moveGraph G v z u).Adj u j then (x u - x j) else 0)
            = ∑ j, (if G.Adj u j then (x u - x j) else 0) + (if u = u then (x u - x z) else 0)
              + (if u = z then (x u - x u) else 0) - (if u = v then (x u - x z) else 0)
              - (if u = z then (x u - x v) else 0) :=
          move_sum1 hvz huz huv huz' (fun j => x u - x j) u
        rw [if_pos (rfl : u = u), if_neg huz', if_neg huv, if_neg huz'] at h0
        linarith
      rw [hτ, htau' u, lap_apply_ind, h3, if_pos (rfl : u = u), if_neg huv] at h1
      rw [lap_apply_ind] at h2
      have h5 : (tau G ⬝ᵥ x) / (2 * ((Fintype.card V : ℝ) - 1)) = -(1 / 2 : ℝ) * (x u - x z) := by
        linear_combination h2 - h1
      have h2N : (2 * ((Fintype.card V : ℝ) - 1)) ≠ 0 := mul_ne_zero two_ne_zero hN.ne'
      rw [div_eq_iff h2N] at h5
      have hS : rho * (tau G ⬝ᵥ x) = ((Fintype.card V : ℝ) - 1) * ∑ b, x b := by
        have h0 := tau_dot_dm hT x
        rw [hx, dotProduct_smul, smul_eq_mul] at h0
        exact h0
      have hP := potential_step hT hvz x
      rw [hx] at hP
      simp only [Pi.smul_apply, smul_eq_mul] at hP
      have hMpos : 0 < ∑ a ∈ side G v z, x a :=
        Finset.sum_pos (fun a _ => hpos a) ⟨z, hz⟩
      have hxuv' : x u = x v := by rw [hs] at hs1; linarith
      have h8 : ((Fintype.card V : ℝ) - 1) * (rho * (x z - x u))
          = ((Fintype.card V : ℝ) - 1) * ∑ b, x b := by
        rw [← hS, h5]; ring
      have h9 : rho * (x z - x u) = ∑ b, x b := mul_left_cancel₀ hN.ne' h8
      rw [hxuv'] at h9
      linarith
    · -- the strict case `x u < x v`
      have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs1)
      have hzlt : y z * y z < x z * x z := by
        rw [yz]
        have h1 := hM z hz
        have h2 := hpos u
        have h3 : 0 ≤ x z - s := by rw [hs]; linarith
        have h4 : x z - s < x z := by linarith
        exact mul_lt_mul'' h4 h4 h3 h3
      have hlt : y ⬝ᵥ y < x ⬝ᵥ x :=
        Finset.sum_lt_sum (fun a _ => hterm a) ⟨z, Finset.mem_univ z, hzlt⟩
      exact absurd hyc (ne_of_lt hlt)

/-- Every tree on at least two vertices has a positive eigenpair of its distance matrix. -/
theorem tree_perron (G : SimpleGraph V) (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ (rho : ℝ) (x : V → ℝ), 0 < rho ∧ (∀ a, 0 < x a) ∧ dm G *ᵥ x = rho • x := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  refine perron_exists (dm G) (fun a b => ?_) (fun a b => ?_) (fun a b hab => ?_) ⟨i, j, hij⟩
  · show (G.dist a b : ℝ) = (G.dist b a : ℝ)
    rw [SimpleGraph.dist_comm]
  · show (0 : ℝ) ≤ (G.dist a b : ℝ)
    exact Nat.cast_nonneg _
  · show (0 : ℝ) < (G.dist a b : ℝ)
    exact_mod_cast hT.connected.pos_dist_of_ne hab

/-- The distance spectral radius of a tree is its unique positive eigenvalue. -/
theorem specRadius_eq_of_pos (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hx0 : x ≠ 0) {r : ℝ} (hr : IsDistSpectralRadius G r) :
    r = rho :=
  hr.unique (isDistSpectralRadius_of_pos G hT hn hrho hx hx0)

/-- Every tree on at least two vertices has a distance spectral radius (so the predicate
`IsDistSpectralRadius` is never vacuous on trees). -/
theorem exists_isDistSpectralRadius (G : SimpleGraph V) (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) : ∃ r : ℝ, 0 < r ∧ IsDistSpectralRadius G r := by
  classical
  obtain ⟨rho, x, hrho, hxpos, hx⟩ := tree_perron G hT hn
  have hx0 : x ≠ 0 := fun h => by
    obtain ⟨i⟩ : Nonempty V := hT.connected.nonempty
    have h1 := hxpos i
    rw [h] at h1
    exact lt_irrefl _ h1
  exact ⟨rho, hrho, isDistSpectralRadius_of_pos G hT hn hrho hx hx0⟩

/-- **The moving lemma, for the distance spectral radius.** -/
theorem move_strict {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hpos : ∀ a, 0 < x a) {v z u : V} (hvz : G.Adj v z)
    (hu : u ∉ side G v z) (huv : u ≠ v) (hxuv : x u ≤ x v)
    (hM : ∀ a ∈ side G v z, x v ≤ x a) {r' : ℝ}
    (hr' : IsDistSpectralRadius (moveGraph G v z u) r') : r' < rho := by
  classical
  have hT' : (moveGraph G v z u).IsTree := moveGraph_isTree hT hvz hu huv
  obtain ⟨rho', x', hrho', hx'pos, hx'⟩ := tree_perron (moveGraph G v z u) hT' hn
  have hx'0 : x' ≠ 0 := fun h => by
    have h1 := hx'pos v
    rw [h] at h1
    exact lt_irrefl _ h1
  rw [specRadius_eq_of_pos (moveGraph G v z u) hT' hn hrho' hx' hx'0 hr']
  exact move_lt hT hn hrho hx hpos hvz hu huv hxuv hM hrho' hx' hx'0

end HeTree
