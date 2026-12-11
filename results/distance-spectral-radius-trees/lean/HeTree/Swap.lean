import HeTree.Move

/-! # The degree-preserving swap (He, equations (5) and (6)) -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### The degree-preserving swap (He, equations (5) and (6)) -/

namespace HeTree

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- He's swap: delete edges `u p` and `v q`, add edges `u q` and `v p`. -/
def swapGraph (G : SimpleGraph V) (u p v q : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((G.Adj a b ∧ ¬(a = u ∧ b = p) ∧ ¬(a = p ∧ b = u) ∧ ¬(a = v ∧ b = q)
      ∧ ¬(a = q ∧ b = v))
    ∨ (a = u ∧ b = q) ∨ (a = q ∧ b = u) ∨ (a = v ∧ b = p) ∨ (a = p ∧ b = v))
  symm := by
    have key : ∀ a b : V,
        (a ≠ b ∧ ((G.Adj a b ∧ ¬(a = u ∧ b = p) ∧ ¬(a = p ∧ b = u) ∧ ¬(a = v ∧ b = q)
            ∧ ¬(a = q ∧ b = v))
          ∨ (a = u ∧ b = q) ∨ (a = q ∧ b = u) ∨ (a = v ∧ b = p) ∨ (a = p ∧ b = v))) →
        (b ≠ a ∧ ((G.Adj b a ∧ ¬(b = u ∧ a = p) ∧ ¬(b = p ∧ a = u) ∧ ¬(b = v ∧ a = q)
            ∧ ¬(b = q ∧ a = v))
          ∨ (b = u ∧ a = q) ∨ (b = q ∧ a = u) ∨ (b = v ∧ a = p) ∨ (b = p ∧ a = v))) := by
      rintro a b ⟨hne, ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hne.symm, Or.inl ⟨h1.symm, fun h => h3 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩,
          fun h => h5 ⟨h.2, h.1⟩, fun h => h4 ⟨h.2, h.1⟩⟩⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
      · exact ⟨hne.symm, Or.inr (Or.inl ⟨h2, h1⟩)⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
    first
      | exact ⟨key⟩
      | exact fun a b h => key a b h
  loopless := by
    first
      | exact ⟨fun a h => h.1 rfl⟩
      | exact fun a h => h.1 rfl

/-- The explicit description of the swapped graph. -/
theorem swapGraph_adj' {G : SimpleGraph V} {u p v q a b : V} :
    (swapGraph G u p v q).Adj a b ↔
      a ≠ b ∧ ((G.Adj a b ∧ ¬(a = u ∧ b = p) ∧ ¬(a = p ∧ b = u) ∧ ¬(a = v ∧ b = q)
          ∧ ¬(a = q ∧ b = v))
        ∨ (a = u ∧ b = q) ∨ (a = q ∧ b = u) ∨ (a = v ∧ b = p) ∨ (a = p ∧ b = v)) :=
  Iff.rfl

/-- Distinctness facts for a legal swap. -/
theorem swap_facts {G : SimpleGraph V} (hT : G.IsTree) {u p v q : V} (huv : u ≠ v)
    (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q) (hv : v ∉ side G u p) :
    u ≠ q ∧ v ≠ p ∧ p ≠ q ∧ ¬ G.Adj u q ∧ ¬ G.Adj v p := by
  have hq := z_mem_side hvq
  have hp := z_mem_side hup
  have h1 : ¬ G.Adj u q := fun h => huv (cross_edge hT hvq h.symm hq hu).2
  have h2 : ¬ G.Adj v p := fun h => huv (cross_edge hT hup h.symm hp hv).2.symm
  refine ⟨fun h => hu (by rw [h]; exact hq), fun h => hv (by rw [h]; exact hp),
    fun h => h1 (by rw [← h]; exact hup), h1, h2⟩

/-! #### Tree-ness of the swapped graph -/

/-- Every vertex outside both traded branches is still joined to `v` after the swap. -/
theorem swap_reach {G : SimpleGraph V} (hT : G.IsTree) {u p v q : V} (hup : G.Adj u p)
    (hvq : G.Adj v q) (hv : v ∉ side G u p) :
    ∀ (n : ℕ) (a : V), a ∉ side G u p → a ∉ side G v q → G.dist a v = n →
      (swapGraph G u p v q).Reachable a v := by
  intro n
  induction n with
  | zero =>
    intro a _ _ hd
    have h : a = v := (hT.connected.dist_eq_zero_iff).mp hd
    subst h
    exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro a ha1 ha2 hd
    have hav : a ≠ v := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd
      omega
    obtain ⟨c, hc, hcd⟩ := closer_exists hT hav
    have hc2 : c ∉ side G v q := fun hcs => hav (cross_edge hT hvq hc.symm hcs ha2).2
    have hc1 : c ∉ side G u p := by
      intro hcs
      obtain ⟨hcp, hau⟩ := cross_edge hT hup hc.symm hcs ha1
      apply hv
      rw [mem_side]
      rw [hcp, hau] at hcd
      omega
    have hadj : (swapGraph G u p v q).Adj a c :=
      swapGraph_adj'.mpr ⟨hc.ne, Or.inl ⟨hc,
        fun h => hc1 (by rw [h.2]; exact z_mem_side hup),
        fun h => ha1 (by rw [h.1]; exact z_mem_side hup),
        fun h => hav h.1,
        fun h => ha2 (by rw [h.1]; exact z_mem_side hvq)⟩⟩
    exact hadj.reachable.trans (ih c hc1 hc2 (by omega))

/-- A set closed under adjacency is closed under walks. -/
theorem swap_closed {H : SimpleGraph V} (S : Finset V)
    (hcl : ∀ a b, H.Adj a b → a ∈ S → b ∈ S) {a b : V} (w : H.Walk a b) : a ∈ S → b ∈ S := by
  induction w with
  | nil => exact fun ha => ha
  | cons hadj _ ih => exact fun ha => ih (hcl _ _ hadj ha)

/-- A legal swap of two branches gives a tree again. -/
theorem swapGraph_isTree {G : SimpleGraph V} (hT : G.IsTree) {u p v q : V} (huv : u ≠ v)
    (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q) (hv : v ∉ side G u p) :
    (swapGraph G u p v q).IsTree := by
  obtain ⟨huq, hvp, hpq, hnuq, hnvp⟩ := swap_facts hT huv hup hvq hu hv
  have hp := z_mem_side hup
  have hq := z_mem_side hvq
  have huv' : (swapGraph G u p v q).Reachable u v :=
    swap_reach hT hup hvq hv _ u (v_not_mem_side hup) hu rfl
  have huq' : (swapGraph G u p v q).Adj u q :=
    swapGraph_adj'.mpr ⟨huq, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hvp' : (swapGraph G u p v q).Adj v p :=
    swapGraph_adj'.mpr ⟨hvp, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hup' : (swapGraph G u p v q).Reachable u p := huv'.trans hvp'.reachable
  have hvq' : (swapGraph G u p v q).Reachable v q := huv'.symm.trans huq'.reachable
  have hadj : ∀ a b, G.Adj a b → (swapGraph G u p v q).Reachable a b := by
    intro a b hab
    by_cases h1 : a = u ∧ b = p
    · rw [h1.1, h1.2]; exact hup'
    by_cases h2 : a = p ∧ b = u
    · rw [h2.1, h2.2]; exact hup'.symm
    by_cases h3 : a = v ∧ b = q
    · rw [h3.1, h3.2]; exact hvq'
    by_cases h4 : a = q ∧ b = v
    · rw [h4.1, h4.2]; exact hvq'.symm
    exact (swapGraph_adj'.mpr ⟨hab.ne, Or.inl ⟨hab, h1, h2, h3, h4⟩⟩).reachable
  have hpre : (swapGraph G u p v q).Preconnected := fun a b =>
    (hT.connected.preconnected a b).elim fun w => reach_of_walk hadj w
  have hconn : (swapGraph G u p v q).Connected :=
    (SimpleGraph.connected_iff _).mpr ⟨hpre, hT.connected.nonempty⟩
  have hle : swapGraph G u p v q
      ≤ (cutGraph (cutGraph G u p) v q ⊔ SimpleGraph.edge u q) ⊔ SimpleGraph.edge v p := by
    intro a b h
    rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj, SimpleGraph.edge_adj]
    rcases swapGraph_adj'.mp h with ⟨hne, ⟨hG, h1, h2, h3, h4⟩ | h5 | h5 | h5 | h5⟩
    · exact Or.inl (Or.inl (cutGraph_adj.mpr ⟨cutGraph_adj.mpr ⟨hG, h1, h2⟩, h3, h4⟩))
    · exact Or.inl (Or.inr ⟨Or.inl h5, hne⟩)
    · exact Or.inl (Or.inr ⟨Or.inr h5, hne⟩)
    · exact Or.inr ⟨Or.inl h5, hne⟩
    · exact Or.inr ⟨Or.inr h5, hne⟩
  have hacyc0 : (cutGraph (cutGraph G u p) v q).IsAcyclic :=
    hT.isAcyclic.anti (fun a b h => (cutGraph_adj.mp (cutGraph_adj.mp h).1).1)
  have hn1 : ¬ (cutGraph (cutGraph G u p) v q).Reachable u q := by
    intro h
    apply cut_not_reachable hT hvq hu
    have hmono : ∀ a b, (cutGraph (cutGraph G u p) v q).Adj a b →
        (cutGraph G v q).Reachable a b := by
      intro a b hab
      have h1 := cutGraph_adj.mp hab
      have h2 := cutGraph_adj.mp h1.1
      have h3 : (cutGraph G v q).Adj a b := cutGraph_adj.mpr ⟨h2.1, h1.2⟩
      exact h3.reachable
    exact h.elim fun w => reach_of_walk hmono w
  have hqS : q ∉ side G u p := fun hqs => huv (cross_edge hT hup hvq.symm hqs hv).2.symm
  have hcl : ∀ a b, (cutGraph (cutGraph G u p) v q ⊔ SimpleGraph.edge u q).Adj a b →
      a ∈ side G u p → b ∈ side G u p := by
    intro a b hab ha
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
    rcases hab with hab | ⟨hab | hab, _⟩
    · have h1 := cutGraph_adj.mp (cutGraph_adj.mp hab).1
      by_contra hb
      exact h1.2.2 (cross_edge hT hup h1.1 ha hb)
    · exfalso
      rw [hab.1] at ha
      exact v_not_mem_side hup ha
    · exfalso
      rw [hab.1] at ha
      exact hqS ha
  have hn2 : ¬ (cutGraph (cutGraph G u p) v q ⊔ SimpleGraph.edge u q).Reachable v p := by
    intro h
    exact h.symm.elim fun w => hv (swap_closed (side G u p) hcl w hp)
  have hacyc1 := SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hn1 hacyc0
  have hacyc2 := SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hn2 hacyc1
  exact ⟨hconn, hacyc2.anti hle⟩

/-! #### Sums over the adjacency of the swapped graph -/

theorem swap_pair_row (a s t : V) (c : ℝ) :
    ∑ j, (if a = s ∧ j = t then c else 0) = if a = s then c else 0 := by
  by_cases h : a = s
  · simp [h]
  · simp [h]

theorem swap_pair_sum (s t : V) (c : ℝ) :
    ∑ i, ∑ j, (if i = s ∧ j = t then c else 0) = c := by
  simp [swap_pair_row]

/-- The adjacency indicator of the swapped graph, weighted by an arbitrary `f`. -/
theorem swap_pt {G : SimpleGraph V} [DecidableRel G.Adj] {u p v q : V}
    [DecidableRel (swapGraph G u p v q).Adj] (hT : G.IsTree) (huv : u ≠ v)
    (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q) (hv : v ∉ side G u p)
    (f : V → V → ℝ) (i j : V) :
    (if (swapGraph G u p v q).Adj i j then f i j else 0)
      = (if G.Adj i j then f i j else 0)
        + (if i = u ∧ j = q then f u q else 0) + (if i = q ∧ j = u then f q u else 0)
        + (if i = v ∧ j = p then f v p else 0) + (if i = p ∧ j = v then f p v else 0)
        - (if i = u ∧ j = p then f u p else 0) - (if i = p ∧ j = u then f p u else 0)
        - (if i = v ∧ j = q then f v q else 0) - (if i = q ∧ j = v then f q v else 0) := by
  obtain ⟨huq, hvp, hpq, hnuq, hnvp⟩ := swap_facts hT huv hup hvq hu hv
  have hup' : u ≠ p := hup.ne
  have hvq' : v ≠ q := hvq.ne
  have hnuq' : ¬ G.Adj q u := fun h => hnuq h.symm
  have hnvp' : ¬ G.Adj p v := fun h => hnvp h.symm
  have hpu := hup.symm
  have hqv := hvq.symm
  by_cases c1 : i = u ∧ j = q
  · rw [c1.1, c1.2]
    simp [swapGraph_adj', hup, hpu, hvq, hqv, hnuq, hnuq', hnvp, hnvp', huv, huv.symm, huq,
      huq.symm, hvp, hvp.symm, hpq, hpq.symm, hup', hup'.symm, hvq', hvq'.symm]
  by_cases c2 : i = q ∧ j = u
  · rw [c2.1, c2.2]
    simp [swapGraph_adj', hup, hpu, hvq, hqv, hnuq, hnuq', hnvp, hnvp', huv, huv.symm, huq,
      huq.symm, hvp, hvp.symm, hpq, hpq.symm, hup', hup'.symm, hvq', hvq'.symm]
  by_cases c3 : i = v ∧ j = p
  · rw [c3.1, c3.2]
    simp [swapGraph_adj', hup, hpu, hvq, hqv, hnuq, hnuq', hnvp, hnvp', huv, huv.symm, huq,
      huq.symm, hvp, hvp.symm, hpq, hpq.symm, hup', hup'.symm, hvq', hvq'.symm]
  by_cases c4 : i = p ∧ j = v
  · rw [c4.1, c4.2]
    simp [swapGraph_adj', hup, hpu, hvq, hqv, hnuq, hnuq', hnvp, hnvp', huv, huv.symm, huq,
      huq.symm, hvp, hvp.symm, hpq, hpq.symm, hup', hup'.symm, hvq', hvq'.symm]
  by_cases c5 : i = u ∧ j = p
  · rw [c5.1, c5.2]
    simp [swapGraph_adj', hup, hpu, hvq, hqv, hnuq, hnuq', hnvp, hnvp', huv, huv.symm, huq,
      huq.symm, hvp, hvp.symm, hpq, hpq.symm, hup', hup'.symm, hvq', hvq'.symm]
  by_cases c6 : i = p ∧ j = u
  · rw [c6.1, c6.2]
    simp [swapGraph_adj', hup, hpu, hvq, hqv, hnuq, hnuq', hnvp, hnvp', huv, huv.symm, huq,
      huq.symm, hvp, hvp.symm, hpq, hpq.symm, hup', hup'.symm, hvq', hvq'.symm]
  by_cases c7 : i = v ∧ j = q
  · rw [c7.1, c7.2]
    simp [swapGraph_adj', hup, hpu, hvq, hqv, hnuq, hnuq', hnvp, hnvp', huv, huv.symm, huq,
      huq.symm, hvp, hvp.symm, hpq, hpq.symm, hup', hup'.symm, hvq', hvq'.symm]
  by_cases c8 : i = q ∧ j = v
  · rw [c8.1, c8.2]
    simp [swapGraph_adj', hup, hpu, hvq, hqv, hnuq, hnuq', hnvp, hnvp', huv, huv.symm, huq,
      huq.symm, hvp, hvp.symm, hpq, hpq.symm, hup', hup'.symm, hvq', hvq'.symm]
  rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8]
  have hiff : (swapGraph G u p v q).Adj i j ↔ G.Adj i j := by
    constructor
    · intro h
      rcases swapGraph_adj'.mp h with ⟨_, ⟨hG, _⟩ | h1 | h1 | h1 | h1⟩
      · exact hG
      · exact absurd h1 c1
      · exact absurd h1 c2
      · exact absurd h1 c3
      · exact absurd h1 c4
    · intro hG
      exact swapGraph_adj'.mpr ⟨hG.ne, Or.inl ⟨hG, c5, c6, c7, c8⟩⟩
  by_cases hG : G.Adj i j
  · rw [if_pos (hiff.mpr hG), if_pos hG]; ring
  · rw [if_neg (fun h => hG (hiff.mp h)), if_neg hG]; ring

theorem swap_sum2 {G : SimpleGraph V} [DecidableRel G.Adj] {u p v q : V}
    [DecidableRel (swapGraph G u p v q).Adj] (hT : G.IsTree) (huv : u ≠ v)
    (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q) (hv : v ∉ side G u p)
    (f : V → V → ℝ) :
    ∑ i, ∑ j, (if (swapGraph G u p v q).Adj i j then f i j else 0)
      = ∑ i, ∑ j, (if G.Adj i j then f i j else 0)
        + f u q + f q u + f v p + f p v - f u p - f p u - f v q - f q v := by
  simp only [swap_pt hT huv hup hvq hu hv f, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    swap_pair_sum]

theorem swap_sum1 {G : SimpleGraph V} [DecidableRel G.Adj] {u p v q : V}
    [DecidableRel (swapGraph G u p v q).Adj] (hT : G.IsTree) (huv : u ≠ v)
    (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q) (hv : v ∉ side G u p)
    (g : V → ℝ) (a : V) :
    ∑ j, (if (swapGraph G u p v q).Adj a j then g j else 0)
      = ∑ j, (if G.Adj a j then g j else 0)
        + (if a = u then g q else 0) + (if a = q then g u else 0)
        + (if a = v then g p else 0) + (if a = p then g v else 0)
        - (if a = u then g p else 0) - (if a = p then g u else 0)
        - (if a = v then g q else 0) - (if a = q then g v else 0) := by
  have h : ∀ j, (if (swapGraph G u p v q).Adj a j then g j else 0)
      = (if G.Adj a j then g j else 0)
        + (if a = u ∧ j = q then g q else 0) + (if a = q ∧ j = u then g u else 0)
        + (if a = v ∧ j = p then g p else 0) + (if a = p ∧ j = v then g v else 0)
        - (if a = u ∧ j = p then g p else 0) - (if a = p ∧ j = u then g u else 0)
        - (if a = v ∧ j = q then g q else 0) - (if a = q ∧ j = v then g v else 0) :=
    fun j => swap_pt hT huv hup hvq hu hv (fun _ j => g j) a j
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, swap_pair_row]

/-- The swap preserves every degree. -/
theorem swapGraph_degree {G : SimpleGraph V} [DecidableRel G.Adj] {u p v q : V}
    [DecidableRel (swapGraph G u p v q).Adj] (hT : G.IsTree) (huv : u ≠ v)
    (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q) (hv : v ∉ side G u p) (a : V) :
    (swapGraph G u p v q).degree a = G.degree a := by
  have h1 := (swapGraph G u p v q).degree_eq_sum_if_adj (R := ℝ) a
  have h2 := G.degree_eq_sum_if_adj (R := ℝ) a
  have h3 := swap_sum1 hT huv hup hvq hu hv (fun _ => (1 : ℝ)) a
  have h4 : ((swapGraph G u p v q).degree a : ℝ) = (G.degree a : ℝ) := by
    rw [h1, h2, h3]; ring
  exact_mod_cast h4

theorem swap_nbr_sum (H : SimpleGraph V) [DecidableRel H.Adj] (g : V → ℝ) (a : V) :
    ∑ c ∈ H.neighborFinset a, g c = ∑ c, (if H.Adj a c then g c else 0) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext c
  simp

/-- He, equation (5): the change of the Laplacian form under the swap. -/
theorem swap_form {G : SimpleGraph V} [DecidableRel G.Adj] {u p v q : V}
    [DecidableRel (swapGraph G u p v q).Adj] (hT : G.IsTree) (huv : u ≠ v)
    (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q) (hv : v ∉ side G u p)
    (x : V → ℝ) :
    x ⬝ᵥ ((swapGraph G u p v q).lapMatrix ℝ *ᵥ x)
      = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) + 2 * (x u - x v) * (x p - x q) := by
  have h1 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ (swapGraph G u p v q) x
  rw [Matrix.toLinearMap₂'_apply'] at h1
  have h2 := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G x
  rw [Matrix.toLinearMap₂'_apply'] at h2
  have h3 := swap_sum2 hT huv hup hvq hu hv (fun i j => (x i - x j) ^ 2)
  rw [h1, h2, h3]
  ring

/-- A tree on at least two vertices has a positive eigenpair of its distance matrix. -/
theorem swap_tree_perron {G : SimpleGraph V} (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ (rho : ℝ) (x : V → ℝ), 0 < rho ∧ (∀ a, 0 < x a) ∧ dm G *ᵥ x = rho • x := by
  have hV : ∃ i j : V, i ≠ j := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_pair_ne V
  refine perron_exists (dm G) (fun i j => ?_) (fun i j => ?_) (fun i j hij => ?_) hV
  · show ((G.dist i j : ℕ) : ℝ) = ((G.dist j i : ℕ) : ℝ)
    rw [SimpleGraph.dist_comm]
  · show (0 : ℝ) ≤ ((G.dist i j : ℕ) : ℝ)
    exact Nat.cast_nonneg _
  · show (0 : ℝ) < ((G.dist i j : ℕ) : ℝ)
    exact Nat.cast_pos.mpr (hT.connected.pos_dist_of_ne hij)

/-- He, equation (6): at a positive eigenpair `(ρ, x)` of `D(G)`, a legal swap with
`x u ≤ x v` and `x q < x p` gives a tree with strictly smaller distance spectral radius.
The strict case `x u < x v` and the tie `x u = x v` are covered by one argument: the test
vector `x` has no smaller `Q'`-form, and it is not an eigenvector of `Q'` because the
`u`-entry of `(Q' - Q) x` is `-(x p - x q) / 2 ≠ 0`. -/
theorem swap_strict {G : SimpleGraph V} [DecidableRel G.Adj] {u p v q : V} (hT : G.IsTree)
    (huv : u ≠ v) (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q)
    (hv : v ∉ side G u p) (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ x = rho • x) (hpos : ∀ a, 0 < x a) (hxuv : x u ≤ x v) (hxpq : x q < x p)
    {r' : ℝ} (hr' : IsDistSpectralRadius (swapGraph G u p v q) r') : r' < rho := by
  classical
  obtain ⟨huq, hvp, hpq, hnuq, hnvp⟩ := swap_facts hT huv hup hvq hu hv
  have hup' : u ≠ p := hup.ne
  have hT' := swapGraph_isTree hT huv hup hvq hu hv
  obtain ⟨rho', x', hrho', hx'pos, hx'⟩ := swap_tree_perron hT' hn
  have hx'0 : x' ≠ 0 := by
    intro h
    have h1 := hx'pos u
    rw [h] at h1
    exact lt_irrefl (0 : ℝ) h1
  have hx0 : x ≠ 0 := by
    intro h
    have h1 := hpos u
    rw [h] at h1
    exact lt_irrefl (0 : ℝ) h1
  have hr'eq : r' = rho' :=
    IsGreatest.unique hr' (isDistSpectralRadius_of_pos (swapGraph G u p v q) hT' hn hrho' hx' hx'0)
  rw [hr'eq]
  have hc : 0 < x ⬝ᵥ x := dot_self_pos' hx0
  have htau : tau (swapGraph G u p v q) = tau G := by
    funext a
    simp only [tau]
    rw [swapGraph_degree hT huv hup hvq hu hv a]
  have hform := swap_form hT huv hup hvq hu hv x
  have hQ0 := gl_eig G hT hn hrho hx
  have hq : rho⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (gl (swapGraph G u p v q) *ᵥ x) := by
    have e1 : x ⬝ᵥ (gl G *ᵥ x) = rho⁻¹ * (x ⬝ᵥ x) := by
      rw [hQ0, dotProduct_smul, smul_eq_mul]
    have e2 := gl_bilin G x x
    have e3 := gl_bilin (swapGraph G u p v q) x x
    rw [htau, hform] at e3
    have hprod : (x u - x v) * (x p - x q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [← e1, e2, e3]
    nlinarith [hprod]
  obtain ⟨hle, heq⟩ :=
    test_vector (swapGraph G u p v q) hT' hn hrho hrho' hx' hx'0 hc hq le_rfl
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    obtain ⟨_, hQ⟩ := heq h
    have h5 : (gl (swapGraph G u p v q) *ᵥ x) u = (gl G *ᵥ x) u := by rw [hQ, hQ0]
    rw [gl_mulVec, gl_mulVec, htau] at h5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h5
    rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.lapMatrix_mulVec_apply,
      swapGraph_degree hT huv hup hvq hu hv u, swap_nbr_sum, swap_nbr_sum,
      swap_sum1 hT huv hup hvq hu hv x u] at h5
    rw [if_pos (rfl : u = u), if_neg huq, if_neg huv, if_neg hup', if_pos (rfl : u = u),
      if_neg hup', if_neg huv, if_neg huq] at h5
    linarith

end HeTree
