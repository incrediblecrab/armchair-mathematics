import HeTree.Theorem1

/-!
# Statement review

Written by the independent referee who checked the formal statement of `HeTree.he_theorem1`
against the rendered pages of He's preprint and of arXiv:2610.34114v1.

* `fig1`: the parent formula `(j - 2) / (Δ - 1)` of `HeTree.completeTree`, evaluated in Lean's own
  natural-number arithmetic at `n = 19`, `Δ = 3`, the complete 3-ary tree of order 19 drawn in
  Figure 1 of arXiv:2610.34114v1. Entry `j` is the parent of vertex `j` for `1 ≤ j ≤ 18`; entry 0
  is the formula evaluated at the root, which has no parent, and is not used.
* `isEigenvalue_iff`: `HeTree.IsEigenvalue` is Mathlib's `Module.End.HasEigenvalue` of the matrix
  as a linear map.
* `he_theorem1_anyV`: `HeTree.he_theorem1'` transported from trees on `Fin n` to trees on an
  arbitrary finite vertex type `V` with `n = |V|`.
-/

open Finset Matrix

namespace HeTree.Referee

/-- The parent formula at Figure 1 of arXiv:2610.34114v1 (`n = 19`, `Δ = 3`). -/
theorem fig1 :
    (List.range 19).map (fun j => (j - 2) / (3 - 1))
      = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8] := by decide

/-- `IsEigenvalue` is Mathlib's `Module.End.HasEigenvalue` of the matrix as a linear map. -/
theorem isEigenvalue_iff {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (μ : ℝ) :
    HeTree.IsEigenvalue A μ ↔ Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  constructor
  · rintro ⟨v, hv0, hv⟩
    have h1 : Matrix.toLin' A v = μ • v := by rw [Matrix.toLin'_apply]; exact hv
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h1, hv0⟩
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h1 : Matrix.toLin' A v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
    rw [Matrix.toLin'_apply] at h1
    exact ⟨v, hv.2, h1⟩

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem iso_dist2 {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (φ : G ≃g H) (a b : V) : H.dist (φ a) (φ b) = G.dist a b := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    have h1 : H.dist (φ a) (φ b) ≤ (p.map φ.toHom).length :=
      SimpleGraph.dist_le (p.map φ.toHom)
    rw [SimpleGraph.Walk.length_map, hp] at h1
    exact h1
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (φ a) (φ b)
    have h1 : G.dist (φ.symm (φ a)) (φ.symm (φ b)) ≤ (p.map φ.symm.toHom).length :=
      SimpleGraph.dist_le (p.map φ.symm.toHom)
    rw [SimpleGraph.Walk.length_map, hp, φ.symm_apply_apply, φ.symm_apply_apply] at h1
    exact h1

theorem iso_isEigenvalue2 {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) (φ : G ≃g H) {μ : ℝ} (h : IsEigenvalue (dm G) μ) :
    IsEigenvalue (dm H) μ := by
  obtain ⟨w, hw0, hw⟩ := h
  refine ⟨fun a => w (φ.symm a), ?_, ?_⟩
  · intro h0
    apply hw0
    funext a
    have h1 : w (φ.symm (φ a)) = 0 := congrFun h0 (φ a)
    rw [φ.symm_apply_apply] at h1
    exact h1
  · funext a
    have h1 : (dm G *ᵥ w) (φ.symm a) = (μ • w) (φ.symm a) := congrFun hw (φ.symm a)
    have key : ∀ b, (H.dist a (φ b) : ℝ) * w (φ.symm (φ b))
        = (G.dist (φ.symm a) b : ℝ) * w b := by
      intro b
      have e := iso_dist2 hG hH φ (φ.symm a) b
      rw [φ.apply_symm_apply] at e
      rw [φ.symm_apply_apply, e]
    calc (dm H *ᵥ fun a => w (φ.symm a)) a
        = ∑ b, (H.dist a b : ℝ) * w (φ.symm b) := rfl
      _ = ∑ b, (H.dist a (φ b) : ℝ) * w (φ.symm (φ b)) :=
          (Equiv.sum_comp φ.toEquiv (fun b => (H.dist a b : ℝ) * w (φ.symm b))).symm
      _ = ∑ b, (G.dist (φ.symm a) b : ℝ) * w b := Finset.sum_congr rfl fun b _ => key b
      _ = (dm G *ᵥ w) (φ.symm a) := rfl
      _ = (μ • w) (φ.symm a) := h1
      _ = (μ • fun a => w (φ.symm a)) a := rfl

theorem iso_specRadius2 {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hH : H.Connected) (φ : G ≃g H) : specRadius H = specRadius G := by
  have hset : {μ : ℝ | IsEigenvalue (dm H) μ} = {μ : ℝ | IsEigenvalue (dm G) μ} := by
    ext μ
    exact ⟨fun h => iso_isEigenvalue2 hH hG φ.symm h, fun h => iso_isEigenvalue2 hG hH φ h⟩
  show sSup {μ : ℝ | IsEigenvalue (dm H) μ} = sSup {μ : ℝ | IsEigenvalue (dm G) μ}
  rw [hset]

theorem iso_ncard_neighborSet {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (u : V) :
    (H.neighborSet (φ u)).ncard = (G.neighborSet u).ncard := by
  first
    | exact (Set.ncard_congr (fun a _ => φ a) (fun a ha => φ.map_adj_iff.mpr ha)
        (fun a b _ _ h => φ.injective h)
        (fun b hb => ⟨φ.symm b, φ.map_adj_iff.mp (by rw [φ.apply_symm_apply]; exact hb),
          φ.apply_symm_apply b⟩)).symm
    | (rw [← Set.Nat.card_coe_set_eq, ← Set.Nat.card_coe_set_eq]
       exact (Nat.card_congr (φ.mapNeighborSet u)).symm)

theorem iso_isTree {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (hG : G.IsTree) :
    H.IsTree := by
  first
    | exact (SimpleGraph.Iso.isTree_iff φ).mp hG
    | exact ⟨(SimpleGraph.Iso.connected_iff φ).mp hG.1, (SimpleGraph.Iso.isAcyclic_iff φ).mp hG.2⟩
    | (rw [SimpleGraph.isTree_iff_connected_and_card] at hG ⊢
       refine ⟨(SimpleGraph.Iso.connected_iff φ).mp hG.1, ?_⟩
       rw [← Nat.card_congr φ.mapEdgeSet, ← Nat.card_congr φ.toEquiv]
       exact hG.2)

/-- He's Theorem 1 for a tree on any finite vertex type `V` with `n = |V|` vertices. -/
theorem he_theorem1_anyV (Δ : ℕ) (hn : 3 ≤ Fintype.card V) (hΔ : 2 ≤ Δ)
    (hΔn : Δ ≤ Fintype.card V - 1) (G : SimpleGraph V) (hG : G.IsTree)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ Δ) :
    specRadius (completeTree (Fintype.card V) Δ) ≤ specRadius G ∧
      (specRadius G = specRadius (completeTree (Fintype.card V) Δ) →
        Nonempty (G ≃g completeTree (Fintype.card V) Δ)) := by
  obtain ⟨T, ⟨φ⟩⟩ : ∃ T : SimpleGraph (Fin (Fintype.card V)), Nonempty (G ≃g T) :=
    ⟨G.map (Fintype.equivFin V).toEmbedding, ⟨SimpleGraph.Iso.map (Fintype.equivFin V) G⟩⟩
  have hT : T.IsTree := iso_isTree φ hG
  have hdegT : ∀ v, (T.neighborSet v).ncard ≤ Δ := by
    intro v
    have h1 := iso_ncard_neighborSet φ (φ.symm v)
    rw [φ.apply_symm_apply] at h1
    rw [h1]
    exact hdeg _
  have hs : specRadius T = specRadius G := iso_specRadius2 hG.connected hT.connected φ
  obtain ⟨h1, h2⟩ := he_theorem1' (Fintype.card V) Δ hn hΔ hΔn T hT hdegT
  rw [hs] at h1 h2
  exact ⟨h1, fun h => (h2 h).elim fun ψ => ⟨RelIso.trans φ ψ⟩⟩

end HeTree.Referee
