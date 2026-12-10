import SubflagHirsch.Question94

/-!
# Checks of the definitions (not part of the proof)

* The Question 9.3 witness `NormalHirsch.Δ₀` of the sibling folder (Holmes's 7-vertex complex) is
  not subflag: 013 is a clique of its graph and not a face (`Δ₀_not_subflag`).
* The complex `ΔT` with facets 014, 012, 015, 025, 125, 256, 236 (found by run f006-r1) is a pure
  normal subflag complex with d = 3 on 7 vertices, it is not flag (0125 is a clique and not a
  face, `ΔT_not_flag`; `ΔT_not_isFlag` with the flag definition of `NormalHirsch.Question93`), and
  diam(ΔT) = 4 = n − d. So the hypotheses of `question94` are satisfiable by a non-flag complex
  and the bound cannot be lowered by one (`bound_sharp`).
* `question94_iff`: the statement `Question94` with every definition unfolded down to Mathlib's
  `SimpleGraph.induce`, `Connected` and `diam` (only the dual graph is left folded, and
  `dualGraph_adj` spells out its adjacency). Both hold by `Iff.rfl`.
-/

namespace SubflagHirsch

open NormalHirsch

instance {N : ℕ} (Δ : Finset (Finset (Fin N))) (d : ℕ) : Decidable (IsSubflag Δ d) :=
  inferInstanceAs (Decidable (∀ σ : Finset (Fin N), σ ⊆ vertices Δ →
    (∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → ({u, v} : Finset (Fin N)) ∈ Δ) → σ.card ≤ d → σ ∈ Δ))

/-- The Question 9.3 witness of `NormalHirsch.Question93` (facets 012, 123, 034, 025, 145, 345,
036, 136, 056, 156) is not subflag. -/
theorem Δ₀_not_subflag : ¬ IsSubflag NormalHirsch.Δ₀ 3 := by decide +kernel

/-- The seven facets 014, 012, 015, 025, 125, 256, 236. -/
def tightFacets : Finset (Finset (Fin 7)) :=
  {{0, 1, 4}, {0, 1, 2}, {0, 1, 5}, {0, 2, 5}, {1, 2, 5}, {2, 5, 6}, {2, 3, 6}}

def ΔT : Finset (Finset (Fin 7)) := tightFacets.biUnion Finset.powerset

theorem ΔT_complex : IsComplex ΔT := ⟨⟨∅, by decide +kernel⟩, by decide +kernel⟩

theorem ΔT_facets : facets ΔT = tightFacets := by decide +kernel

theorem ΔT_pure : IsPure ΔT 3 := by
  unfold IsPure
  rw [ΔT_facets]
  decide +kernel

theorem ΔT_vertices : (vertices ΔT).card = 7 := by decide +kernel

theorem ΔT_subflag : IsSubflag ΔT 3 := by decide +kernel

/-- `ΔT` is not flag: 0125 is a clique of its graph and not a face. -/
theorem ΔT_not_flag : ({0, 1, 2, 5} : Finset (Fin 7)) ∉ ΔT ∧
    ∀ u ∈ ({0, 1, 2, 5} : Finset (Fin 7)), ∀ v ∈ ({0, 1, 2, 5} : Finset (Fin 7)), u ≠ v →
      ({u, v} : Finset (Fin 7)) ∈ ΔT := by
  decide +kernel

def facetsWithT (σ : Finset (Fin 7)) : Finset (Finset (Fin 7)) :=
  tightFacets.filter (fun F => σ ⊆ F)

def growT (s R : Finset (Finset (Fin 7))) : Finset (Finset (Fin 7)) :=
  R ∪ s.filter (fun y => ∃ x ∈ R, x ≠ y ∧ (x ∩ y).card = 2)

theorem mem_facetsT_iff (F : Finset (Fin 7)) : F ∈ facets ΔT ↔ F ∈ tightFacets := by
  rw [ΔT_facets]

theorem growT_reach (σ F₀ : Finset (Fin 7)) (h₀ : F₀ ∈ facets ΔT) (hσ₀ : σ ⊆ F₀) :
    ∀ k : ℕ, ∀ y ∈ (growT (facetsWithT σ))^[k] {F₀}, ∃ (hy : y ∈ facets ΔT) (hσ : σ ⊆ y),
      ((dualGraph ΔT 3).induce {F : {F // F ∈ facets ΔT} | σ ⊆ F.1}).Reachable
        ⟨⟨F₀, h₀⟩, hσ₀⟩ ⟨⟨y, hy⟩, hσ⟩ := by
  intro k
  induction k with
  | zero =>
    intro y hy
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hy
    subst hy
    exact ⟨h₀, hσ₀, SimpleGraph.Reachable.refl _⟩
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply'] at hy
    unfold growT at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact ih y hy
    · obtain ⟨hys, x, hx, hne, hxy⟩ := Finset.mem_filter.mp hy
      obtain ⟨hxf, hxσ, hr⟩ := ih x hx
      have hys' := Finset.mem_filter.mp hys
      have hyf : y ∈ facets ΔT := (mem_facetsT_iff y).mpr hys'.1
      refine ⟨hyf, hys'.2, hr.trans ?_⟩
      apply SimpleGraph.Adj.reachable
      show (dualGraph ΔT 3).Adj ⟨x, hxf⟩ ⟨y, hyf⟩
      exact ⟨fun h => hne (congrArg Subtype.val h), hxy⟩

theorem ΔT_bfs : ∀ σ ∈ ΔT, ∃ F ∈ facetsWithT σ,
    facetsWithT σ ⊆ (growT (facetsWithT σ))^[7] {F} := by
  decide +kernel

theorem ΔT_normal : IsNormal ΔT 3 := by
  intro σ hσ
  obtain ⟨F, hF, hk⟩ := ΔT_bfs σ hσ
  have hF' := Finset.mem_filter.mp hF
  have hFf : F ∈ facets ΔT := (mem_facetsT_iff F).mpr hF'.1
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨F, hFf⟩, hF'.2⟩, fun ⟨⟨y, hy⟩, hσy⟩ => ?_⟩
  have hyw : y ∈ facetsWithT σ := Finset.mem_filter.mpr ⟨(mem_facetsT_iff y).mp hy, hσy⟩
  obtain ⟨_, _, hr⟩ := growT_reach σ F hFf hF'.2 7 y (hk hyw)
  exact hr

/-- Breadth-first levels from 014: 014 ↦ 0, 012, 015 ↦ 1, 025, 125 ↦ 2, 256 ↦ 3, 236 ↦ 4. -/
def levelT (F : Finset (Fin 7)) : ℕ :=
  if F = {0, 1, 2} ∨ F = {0, 1, 5} then 1
  else if F = {0, 2, 5} ∨ F = {1, 2, 5} then 2
  else if F = {2, 5, 6} then 3
  else if F = {2, 3, 6} then 4
  else 0

theorem levelT_adj_facets : ∀ F ∈ tightFacets, ∀ G ∈ tightFacets, F ≠ G →
    (F ∩ G).card = 2 → levelT G ≤ levelT F + 1 := by
  decide +kernel

theorem levelT_walk {F G : {F // F ∈ facets ΔT}} (p : (dualGraph ΔT 3).Walk F G) :
    levelT G.1 ≤ levelT F.1 + p.length := by
  induction p with
  | nil => simp
  | @cons F H G h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h1 := levelT_adj_facets F.1 ((mem_facetsT_iff _).mp F.2) H.1 ((mem_facetsT_iff _).mp H.2)
      (fun e => h.1 (Subtype.ext e)) h.2
    omega

/-- diam(ΔT) = 4 = n − d: the lower bound by the level function, the upper bound by
`question94`. -/
theorem ΔT_diam : diam ΔT 3 = 4 := by
  have hF : ({0, 1, 4} : Finset (Fin 7)) ∈ facets ΔT := by rw [ΔT_facets]; decide +kernel
  have hG : ({2, 3, 6} : Finset (Fin 7)) ∈ facets ΔT := by rw [ΔT_facets]; decide +kernel
  obtain ⟨p, hp⟩ := hirsch_walk 7 3 ΔT ΔT_complex ΔT_pure ΔT_normal ΔT_subflag ⟨_, hF⟩ ⟨_, hG⟩
  have hup := question94 7 3 ΔT ΔT_complex ΔT_pure ΔT_normal ΔT_subflag
  rw [ΔT_vertices] at hup
  have hadd := hirsch_diam_add 7 3 ΔT ΔT_complex ΔT_pure ΔT_normal ΔT_subflag
  -- every walk from 014 to 236 has length at least 4, and some walk has length dist ≤ diam
  have hlow : 4 ≤ diam ΔT 3 := by
    have : Nonempty {F // F ∈ facets ΔT} := ⟨⟨_, hF⟩⟩
    have hconn : (dualGraph ΔT 3).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      exact ⟨⟨_, hF⟩, fun w =>
        (hirsch_walk 7 3 ΔT ΔT_complex ΔT_pure ΔT_normal ΔT_subflag ⟨_, hF⟩ w).choose.reachable⟩
    obtain ⟨q, hq⟩ := (hconn.preconnected ⟨_, hF⟩ ⟨_, hG⟩).exists_walk_length_eq_dist
    have hl := levelT_walk q
    have h0 : levelT ({0, 1, 4} : Finset (Fin 7)) = 0 := by decide +kernel
    have h4 : levelT ({2, 3, 6} : Finset (Fin 7)) = 4 := by decide +kernel
    simp only [h0, h4] at hl
    have hd : (dualGraph ΔT 3).dist ⟨_, hF⟩ ⟨_, hG⟩ ≤ (dualGraph ΔT 3).diam :=
      SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
    unfold diam
    omega
  omega

/-- The bound of Question 9.4 cannot be lowered by one. -/
theorem bound_sharp : ¬ (∀ (N d : ℕ) (Δ : Finset (Finset (Fin N))), IsComplex Δ → IsPure Δ d →
    IsNormal Δ d → IsSubflag Δ d → diam Δ d + 1 ≤ (vertices Δ).card - d) := by
  intro h
  have h1 := h 7 3 ΔT ΔT_complex ΔT_pure ΔT_normal ΔT_subflag
  rw [ΔT_vertices] at h1
  have h2 := ΔT_diam
  omega


/-- `ΔT` is not flag in the sense of `NormalHirsch.IsFlag`: it has a minimal nonface with more
than two elements. -/
theorem ΔT_not_isFlag : ¬ IsFlag ΔT := by decide +kernel

/-- `Question94` with the definitions unfolded (by `Iff.rfl`). -/
theorem question94_iff : Question94 ↔ ∀ (N d : ℕ) (Δ : Finset (Finset (Fin N))),
    (Δ.Nonempty ∧ ∀ σ ∈ Δ, ∀ τ ∈ σ.powerset, τ ∈ Δ) →
    (∀ F ∈ Δ.filter (fun σ => ∀ τ ∈ Δ, σ ⊆ τ → τ = σ), F.card = d) →
    (∀ σ ∈ Δ, ((dualGraph Δ d).induce {F | σ ⊆ F.1}).Connected) →
    (∀ σ : Finset (Fin N), σ ⊆ Δ.biUnion id →
      (∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → ({u, v} : Finset (Fin N)) ∈ Δ) → σ.card ≤ d → σ ∈ Δ) →
    (dualGraph Δ d).diam ≤ (Δ.biUnion id).card - d := Iff.rfl

/-- Adjacency in the dual graph: distinct facets sharing exactly d − 1 vertices (by `Iff.rfl`). -/
theorem dualGraph_adj {N : ℕ} (Δ : Finset (Finset (Fin N))) (d : ℕ)
    (F G : {F // F ∈ facets Δ}) :
    (dualGraph Δ d).Adj F G ↔ (F ≠ G ∧ (F.1 ∩ G.1).card = d - 1) := Iff.rfl

end SubflagHirsch
