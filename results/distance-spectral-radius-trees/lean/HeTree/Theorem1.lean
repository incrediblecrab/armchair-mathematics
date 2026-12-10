import HeTree.Iso

/-! # Theorem 1 of He's preprint: assembly -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Theorem 1 (He, Section 3): assembly -/

namespace HeTree

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph isomorphisms of connected graphs preserve distances. -/
theorem iso_dist {G G' : SimpleGraph V} (hG : G.Connected) (hG' : G'.Connected) (φ : G ≃g G')
    (a b : V) : G'.dist (φ a) (φ b) = G.dist a b := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    have h1 : G'.dist (φ a) (φ b) ≤ (p.map φ.toHom).length :=
      SimpleGraph.dist_le (p.map φ.toHom)
    rw [SimpleGraph.Walk.length_map, hp] at h1
    exact h1
  · obtain ⟨p, hp⟩ := hG'.exists_walk_length_eq_dist (φ a) (φ b)
    have h1 : G.dist (φ.symm (φ a)) (φ.symm (φ b)) ≤ (p.map φ.symm.toHom).length :=
      SimpleGraph.dist_le (p.map φ.symm.toHom)
    rw [SimpleGraph.Walk.length_map, hp, φ.symm_apply_apply, φ.symm_apply_apply] at h1
    exact h1

theorem iso_isEigenvalue {G G' : SimpleGraph V} (hG : G.Connected) (hG' : G'.Connected)
    (φ : G ≃g G') {μ : ℝ} (h : IsEigenvalue (dm G) μ) : IsEigenvalue (dm G') μ := by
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
    have key : ∀ b, (G'.dist a (φ b) : ℝ) * w (φ.symm (φ b))
        = (G.dist (φ.symm a) b : ℝ) * w b := by
      intro b
      have e := iso_dist hG hG' φ (φ.symm a) b
      rw [φ.apply_symm_apply] at e
      rw [φ.symm_apply_apply, e]
    calc (dm G' *ᵥ fun a => w (φ.symm a)) a
        = ∑ b, (G'.dist a b : ℝ) * w (φ.symm b) := rfl
      _ = ∑ b, (G'.dist a (φ b) : ℝ) * w (φ.symm (φ b)) :=
          (Equiv.sum_comp φ.toEquiv (fun b => (G'.dist a b : ℝ) * w (φ.symm b))).symm
      _ = ∑ b, (G.dist (φ.symm a) b : ℝ) * w b := Finset.sum_congr rfl fun b _ => key b
      _ = (dm G *ᵥ w) (φ.symm a) := rfl
      _ = (μ • w) (φ.symm a) := h1
      _ = (μ • fun a => w (φ.symm a)) a := rfl

/-- The distance spectral radius is an isomorphism invariant. -/
theorem iso_specRadius {G G' : SimpleGraph V} (hG : G.Connected) (hG' : G'.Connected)
    (φ : G ≃g G') {r : ℝ} (h : IsDistSpectralRadius G r) : IsDistSpectralRadius G' r :=
  ⟨iso_isEigenvalue hG hG' φ h.1, fun _ hμ => h.2 (iso_isEigenvalue hG' hG φ.symm hμ)⟩

/-- `degree` (for any decidability instance) is the cardinality of the neighbour set. -/
theorem degree_eq_ncard (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

/-- A minimiser of the distance spectral radius among the `n`-vertex trees of maximum degree at
most `Δ` is isomorphic to the complete `Δ`-ary tree (He, proof of Theorem 1). -/
theorem minimiser_iso {n Δ : ℕ} (hn : 3 ≤ n) (hΔ : 2 ≤ Δ) (hΔn : Δ ≤ n - 1)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hdeg : ∀ v, (T.neighborSet v).ncard ≤ Δ)
    (rT : ℝ) (hrT : IsDistSpectralRadius T rT)
    (hmin : ∀ T' : SimpleGraph (Fin n), T'.IsTree → (∀ v, (T'.neighborSet v).ncard ≤ Δ) →
      ∀ r', IsDistSpectralRadius T' r' → rT ≤ r') :
    Nonempty (T ≃g completeTree n Δ) := by
  classical
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨rho, x, hrho, hpos, hx⟩ := tree_perron T hT hn2
  have hx0 : x ≠ 0 := fun h => by
    have h1 := hpos ⟨0, by omega⟩
    rw [h] at h1
    exact lt_irrefl _ h1
  have hrho_eq : rT = rho := specRadius_eq_of_pos T hT hn2 hrho hx hx0 hrT
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, hr⟩ := Finite.exists_min x
  have hparex : ∀ a : Fin n, ∃ c, a ≠ r → (T.Adj a c ∧ T.dist r a = T.dist r c + 1) := by
    intro a
    by_cases ha : a = r
    · exact ⟨r, fun h => absurd ha h⟩
    · obtain ⟨c, hc1, hc2⟩ := closer_exists hT ha
      refine ⟨c, fun _ => ⟨hc1, ?_⟩⟩
      have e1 : T.dist r a = T.dist a r := SimpleGraph.dist_comm
      have e2 : T.dist r c = T.dist c r := SimpleGraph.dist_comm
      omega
  choose par hpar using hparex
  have hdegT : ∀ v, T.degree v ≤ Δ := fun v => by
    have e := degree_eq_ncard T v
    rw [e]; exact hdeg v
  have F1 : ∀ v z, T.Adj v z → T.dist r z = T.dist r v + 1 → x v ≤ x z :=
    fun v z hvz hd => rooted_mono hT x (fun a => (hpos a).le) hrho hx r hr hvz hd
  have F2 : ∀ u v p q, u ≠ v → T.Adj u p → T.dist r p = T.dist r u + 1 → T.Adj v q →
      T.dist r q = T.dist r v + 1 → u ∉ side T v q → v ∉ side T u p → x u ≤ x v →
      x p ≤ x q := by
    intro u v p q huv hup _ hvq _ hu hv hxuv
    by_contra hc
    have hxpq : x q < x p := not_le.mp hc
    have hT' : (swapGraph T u p v q).IsTree := swapGraph_isTree hT huv hup hvq hu hv
    obtain ⟨r', _, hr'⟩ := exists_isDistSpectralRadius (swapGraph T u p v q) hT' hn2
    have h1 : r' < rho := swap_strict hT huv hup hvq hu hv hn2 hrho hx hpos hxuv hxpq hr'
    have hdeg' : ∀ a, ((swapGraph T u p v q).neighborSet a).ncard ≤ Δ := by
      intro a
      have e := degree_eq_ncard (swapGraph T u p v q) a
      rw [← e, swapGraph_degree hT huv hup hvq hu hv a]
      exact hdegT a
    have h2 := hmin _ hT' hdeg' r' hr'
    rw [hrho_eq] at h2
    linarith
  have F3 : ∀ u v z, T.Adj v z → T.dist r z = T.dist r v + 1 → u ∉ side T v z → u ≠ v →
      T.degree u < Δ → x v < x u := by
    intro u v z hvz hd hu huv hdu
    by_contra hc
    have hxuv : x u ≤ x v := not_lt.mp hc
    have hz : z ∈ side T v z := z_mem_side hvz
    have huz' : u ≠ z := fun h => by subst h; exact hu hz
    have huz : ¬ T.Adj u z := fun h => huv (cross_edge hT hvz h.symm hz hu).2
    have hM := branch_ge hT x (fun a => (hpos a).le) hrho hx r hr hvz hd
    have hT' : (moveGraph T v z u).IsTree := moveGraph_isTree hT hvz hu huv
    obtain ⟨r', _, hr'⟩ := exists_isDistSpectralRadius (moveGraph T v z u) hT' hn2
    have h1 : r' < rho := move_strict hT hn2 hrho hx hpos hvz hu huv hxuv hM hr'
    have hdeg' : ∀ a, ((moveGraph T v z u).neighborSet a).ncard ≤ Δ := by
      intro a
      have e := degree_eq_ncard (moveGraph T v z u) a
      rw [← e]
      have h := moveGraph_degree hvz huz huv huz' a
      have h3 : ((moveGraph T v z u).degree a : ℝ) ≤ (Δ : ℝ) := by
        rw [h]
        by_cases hau : a = u
        · rw [hau, if_pos (rfl : u = u), if_neg huv]
          have h6 : T.degree u + 1 ≤ Δ := hdu
          have h7 : (T.degree u : ℝ) + 1 ≤ (Δ : ℝ) := by exact_mod_cast h6
          linarith
        · rw [if_neg hau]
          have h4 : (T.degree a : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdegT a
          have h5 : (0 : ℝ) ≤ (if a = v then (1 : ℝ) else 0) := by
            by_cases hav : a = v
            · simp only [if_pos hav]; norm_num
            · simp only [if_neg hav, le_refl]
          linarith
      exact_mod_cast h3
    have h2 := hmin _ hT' hdeg' r' hr'
    rw [hrho_eq] at h2
    linarith
  obtain ⟨pos, hinj, hlt, h0, hdepth, hmono, hxm⟩ := bfs_order T hT x r par hpar F1 F2
  exact iso_of_order hn hΔ hΔn T hT hdegT x r par hpar pos hinj hlt h0 hdepth hmono hxm F3

/-- The `n`-vertex trees of maximum degree at most `Δ` (degree = cardinality of the neighbour set). -/
abbrev CapClass (n Δ : ℕ) : Type :=
  {T : SimpleGraph (Fin n) // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard ≤ Δ}

/-- **Theorem 1 of Zixuan He, "Greedy breadth-first trees minimise distance spectral radii"**
(Zenodo, doi:10.5281/zenodo.24871086), settling Stevanović–Ilić Conjecture 4.2.
For `n ≥ 3` and `2 ≤ Δ ≤ n - 1`: the complete `Δ`-ary tree is a tree on `n` vertices with all
degrees at most `Δ` and some degree equal to `Δ`; among all `n`-vertex trees with maximum degree
at most `Δ` it minimises the distance spectral radius (the largest eigenvalue of the distance
matrix); and every tree of the class with the same distance spectral radius is isomorphic
to it. -/
theorem he_theorem1 (n Δ : ℕ) (hn : 3 ≤ n) (hΔ : 2 ≤ Δ) (hΔn : Δ ≤ n - 1) :
    (completeTree n Δ).IsTree ∧ (∀ v, ((completeTree n Δ).neighborSet v).ncard ≤ Δ) ∧
    (∃ v, ((completeTree n Δ).neighborSet v).ncard = Δ) ∧
    ∀ T : SimpleGraph (Fin n), T.IsTree → (∀ v, (T.neighborSet v).ncard ≤ Δ) →
      ∀ r r₀ : ℝ, IsDistSpectralRadius T r → IsDistSpectralRadius (completeTree n Δ) r₀ →
        r₀ ≤ r ∧ (r = r₀ → Nonempty (T ≃g completeTree n Δ)) := by
  classical
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hC : (completeTree n Δ).IsTree := completeTree_isTree (by omega) hΔ
  have hCdeg : ∀ v, ((completeTree n Δ).neighborSet v).ncard ≤ Δ := fun v => by
    have e := degree_eq_ncard (completeTree n Δ) v
    rw [← e]; exact completeTree_degree_le hΔ v
  refine ⟨hC, hCdeg, ⟨⟨0, by omega⟩, ?_⟩, ?_⟩
  · have e := degree_eq_ncard (completeTree n Δ) ⟨0, by omega⟩
    rw [← e]; exact completeTree_degree_root hn hΔ hΔn
  have hCne : Nonempty (CapClass n Δ) := ⟨⟨completeTree n Δ, hC, hCdeg⟩⟩
  have hex : ∀ T : CapClass n Δ, ∃ r : ℝ, IsDistSpectralRadius T.1 r := fun T => by
    obtain ⟨r, _, hr⟩ := exists_isDistSpectralRadius T.1 T.2.1 hn2
    exact ⟨r, hr⟩
  choose f hf using hex
  obtain ⟨Tm, hTm⟩ := Finite.exists_min f
  have key : ∀ T : CapClass n Δ, (∀ T' : CapClass n Δ, f T ≤ f T') →
      Nonempty (T.1 ≃g completeTree n Δ) := by
    intro T hTmin
    refine minimiser_iso hn hΔ hΔn T.1 T.2.1 T.2.2 (f T) (hf T) ?_
    intro T' hT' hdeg' r' hr'
    have h1 := hTmin ⟨T', hT', hdeg'⟩
    have h2 : r' = f ⟨T', hT', hdeg'⟩ := hr'.unique (hf ⟨T', hT', hdeg'⟩)
    rw [h2]; exact h1
  obtain ⟨φ⟩ := key Tm hTm
  have hr0 : IsDistSpectralRadius (completeTree n Δ) (f Tm) :=
    iso_specRadius Tm.2.1.connected hC.connected φ (hf Tm)
  intro T hT hdeg r r₀ hr hr₀
  have e0 : r₀ = f Tm := hr₀.unique hr0
  have e1 : r = f ⟨T, hT, hdeg⟩ := hr.unique (hf ⟨T, hT, hdeg⟩)
  refine ⟨by rw [e0, e1]; exact hTm _, fun heq => ?_⟩
  exact key ⟨T, hT, hdeg⟩ (fun T' => by rw [← e1, heq, e0]; exact hTm T')

/-- The distance spectral radius as a real number: the supremum of the eigenvalues of the
distance matrix (for a tree on at least two vertices it is attained, `specRadius_spec`). -/
noncomputable def specRadius (G : SimpleGraph V) : ℝ := sSup {μ : ℝ | IsEigenvalue (dm G) μ}

theorem specRadius_spec (G : SimpleGraph V) (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    IsDistSpectralRadius G (specRadius G) := by
  obtain ⟨r, _, hr⟩ := exists_isDistSpectralRadius G hT hn
  have h : specRadius G = r := hr.csSup_eq
  rw [h]; exact hr

/-- Theorem 1 in terms of the number `ρ(D(T)) = specRadius T`. -/
theorem he_theorem1' (n Δ : ℕ) (hn : 3 ≤ n) (hΔ : 2 ≤ Δ) (hΔn : Δ ≤ n - 1)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hdeg : ∀ v, (T.neighborSet v).ncard ≤ Δ) :
    specRadius (completeTree n Δ) ≤ specRadius T ∧
      (specRadius T = specRadius (completeTree n Δ) → Nonempty (T ≃g completeTree n Δ)) := by
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨hC, _, _, h⟩ := he_theorem1 n Δ hn hΔ hΔn
  exact h T hT hdeg _ _ (specRadius_spec T hT hn2) (specRadius_spec _ hC hn2)

end HeTree
