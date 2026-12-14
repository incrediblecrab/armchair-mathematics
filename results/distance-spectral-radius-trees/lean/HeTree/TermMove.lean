import HeTree.Theorem2
import HeTree.Terminal

/-! # The terminal ordering and exchange (He, Section 6), used by Theorem 3 -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false
/-! ## The terminal ordering and exchange (He, Section 6) — new -/

namespace HeTree

open Finset Matrix

section TermGen

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `side_mass_le` with separate weights `w` and potential `D w = ρ x` (He, Section 2.2, with the
leaf weights of Section 6). -/
theorem side_mass_le_t {G : SimpleGraph V} (hT : G.IsTree) (x w : V → ℝ) (hw : ∀ a, 0 ≤ w a)
    {rho : ℝ} (hrho : 0 < rho) (hE : dm G *ᵥ w = rho • x) (r : V) (hr : ∀ a, x r ≤ x a) :
    ∀ n : ℕ, ∀ v z, G.Adj v z → G.dist r z = G.dist r v + 1 → G.dist r v = n →
      2 * ∑ a ∈ side G v z, w a ≤ ∑ a, w a := by
  have hE' : ∀ a, (dm G *ᵥ w) a = rho * x a := by
    intro a
    have h := congrFun hE a
    rw [Pi.smul_apply, smul_eq_mul] at h
    exact h
  intro n
  induction n with
  | zero =>
    intro v z hvz hd hn
    have hv : r = v := hT.connected.dist_eq_zero_iff.mp hn
    have hp := potential_step hT hvz w
    rw [hE' z, hE' v] at hp
    have h1 : x v ≤ x z := by
      rw [← hv]
      exact hr z
    have h2 : rho * x v ≤ rho * x z := mul_le_mul_of_nonneg_left h1 hrho.le
    linarith
  | succ n ih =>
    intro v z hvz hd hn
    have hvr : v ≠ r := by
      intro h
      rw [h, SimpleGraph.dist_self] at hn
      omega
    obtain ⟨p, hp, hpd⟩ := closer_exists hT hvr
    have e1 : G.dist v r = G.dist r v := SimpleGraph.dist_comm
    have e2 : G.dist p r = G.dist r p := SimpleGraph.dist_comm
    have ihp := ih p v hp.symm (by omega) (by omega)
    have hsub : side G v z ⊆ side G p v := by
      intro a ha
      rw [mem_side] at ha ⊢
      have hza := adj_dist hT hvz a
      have hpa := adj_dist hT hp a
      rcases hpa with hpa | hpa
      · exfalso
        have hpz : p = z := closer_unique hT hp hvz (b := a) (by omega) (by omega)
        rw [hpz] at e2 hpd
        have e3 : G.dist z r = G.dist r z := SimpleGraph.dist_comm
        omega
      · omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hw a)
    linarith

theorem rooted_mono_t {G : SimpleGraph V} (hT : G.IsTree) (x w : V → ℝ) (hw : ∀ a, 0 ≤ w a)
    {rho : ℝ} (hrho : 0 < rho) (hE : dm G *ᵥ w = rho • x) (r : V) (hr : ∀ a, x r ≤ x a) {v z : V}
    (hvz : G.Adj v z) (hd : G.dist r z = G.dist r v + 1) : x v ≤ x z := by
  have hE' : ∀ a, (dm G *ᵥ w) a = rho * x a := by
    intro a
    have h := congrFun hE a
    rw [Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hm := side_mass_le_t hT x w hw hrho hE r hr _ v z hvz hd rfl
  have hp := potential_step hT hvz w
  rw [hE' z, hE' v] at hp
  have h2 : rho * x v ≤ rho * x z := by linarith
  exact le_of_mul_le_mul_left h2 hrho

/-- Within the descendant branch at a child `z`, every coordinate is at least `x z`. -/
theorem branch_ge_t {G : SimpleGraph V} (hT : G.IsTree) (x w : V → ℝ) (hw : ∀ a, 0 ≤ w a)
    {rho : ℝ} (hrho : 0 < rho) (hE : dm G *ᵥ w = rho • x) (r : V) (hr : ∀ a, x r ≤ x a) {v z : V}
    (hvz : G.Adj v z) (hd : G.dist r z = G.dist r v + 1) : ∀ a ∈ side G v z, x z ≤ x a := by
  have hrs : r ∉ side G v z := by
    rw [mem_side]
    have e1 : G.dist z r = G.dist r z := SimpleGraph.dist_comm
    have e2 : G.dist v r = G.dist r v := SimpleGraph.dist_comm
    omega
  have key : ∀ n : ℕ, ∀ a, a ∈ side G v z → G.dist z a = n → x z ≤ x a := by
    intro n
    induction n with
    | zero =>
      intro a ha hn
      have hza : z = a := hT.connected.dist_eq_zero_iff.mp hn
      exact le_of_eq (congrArg x hza)
    | succ n ih =>
      intro a ha hn
      have haz : a ≠ z := by
        intro h
        rw [h, SimpleGraph.dist_self] at hn
        omega
      obtain ⟨c, hc, hcd⟩ := closer_exists hT haz
      have e1 : G.dist a z = G.dist z a := SimpleGraph.dist_comm
      have e2 : G.dist c z = G.dist z c := SimpleGraph.dist_comm
      have hcs : c ∈ side G v z := by
        by_contra hcs
        exact haz (cross_edge hT hvz hc ha hcs).1
      have ihc := ih c hcs (by omega)
      have d1 := dist_through hT hvz hrs ha
      have d2 := dist_through hT hvz hrs hcs
      have hca := rooted_mono_t hT x w hw hrho hE r hr hc.symm (by omega)
      linarith
  intro a ha
  exact key _ a ha rfl

/-- Every branch contains a leaf (from He's equation (1): `Σ_B τ = 1` while `τ ≤ 0` off the
leaves). -/
theorem leaf_in_side {G : SimpleGraph V} (hT : G.IsTree)
    (hdeg : ∀ a, 1 ≤ (G.neighborSet a).ncard) {v z : V} (hvz : G.Adj v z) :
    ∃ l ∈ side G v z, l ∈ leaves G := by
  classical
  by_contra hcon
  push_neg at hcon
  have h1 := branch_tau hT hvz
  have h2 : ∑ a ∈ side G v z, tau G a ≤ 0 := Finset.sum_nonpos fun a ha => by
    have h3 := hcon a ha
    have h4 := hdeg a
    have h5 : (G.neighborSet a).ncard ≠ 1 := fun h =>
      h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
    have h6 : 2 ≤ (G.neighborSet a).ncard := by omega
    have h7 : (2 : ℝ) ≤ (G.degree a : ℝ) := by
      rw [degree_eq_ncard]
      exact_mod_cast h6
    simp only [tau]
    linarith
  linarith

theorem lnorm_pos_of {G : SimpleGraph V} {x : V → ℝ} (hpos : ∀ a, 0 < x a)
    (hx0 : lw G x ≠ 0) : 0 < x ⬝ᵥ lw G x := by
  have hnn : ∀ a, 0 ≤ x a * lw G x a := fun a => by
    simp only [lw]
    split_ifs
    · exact (mul_pos (hpos a) (hpos a)).le
    · rw [mul_zero]
  obtain ⟨a, ha⟩ : ∃ a, lw G x a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext h)
  have hal : a ∈ leaves G := by
    by_contra hal
    exact ha (by simp only [lw, if_neg hal])
  have h1 : x a * lw G x a ≤ x ⬝ᵥ lw G x :=
    Finset.single_le_sum (f := fun b => x b * lw G x b) (fun b _ => hnn b) (Finset.mem_univ a)
  have h2 : 0 < x a * lw G x a := by
    simp only [lw, if_pos hal]
    exact mul_pos (hpos a) (hpos a)
  linarith

theorem lw_nonneg_of {G : SimpleGraph V} {x : V → ℝ} (hpos : ∀ a, 0 < x a) (a : V) :
    0 ≤ lw G x a := by
  simp only [lw]
  split_ifs
  · exact (hpos a).le
  · exact le_refl _

end TermGen

section TermMove

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **He, Section 6, the terminal child swap (6)**: a legal swap keeps every degree and hence the
leaf set; with `x u ≤ x v` and `x q < x p` it strictly lowers `ρ(C)`.  The tie `x u = x v` is
paid for by stationarity: the leaf sets agree, so equality would force `Q'x = Qx`, while the
`u`-entries differ by `-(x p - x q)/2`. -/
theorem term_swap_strict {G : SimpleGraph V} [DecidableRel G.Adj] {u p v q : V}
    (hT : G.IsTree) (huv : u ≠ v) (hup : G.Adj u p) (hvq : G.Adj v q) (hu : u ∉ side G v q)
    (hv : v ∉ side G u p) (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hpos : ∀ a, 0 < x a) (hx : dm G *ᵥ lw G x = rho • x) (hx0 : lw G x ≠ 0)
    (hxuv : x u ≤ x v) (hxpq : x q < x p) {r' : ℝ}
    (hr' : IsTermSpectralRadius (swapGraph G u p v q) r') : r' < rho := by
  classical
  obtain ⟨huq, hvp, hpq, hnuq, hnvp⟩ := swap_facts hT huv hup hvq hu hv
  have hup' : u ≠ p := hup.ne
  have hT' := swapGraph_isTree hT huv hup hvq hu hv
  obtain ⟨rho', x', hrho', _, hx'0, hx'⟩ := term_perron (swapGraph G u p v q) hT' hn
  have hr'eq : r' = rho' := hr'.unique (isTerm_of_pair _ hT' hn hrho' hx' hx'0)
  rw [hr'eq]
  have hdeg : ∀ a, (swapGraph G u p v q).degree a = G.degree a :=
    swapGraph_degree hT huv hup hvq hu hv
  have hleaves : leaves (swapGraph G u p v q) = leaves G := by
    ext a
    simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← degree_eq_ncard, ← degree_eq_ncard, hdeg a]
  have hlw : lw (swapGraph G u p v q) = lw G := by
    funext y a
    simp only [lw, hleaves]
  have hc : 0 < x ⬝ᵥ lw G x := lnorm_pos_of hpos hx0
  have htau : tau (swapGraph G u p v q) = tau G := by
    funext a
    simp only [tau]
    rw [hdeg a]
  have hform := swap_form hT huv hup hvq hu hv x
  have hQ0 := gl_lw G hT hn hrho hx
  have hq : rho⁻¹ * (x ⬝ᵥ lw G x) ≤ x ⬝ᵥ (gl (swapGraph G u p v q) *ᵥ x) := by
    have e1 : x ⬝ᵥ (gl G *ᵥ x) = rho⁻¹ * (x ⬝ᵥ lw G x) := by
      rw [hQ0, dotProduct_smul, smul_eq_mul]
    have e2 := gl_bilin G x x
    have e3 := gl_bilin (swapGraph G u p v q) x x
    rw [htau, hform] at e3
    have hprod : (x u - x v) * (x p - x q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [← e1, e2, e3]
    nlinarith [hprod]
  have hnorm : x ⬝ᵥ lw (swapGraph G u p v q) x ≤ x ⬝ᵥ lw G x := le_of_eq (by rw [hlw])
  obtain ⟨hle, heq⟩ := term_test_vector (swapGraph G u p v q) hT' hn hrho hrho' hx' hx'0 hc hq hnorm
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    obtain ⟨_, hQ⟩ := heq h
    rw [hlw] at hQ
    have h5 : (gl (swapGraph G u p v q) *ᵥ x) u = (gl G *ᵥ x) u := by rw [hQ, hQ0]
    rw [gl_mulVec, gl_mulVec, htau] at h5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h5
    rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.lapMatrix_mulVec_apply,
      swapGraph_degree hT huv hup hvq hu hv u, swap_nbr_sum, swap_nbr_sum,
      swap_sum1 hT huv hup hvq hu hv x u] at h5
    rw [if_pos (rfl : u = u), if_neg huq, if_neg huv, if_neg hup', if_pos (rfl : u = u),
      if_neg hup', if_neg huv, if_neg huq] at h5
    linarith

/-- **He, Section 6, the exact degree exchange with the actual leaf norm (13)**, followed by the
equality analysis.  Moving `h = deg v - deg u` child branches from `v` to `u` (`x u ≤ x v`,
`u` earlier) and shifting them by `-s` gives a test vector `y` with the same numerator (7) and
no larger leaf norm (13).  Route deviation (noted): He then selects a lexicographically maximal
minimiser; here equality is excluded directly.  At equality `y` is stationary for the new tree
(`Q'y = ρ⁻¹ ι_{F'} y`); its `u`-entry is `0` (`u` is not a new leaf), and the computation of
`(Q'y - Qx)_u` with (4) gives `Σ_{moved leaves} x = (ι_F x)_u`.  If `u` was internal this is
impossible (the moved branches contain a leaf); if `u` was a leaf, (12) at `u` makes the first
moved edge strictly increasing, which is impossible too. -/
theorem term_mm_strict {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) {x : V → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hx : dm G *ᵥ lw G x = rho • x) (hpos : ∀ a, 0 < x a) (hx0 : lw G x ≠ 0) {v u : V}
    {Z : Finset V} (hZ : ∀ z ∈ Z, G.Adj v z) (hZne : Z.Nonempty)
    (hu : ∀ z ∈ Z, u ∉ side G v z) (huv : u ≠ v) (hxuv : x u ≤ x v)
    (hvz : ∀ z ∈ Z, x v ≤ x z) (hM : ∀ z ∈ Z, ∀ a ∈ side G v z, x z ≤ x a)
    (hdeg' : ∀ a, ((mmove G v Z u).neighborSet a).ncard
      = (G.neighborSet (Equiv.swap u v a)).ncard)
    (hdlt : (G.neighborSet u).ncard < (G.neighborSet v).ncard)
    (hhalf : u ∈ leaves G → 2 * x u < ∑ b, lw G x b)
    {r' : ℝ} (hr' : IsTermSpectralRadius (mmove G v Z u) r') : r' < rho := by
  classical
  have huZ : u ∉ Z := fun h => hu u h (z_mem_side (hZ u h))
  have hnu : ∀ z ∈ Z, ¬ G.Adj u z := fun z hz h =>
    huv (cross_edge hT (hZ z hz) h.symm (z_mem_side (hZ z hz)) (hu z hz)).2
  have hT' : (mmove G v Z u).IsTree := mm_isTree hT hZ hu huv
  obtain ⟨rho', x', hrho', _, hx'0, hx'⟩ := term_perron (mmove G v Z u) hT' hn
  have hr'eq : r' = rho' := hr'.unique (isTerm_of_pair _ hT' hn hrho' hx' hx'0)
  rw [hr'eq]
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  -- the moved set `M`
  obtain ⟨M, hMdef⟩ : ∃ M : Finset V, M = Z.biUnion (side G v) := ⟨_, rfl⟩
  have hmemM : ∀ a, a ∈ M ↔ ∃ z ∈ Z, a ∈ side G v z := fun a => by
    rw [hMdef, Finset.mem_biUnion]
  have huM : u ∉ M := fun h => by
    obtain ⟨z, hz, hin⟩ := (hmemM u).mp h
    exact hu z hz hin
  have hvM : v ∉ M := fun h => by
    obtain ⟨z, hz, hin⟩ := (hmemM v).mp h
    exact v_not_mem_side (hZ z hz) hin
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = x v - x u := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, ∀ a, y a = if a ∈ Z.biUnion (side G v) then x a - s else x a :=
    ⟨_, fun _ => rfl⟩
  have hyM : ∀ a ∈ M, y a = x a - s ∧ 0 ≤ x a - s ∧ x a - s ≤ x a ∧ x v ≤ x a := by
    intro a ha
    obtain ⟨z, hz, hin⟩ := (hmemM a).mp ha
    have h1 := hvz z hz
    have h2 := hM z hz a hin
    have h3 := hpos u
    refine ⟨by rw [hy a, ← hMdef, if_pos ha], by rw [hs]; linarith, by linarith, by linarith⟩
  have hyN : ∀ a, a ∉ M → y a = x a := fun a ha => by rw [hy a, ← hMdef, if_neg ha]
  have hq := mm_form hT hZ hu huv x s hs y hy
  have hQ0 := gl_lw G hT hn hrho hx
  have hqx : x ⬝ᵥ (gl G *ᵥ x) = rho⁻¹ * (x ⬝ᵥ lw G x) := by
    rw [hQ0, dotProduct_smul, smul_eq_mul]
  have hc : 0 < x ⬝ᵥ lw G x := lnorm_pos_of hpos hx0
  -- the leaf set of the new tree: the leaf indicators of `u` and `v` are exchanged
  have hdu := deg_pos G hT hn u
  have hvl : v ∉ leaves G := fun h => by
    have := (Finset.mem_filter.mp h).2
    omega
  have hleaf' : ∀ a, a ∈ leaves (mmove G v Z u) ↔ Equiv.swap u v a ∈ leaves G := fun a => by
    simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hdeg' a]
  have hul' : u ∉ leaves (mmove G v Z u) := fun h => by
    rw [hleaf' u, Equiv.swap_apply_left] at h
    exact hvl h
  have hvl' : v ∈ leaves (mmove G v Z u) ↔ u ∈ leaves G := by
    rw [hleaf' v, Equiv.swap_apply_right]
  have hal' : ∀ a, a ≠ u → a ≠ v → (a ∈ leaves (mmove G v Z u) ↔ a ∈ leaves G) :=
    fun a hau hav => by rw [hleaf' a, Equiv.swap_apply_of_ne_of_ne hau hav]
  -- a leaf `l` in the moved branch at `z0`
  obtain ⟨z0, hz0⟩ := hZne
  obtain ⟨l, hlside, hl⟩ := leaf_in_side hT (deg_pos G hT hn) (hZ z0 hz0)
  have hlM : l ∈ M := (hmemM l).mpr ⟨z0, hz0, hlside⟩
  have hlu : l ≠ u := fun h => huM (h ▸ hlM)
  have hlv : l ≠ v := fun h => hvM (h ▸ hlM)
  have hxl : x z0 ≤ x l := hM z0 hz0 l hlside
  have hxvz0 := hvz z0 hz0
  -- the other vertices: no larger contribution to the leaf norm
  have hother : ∀ a, a ≠ u → a ≠ v → y a * lw (mmove G v Z u) y a ≤ x a * lw G x a := by
    intro a hau hav
    by_cases ha : a ∈ leaves G
    · have ha' : a ∈ leaves (mmove G v Z u) := (hal' a hau hav).mpr ha
      simp only [lw, if_pos ha, if_pos ha']
      by_cases haM : a ∈ M
      · obtain ⟨e, h1, h2, _⟩ := hyM a haM
        rw [e]
        exact mul_le_mul h2 h2 h1 (le_trans h1 h2)
      · exact le_of_eq (by rw [hyN a haM])
    · have ha' : a ∉ leaves (mmove G v Z u) := fun h => ha ((hal' a hau hav).mp h)
      simp only [lw, if_neg ha, if_neg ha', mul_zero, le_refl]
  have hyu : y u = x u := hyN u huM
  have hyv : y v = x v := hyN v hvM
  have hlwu' : lw (mmove G v Z u) y u = 0 := by simp only [lw, if_neg hul']
  -- the leaf norm (13)
  have hnorm : y ⬝ᵥ lw (mmove G v Z u) y ≤ x ⬝ᵥ lw G x := by
    by_cases hul : u ∈ leaves G
    · -- `u` was a leaf: `F' = F - u + v`
      have hksum : ∑ a, ((if a = u then x u * x u else 0) - (if a = v then x v * x v else 0)
          + (if a = l then 2 * s * x v - s * s else 0)) = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        have : x u = x v - s := by rw [hs]; ring
        rw [this]
        ring
      have hpt : ∀ a, y a * lw (mmove G v Z u) y a ≤ x a * lw G x a
          - ((if a = u then x u * x u else 0) - (if a = v then x v * x v else 0)
            + (if a = l then 2 * s * x v - s * s else 0)) := by
        intro a
        by_cases hau : a = u
        · rw [hau, hlwu', if_pos rfl, if_neg huv, if_neg (Ne.symm hlu)]
          simp only [lw, if_pos hul]
          linarith
        · by_cases hav : a = v
          · rw [hav, if_neg (Ne.symm huv), if_pos rfl, if_neg (Ne.symm hlv)]
            simp only [lw, if_pos (hvl'.mpr hul), if_neg hvl, hyv]
            linarith
          · by_cases hal : a = l
            · rw [hal, if_neg hlu, if_neg hlv, if_pos rfl]
              simp only [lw, if_pos hl, if_pos ((hal' l hlu hlv).mpr hl)]
              obtain ⟨e, _, _, hxa⟩ := hyM l hlM
              rw [e]
              nlinarith [mul_le_mul_of_nonneg_left hxa hs0]
            · rw [if_neg hau, if_neg hav, if_neg hal]
              have := hother a hau hav
              linarith
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset V)) => hpt a
      rw [Finset.sum_sub_distrib, hksum, sub_zero] at h1
      exact h1
    · -- `u` was internal: `F' = F`
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hau : a = u
      · rw [hau, hlwu', mul_zero]
        simp only [lw, if_neg hul, mul_zero, le_refl]
      · by_cases hav : a = v
        · have h1 : v ∉ leaves (mmove G v Z u) := fun h => hul (hvl'.mp h)
          rw [hav]
          simp only [lw, if_neg h1, if_neg hvl, mul_zero, le_refl]
        · exact hother a hau hav
  obtain ⟨hle, heq⟩ := term_test_vector (mmove G v Z u) hT' hn hrho hrho' hx' hx'0 hc
    (by rw [hq, hqx]) hnorm
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    obtain ⟨_, hQy⟩ := heq h
    -- the `u`-entries of `Q'y` and `Qx`
    have hτ := mm_tau_dot hT hZ hu huv x s hs y hy
    have hdu' := mm_degree hZ huZ hnu huv u
    have htu : tau (mmove G v Z u) u = tau G u - (Z.card : ℝ) := by
      unfold tau
      rw [hdu', if_pos (rfl : u = u), if_neg huv]
      ring
    have h1 := congrFun hQy u
    have h2 := congrFun hQ0 u
    rw [gl_mulVec] at h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [hlwu', mul_zero] at h1
    have hadj : ∀ j, G.Adj u j → y j = x j := fun j hj => by
      refine hyN j fun hjM => ?_
      obtain ⟨z, hz, hin⟩ := (hmemM j).mp hjM
      exact huv (cross_edge hT (hZ z hz) hj.symm hin (hu z hz)).2
    have h3 : ∑ j, (if (mmove G v Z u).Adj u j then (y u - y j) else 0)
        = ∑ j, (if G.Adj u j then (x u - x j) else 0) + ∑ z ∈ Z, (x v - x z) := by
      have h0 := mm_sum1 hZ huZ hnu huv (fun j => y u - y j) u
      beta_reduce at h0
      rw [if_pos (rfl : u = u), if_neg huZ, if_neg huv, if_neg huZ] at h0
      have e1 : ∑ j, (if G.Adj u j then (y u - y j) else 0)
          = ∑ j, (if G.Adj u j then (x u - x j) else 0) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : G.Adj u j
          · rw [if_pos hj, if_pos hj, hyu, hadj j hj]
          · rw [if_neg hj, if_neg hj]
      have e2 : ∑ z ∈ Z, (y u - y z) = ∑ z ∈ Z, (x v - x z) :=
        Finset.sum_congr rfl fun z hz => by
          have hzM : z ∈ M := (hmemM z).mpr ⟨z, hz, z_mem_side (hZ z hz)⟩
          rw [hyu, (hyM z hzM).1, hs]
          ring
      rw [h0, e1, e2]
      ring
    rw [hτ, htu, lap_apply_ind, h3] at h1
    rw [lap_apply_ind] at h2
    -- potential steps (4) with the leaf weights
    obtain ⟨w, hwdef⟩ : ∃ w : V → ℝ, w = lw G x := ⟨_, rfl⟩
    have hw0 : ∀ a, 0 ≤ w a := fun a => by rw [hwdef]; exact lw_nonneg_of hpos a
    have hpot : ∀ z ∈ Z, rho * (x v - x z) = 2 * ∑ a ∈ side G v z, w a - ∑ a, w a := by
      intro z hz
      have hP := potential_step hT (hZ z hz) w
      rw [hwdef, hx] at hP
      simp only [Pi.smul_apply, smul_eq_mul] at hP
      rw [← hwdef] at hP
      linarith
    have hS : rho * (tau G ⬝ᵥ x) = ((Fintype.card V : ℝ) - 1) * ∑ b, w b := by
      have h0 := tau_dot_dm hT w
      rw [hwdef, hx, dotProduct_smul, smul_eq_mul] at h0
      rw [hwdef]
      exact h0
    have hMsum : ∑ a ∈ M, w a = ∑ z ∈ Z, ∑ a ∈ side G v z, w a := by
      rw [hMdef, Finset.sum_biUnion (mm_pairwise hT hZ)]
    have hSZ : rho * ∑ z ∈ Z, (x v - x z) = 2 * ∑ a ∈ M, w a - (Z.card : ℝ) * ∑ b, w b := by
      have e1 : rho * ∑ z ∈ Z, (x v - x z) = ∑ z ∈ Z, rho * (x v - x z) := Finset.mul_sum _ _ _
      rw [e1, Finset.sum_congr rfl hpot, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hMsum, ← Finset.mul_sum]
    have hK : (2 * ((Fintype.card V : ℝ) - 1)) ≠ 0 := mul_ne_zero two_ne_zero hN.ne'
    have hT2 : rho * (tau G ⬝ᵥ x) / (2 * ((Fintype.card V : ℝ) - 1)) = (∑ b, w b) / 2 := by
      rw [hS, mul_comm (2 : ℝ), mul_div_mul_left _ _ hN.ne']
    have hρ1 : rho * rho⁻¹ = 1 := mul_inv_cancel₀ hrho.ne'
    have E1 : (1 / 2 : ℝ) * ∑ z ∈ Z, (x v - x z)
        + (tau G ⬝ᵥ x) / (2 * ((Fintype.card V : ℝ) - 1)) * (Z.card : ℝ)
        = rho⁻¹ * lw G x u := by
      linear_combination h2 - h1
    have E2 : rho * ((1 / 2 : ℝ) * ∑ z ∈ Z, (x v - x z))
        + rho * (tau G ⬝ᵥ x) / (2 * ((Fintype.card V : ℝ) - 1)) * (Z.card : ℝ)
        = lw G x u := by
      have e : rho * (tau G ⬝ᵥ x) / (2 * ((Fintype.card V : ℝ) - 1)) * (Z.card : ℝ)
          = rho * ((tau G ⬝ᵥ x) / (2 * ((Fintype.card V : ℝ) - 1)) * (Z.card : ℝ)) := by ring
      rw [e]
      linear_combination rho * E1 + lw G x u * hρ1
    rw [hT2] at E2
    have key : ∑ a ∈ M, w a = lw G x u := by
      have e : rho * ((1 / 2 : ℝ) * ∑ z ∈ Z, (x v - x z))
          = (1 / 2 : ℝ) * (rho * ∑ z ∈ Z, (x v - x z)) := by ring
      rw [e, hSZ] at E2
      linear_combination E2
    have hwl : w l = x l := by rw [hwdef]; simp only [lw, if_pos hl]
    have hMl : w l ≤ ∑ a ∈ M, w a :=
      Finset.single_le_sum (f := w) (fun a _ => hw0 a) hlM
    by_cases hul : u ∈ leaves G
    · -- `u` was a leaf
      have hlwu : lw G x u = x u := by simp only [lw, if_pos hul]
      rw [hlwu] at key
      have hh := hhalf hul
      rw [← hwdef] at hh
      have hsub : ∑ a ∈ side G v z0, w a ≤ ∑ a ∈ M, w a := by
        rw [hMsum]
        exact Finset.single_le_sum (f := fun z => ∑ a ∈ side G v z, w a)
          (fun z _ => Finset.sum_nonneg fun a _ => hw0 a) hz0
      have hp0 := hpot z0 hz0
      have hlt0 : x v < x z0 := by
        have h4 : rho * (x v - x z0) < 0 := by linarith
        by_contra hcon
        push_neg at hcon
        have h5 : 0 ≤ rho * (x v - x z0) := mul_nonneg hrho.le (by linarith)
        linarith
      linarith
    · -- `u` was internal
      have hlwu : lw G x u = 0 := by simp only [lw, if_neg hul]
      rw [hlwu] at key
      have := hpos l
      linarith

/-- He's (6) for a terminal minimiser. -/
theorem term_F2 {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hn : 2 ≤ n)
    {rho : ℝ} {x : Fin n → ℝ} (hrho : 0 < rho) (hpos : ∀ a, 0 < x a) (hx0 : lw T x ≠ 0)
    (hx : dm T *ᵥ lw T x = rho • x)
    (hmin : ∀ T' : SimpleGraph (Fin n), T'.IsTree → degMS T' = degMS T →
      ∀ r', IsTermSpectralRadius T' r' → rho ≤ r')
    (r u v p q : Fin n) (huv : u ≠ v) (hup : T.Adj u p) (_ : T.dist r p = T.dist r u + 1)
    (hvq : T.Adj v q) (_ : T.dist r q = T.dist r v + 1) (hu : u ∉ side T v q)
    (hv : v ∉ side T u p) (hxuv : x u ≤ x v) : x p ≤ x q := by
  classical
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  by_contra hc
  have hxpq : x q < x p := not_le.mp hc
  have hT' : (swapGraph T u p v q).IsTree := swapGraph_isTree hT huv hup hvq hu hv
  obtain ⟨rho', x', hrho', _, hx'0, hx'⟩ := term_perron (swapGraph T u p v q) hT' hn2
  have hr' := isTerm_of_pair _ hT' hn2 hrho' hx' hx'0
  have h1 : rho' < rho :=
    term_swap_strict hT huv hup hvq hu hv hn2 hrho hpos hx hx0 hxuv hxpq hr'
  have hms' : degMS (swapGraph T u p v q) = degMS T := by
    unfold degMS
    refine Multiset.map_congr rfl (fun a _ => ?_)
    show ((swapGraph T u p v q).neighborSet a).ncard = (T.neighborSet a).ncard
    rw [← degree_eq_ncard, ← degree_eq_ncard, swapGraph_degree hT huv hup hvq hu hv a]
  have h2 := hmin _ hT' hms' rho' hr'
  linarith

/-- The degree exchange for a terminal minimiser with at least three leaves:
along the breadth-first listing the degrees are weakly nonincreasing. -/
theorem term_F3 {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hn : 2 ≤ n)
    {rho : ℝ} {x : Fin n → ℝ} (hrho : 0 < rho) (hpos : ∀ a, 0 < x a) (hx0 : lw T x ≠ 0)
    (hx : dm T *ᵥ lw T x = rho • x)
    (hmin : ∀ T' : SimpleGraph (Fin n), T'.IsTree → degMS T' = degMS T →
      ∀ r', IsTermSpectralRadius T' r' → rho ≤ r')
    (h3 : 3 ≤ (leaves T).card) (r : Fin n) (hr : ∀ a, x r ≤ x a)
    (pos : Fin n → ℕ) (hinj : Function.Injective pos) (h0 : pos r = 0)
    (hdepth : ∀ a b, T.dist r a < T.dist r b → pos a < pos b)
    (hxm : ∀ a b, pos a ≤ pos b → x a ≤ x b) :
    ∀ u v, pos u < pos v → (T.neighborSet v).ncard ≤ (T.neighborSet u).ncard := by
  classical
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hcomm : ∀ a b : Fin n, T.dist a b = T.dist b a := fun a b => SimpleGraph.dist_comm
  have hw0 : ∀ a, 0 ≤ lw T x a := lw_nonneg_of hpos
  intro u v huvp
  by_contra hcon
  have hlt' : (T.neighborSet u).ncard < (T.neighborSet v).ncard := not_le.mp hcon
  have hlt : T.degree u < T.degree v := by
    rw [degree_eq_ncard, degree_eq_ncard]
    exact hlt'
  have hvr : v ≠ r := fun h => by rw [h, h0] at huvp; omega
  have huv : u ≠ v := fun h => by rw [h] at huvp; omega
  have hdu := deg_pos T hT hn2 u
  -- the neighbour of `v` towards the root, and the children of `v`
  obtain ⟨c, hc, hcd⟩ := closer_exists hT hvr
  have hcmem : c ∈ T.neighborFinset v := by simpa using hc
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq
    (show T.degree v - T.degree u ≤ ((T.neighborFinset v).erase c).card by
      rw [Finset.card_erase_of_mem hcmem, SimpleGraph.card_neighborFinset_eq_degree]
      have : 1 ≤ T.degree u := by rw [degree_eq_ncard]; exact hdu
      omega)
  have hZ2 : ∀ z ∈ Z, T.Adj v z ∧ z ≠ c := fun z hz => by
    have h := hZsub hz
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at h
    exact ⟨h.2, h.1⟩
  have hZ : ∀ z ∈ Z, T.Adj v z := fun z hz => (hZ2 z hz).1
  have hZd : ∀ z ∈ Z, T.dist r z = T.dist r v + 1 := fun z hz => by
    obtain ⟨hvz, hzc⟩ := hZ2 z hz
    have h1 := hcomm r z
    have h2 := hcomm r v
    rcases adj_dist hT hvz r with h | h
    · exfalso
      exact hzc (closer_unique hT hvz hc (by omega) hcd)
    · omega
  have hZne : Z.Nonempty := by
    rw [← Finset.card_pos, hZcard]
    omega
  have hu : ∀ z ∈ Z, u ∉ side T v z := by
    intro z hz hin
    have hrside : r ∉ side T v z := by
      rw [mem_side]
      have h3 := hcomm z r
      have h4 := hcomm v r
      have h5 := hZd z hz
      omega
    have h5 := dist_through hT (hZ z hz) hrside hin
    have h6 := hdepth v u (by omega)
    omega
  have hxuv : x u ≤ x v := hxm u v (le_of_lt huvp)
  have hvz : ∀ z ∈ Z, x v ≤ x z := fun z hz =>
    rooted_mono_t hT x (lw T x) hw0 hrho hx r hr (hZ z hz) (hZd z hz)
  have hM : ∀ z ∈ Z, ∀ a ∈ side T v z, x z ≤ x a := fun z hz =>
    branch_ge_t hT x (lw T x) hw0 hrho hx r hr (hZ z hz) (hZd z hz)
  have hT' : (mmove T v Z u).IsTree := mm_isTree hT hZ hu huv
  have huZ : u ∉ Z := fun h => hu u h (z_mem_side (hZ u h))
  have hnu : ∀ z ∈ Z, ¬ T.Adj u z := fun z hz h =>
    huv (cross_edge hT (hZ z hz) h.symm (z_mem_side (hZ z hz)) (hu z hz)).2
  have hcard : ((Z.card : ℕ) : ℝ) = (T.degree v : ℝ) - (T.degree u : ℝ) := by
    rw [hZcard, Nat.cast_sub (le_of_lt hlt)]
  have hdeg' : ∀ a, (mmove T v Z u).degree a = T.degree (Equiv.swap u v a) := by
    intro a
    have h := mm_degree hZ huZ hnu huv a
    rw [hcard] at h
    by_cases hau : a = u
    · rw [hau] at h ⊢
      rw [Equiv.swap_apply_left]
      rw [if_pos (rfl : u = u), if_neg huv] at h
      have h' : ((mmove T v Z u).degree u : ℝ) = (T.degree v : ℝ) := by rw [h]; ring
      exact_mod_cast h'
    · by_cases hav : a = v
      · rw [hav] at h ⊢
        rw [Equiv.swap_apply_right]
        rw [if_neg (fun h' : v = u => huv h'.symm), if_pos (rfl : v = v)] at h
        have h' : ((mmove T v Z u).degree v : ℝ) = (T.degree u : ℝ) := by rw [h]; ring
        exact_mod_cast h'
      · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
        rw [if_neg hau, if_neg hav] at h
        have h' : ((mmove T v Z u).degree a : ℝ) = (T.degree a : ℝ) := by rw [h]; ring
        exact_mod_cast h'
  have hdegn : ∀ a, ((mmove T v Z u).neighborSet a).ncard
      = (T.neighborSet (Equiv.swap u v a)).ncard := fun a => by
    rw [← degree_eq_ncard, ← degree_eq_ncard, hdeg' a]
  have hms' : degMS (mmove T v Z u) = degMS T := by
    unfold degMS
    rw [← ms_comp (fun a => (T.neighborSet a).ncard) (Equiv.swap u v)]
    refine Multiset.map_congr rfl (fun a _ => ?_)
    exact hdegn a
  obtain ⟨rho', x', hrho', _, hx'0, hx'⟩ := term_perron (mmove T v Z u) hT' hn2
  have hr' := isTerm_of_pair _ hT' hn2 hrho' hx' hx'0
  have h1 : rho' < rho :=
    term_mm_strict hT hn2 hrho hx hpos hx0 hZ hZne hu huv hxuv hvz hM hdegn hlt'
      (fun hul => leaf_half T hT hn2 hrho hpos hx h3 u hul) hr'
  have h2 := hmin _ hT' hms' rho' hr'
  linarith

end TermMove

end HeTree
