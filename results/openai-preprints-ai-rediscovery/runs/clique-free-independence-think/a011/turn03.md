```lean
open scoped BigOperators Classical in
theorem seed_degree_floor {V : Type} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    (hn : 0 < Fintype.card V)
    (hcut : 4 * (G.indepNum * q) ≤ Fintype.card V) :
    (q : ℝ) ≤ averageDegree G := by
  classical
  let W := Finset.univ.filter (fun v : V => G.degree v < 2 * q)
  let F : Finset (Finset V) :=
    W.powerset.filter (fun A : Finset V => G.IsIndepSet (A : Set V))
  have h0 : (∅ : Finset V) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro x hx
    have hf : False := by simpa using hx
    exact hf.elim
  obtain ⟨I, hIF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, h0⟩
  have hIW : I ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hIF).1
  have hI : G.IsIndepSet (I : Set V) := (Finset.mem_filter.mp hIF).2
  have hα : I.card ≤ G.indepNum := by
    have hN : G.IsNIndepSet I.card I := ⟨hI, rfl⟩
    first | exact hN.le_indepNum | exact hI.card_le_indepNum | exact?
  let ball (v : V) := insert v (G.neighborFinset v)
  have hdom : W ⊆ I.biUnion ball := by
    intro v hv
    by_cases hmem : v ∈ I
    · exact Finset.mem_biUnion.mpr ⟨v, hmem, Finset.mem_insert_self _ _⟩
    · by_contra hmiss
      have hnon (u : V) (hu : u ∈ I) : ¬ G.Adj u v := by
        intro huv
        exact hmiss (Finset.mem_biUnion.mpr
          ⟨u, hu, Finset.mem_insert.mpr (Or.inr (by simpa using huv))⟩)
      have hind : G.IsIndepSet ((insert v I : Finset V) : Set V) := by
        intro x hx y hy hxy
        change x ∈ insert v I at hx
        change y ∈ insert v I at hy
        rcases Finset.mem_insert.mp hx with hx | hx <;>
          rcases Finset.mem_insert.mp hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · subst x
          exact fun h => hnon y hy h.symm
        · subst y
          exact hnon x hx
        · exact hI hx hy hxy
      have hinsW : insert v I ⊆ W := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact hIW hx
      have hins : insert v I ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hinsW, hind⟩
      have hh := hmax (insert v I) hins
      change (insert v I).card ≤ I.card at hh
      rw [Finset.card_insert_of_notMem hmem] at hh
      omega
  have hb (v : V) (hv : v ∈ I) : (ball v).card ≤ 2 * q := by
    have hd : G.degree v < 2 * q := (Finset.mem_filter.mp (hIW hv)).2
    calc
      (ball v).card ≤ (G.neighborFinset v).card + 1 := Finset.card_insert_le _ _
      _ = G.degree v + 1 := by simp
      _ ≤ 2 * q := hd
  have hw : W.card ≤ G.indepNum * (2 * q) := calc
    W.card ≤ (I.biUnion ball).card := Finset.card_le_card hdom
    _ ≤ ∑ v ∈ I, (ball v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ I, 2 * q := Finset.sum_le_sum hb
    _ = I.card * (2 * q) := by simp
    _ ≤ G.indepNum * (2 * q) := Nat.mul_le_mul_right _ hα
  let Z := Finset.univ \ W
  have hz : Z.card * (2 * q) ≤ 2 * G.edgeFinset.card := calc
    _ = ∑ _v ∈ Z, 2 * q := by simp
    _ ≤ ∑ v ∈ Z, G.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      apply Nat.le_of_not_gt
      intro h
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ Z) (by intros; exact Nat.zero_le _)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hw' : 2 * (G.indepNum * (2 * q)) ≤ Fintype.card V := by
    calc
      _ = 4 * (G.indepNum * q) := by ring
      _ ≤ _ := hcut
  have hzc : Z.card = Fintype.card V - W.card := by
    change (Finset.univ \ W).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
  have hnz : Fintype.card V ≤ 2 * Z.card := by omega
  have hnat : q * Fintype.card V ≤ 2 * G.edgeFinset.card := calc
    _ ≤ q * (2 * Z.card) := Nat.mul_le_mul_left q hnz
    _ = Z.card * (2 * q) := by ring
    _ ≤ _ := hz
  change (q : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  apply (le_div_iff₀ (show (0 : ℝ) < Fintype.card V by exact_mod_cast hn)).mpr
  exact_mod_cast hnat

open scoped Classical in
theorem logarithmic_seed_budget (hp : P) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (s k q L : ℕ),
        G.CliqueFree r → G.indepNum ≤ k → 0 < s →
        4 * (k * q) ≤ s → s ≤ Fintype.card V → 2 ≤ q →
        averageDegree G ≤ (L : ℝ) / (Fintype.card V : ℝ) →
        c * (s : ℝ)^2 * Real.log (q : ℝ) ≤ (k : ℝ) * (L : ℝ) := by
  obtain ⟨c, hc, hG⟩ := hp r
  refine ⟨c, hc, ?_⟩
  intro V inst G s k q L hcl hi hs hcut hsize hq hL
  have hn : 0 < Fintype.card V := hs.trans_le hsize
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hqd := seed_degree_floor G q hn
    ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right q hi)).trans (hcut.trans hsize))
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd := hqR.trans hqd
  have hdpos : 0 < averageDegree G := by linarith
  have hpG := (div_le_iff₀ hdpos).mp (hG V G hcl hd)
  have hsum := (le_div_iff₀ hnR).mp hL
  have hlog : Real.log (q : ℝ) ≤ Real.log (averageDegree G) :=
    Real.log_le_log (by linarith) hqd
  have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  have hsR : (s : ℝ) ≤ Fintype.card V := by exact_mod_cast hsize
  calc
    c * (s : ℝ)^2 * Real.log (q : ℝ)
        ≤ c * (Fintype.card V : ℝ)^2 * Real.log (averageDegree G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hsR _) hc.le) hlog hlog0
        (mul_nonneg hc.le (sq_nonneg _))
    _ = (c * (Fintype.card V : ℝ) * Real.log (averageDegree G)) *
        (Fintype.card V : ℝ) := by ring
    _ ≤ ((G.indepNum : ℝ) * averageDegree G) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hpG hnR.le
    _ = (G.indepNum : ℝ) * (averageDegree G * (Fintype.card V : ℝ)) := mul_assoc _ _ _
    _ ≤ (k : ℝ) * (L : ℝ) :=
      mul_le_mul (by exact_mod_cast hi) hsum (mul_nonneg hdpos.le hnR.le) (Nat.cast_nonneg _)
```
