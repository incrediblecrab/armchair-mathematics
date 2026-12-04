```lean
open Filter InnerProductSpace
open scoped Topology Matrix BigOperators

theorem mertensGram_matrix_fit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (v : Fin n → H) (y : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j, inner ℝ (v i) (v j) = G i j) (hdet : IsUnit G.det) :
    let a := G⁻¹ *ᵥ y
    let u := ∑ i, a i • v i
    (∀ i, inner ℝ (v i) u = y i) ∧ ‖u‖ ^ 2 = ∑ i, y i * a i := by
  let a := G⁻¹ *ᵥ y
  let u := ∑ i, a i • v i
  have hGa : G *ᵥ a = y := by
    dsimp only [a]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
  have hm (i : Fin n) : inner ℝ (v i) u = y i := by
    have hh := congrFun hGa i
    change (∑ j, G i j * a j) = y i at hh
    simpa only [u, inner_sum, real_inner_smul_right, hG, mul_comm (a _) _] using
      (show (∑ j, a j * G i j) = y i by simpa only [mul_comm] using hh)
  refine ⟨hm, ?_⟩
  change ‖u‖ ^ 2 = ∑ i, y i * a i
  calc
    _ = inner ℝ u u := (real_inner_self_eq_norm_sq _).symm
    _ = ∑ i, a i * inner ℝ (v i) u := by
      conv_lhs => arg 2; change ∑ i, a i • v i
      rw [sum_inner]
      simp only [real_inner_smul_left]
    _ = _ := by simp only [hm, mul_comm]

theorem mertensGram_inverse_energy_duality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v : ℕ → H) (y : ℕ → ℝ) (G : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ n (i j : Fin n), inner ℝ (v i.val) (v j.val) = G n i j)
    (hdet : ∀ n, IsUnit (G n).det) :
    (⨆ n : ℕ, ENNReal.ofReal (∑ i : Fin n,
      y i.val * ((G n)⁻¹ *ᵥ (fun j : Fin n => y j.val)) i)) =
      ⨅ g : {w : H // ∀ j, inner ℝ (v j) w = y j}, ENNReal.ofReal (‖(g : H)‖ ^ 2) := by
  let a (n : ℕ) := (G n)⁻¹ *ᵥ (fun j : Fin n => y j.val)
  let u (n : ℕ) := ∑ i : Fin n, a n i • v i.val
  have hfit (n : ℕ) :
      (∀ i : Fin n, inner ℝ (v i.val) (u n) = y i.val) ∧
        ‖u n‖ ^ 2 = ∑ i : Fin n, y i.val * a n i :=
    mertensGram_matrix_fit (fun i : Fin n => v i.val) (fun i => y i.val)
      (G n) (hG n) (hdet n)
  have hmom (n j : ℕ) (hj : j < n) : inner ℝ (v j) (u n) = y j :=
    (hfit n).1 ⟨j, hj⟩
  have hdist (n : ℕ) (g : H) (hg : ∀ j < n, inner ℝ (v j) g = y j) :
      ‖u n - g‖ ^ 2 = ‖g‖ ^ 2 - ‖u n‖ ^ 2 := by
    have expand (w : H) :
        inner ℝ (u n) w = ∑ i : Fin n, a n i * inner ℝ (v i.val) w := by
      dsimp only [u]
      rw [sum_inner]
      simp only [real_inner_smul_left]
    have hcross : inner ℝ (u n) g = inner ℝ (u n) (u n) := by
      rw [expand g, expand (u n)]
      exact Finset.sum_congr rfl (fun i _ => by rw [hg i.val i.isLt, (hfit n).1 i])
    rw [norm_sub_sq (𝕜 := ℝ)]
    change ‖u n‖ ^ 2 - 2 * inner ℝ (u n) g + ‖g‖ ^ 2 = _
    rw [hcross, real_inner_self_eq_norm_sq]
    ring
  let S := ⨆ n : ℕ, ENNReal.ofReal (‖u n‖ ^ 2)
  have hS : (⨆ n : ℕ, ENNReal.ofReal (∑ i : Fin n, y i.val * a n i)) = S := by
    unfold S
    exact iSup_congr (fun n => congrArg ENNReal.ofReal (hfit n).2.symm)
  change (⨆ n : ℕ, ENNReal.ofReal (∑ i : Fin n, y i.val * a n i)) = _
  rw [hS]
  apply le_antisymm
  · apply iSup_le
    intro n
    apply le_iInf
    intro g
    apply ENNReal.ofReal_le_ofReal
    linarith only [hdist n g.val (fun j _ => g.property j), sq_nonneg ‖u n - g.val‖]
  by_cases ht : S = ⊤
  · rw [ht]
    exact le_top
  have hB (n : ℕ) : ‖u n‖ ^ 2 ≤ S.toReal := by
    have h : ENNReal.ofReal (‖u n‖ ^ 2) ≤ S :=
      le_iSup (fun k : ℕ => ENNReal.ofReal (‖u k‖ ^ 2)) n
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono ht h
  have hb : BddAbove (Set.range (fun n => ‖u n‖ ^ 2)) := by
    refine ⟨S.toReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  have hnm (n m : ℕ) (h : n ≤ m) : ‖u n - u m‖ ^ 2 = ‖u m‖ ^ 2 - ‖u n‖ ^ 2 :=
    hdist n (u m) (fun j hj => hmom m j (lt_of_lt_of_le hj h))
  have hmono : Monotone (fun n => ‖u n‖ ^ 2) := by
    intro n m h
    linarith only [hnm n m h, sq_nonneg ‖u n - u m‖]
  let L := ⨆ n, ‖u n‖ ^ 2
  have hlim : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hb
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
    have hordered (n m : ℕ) (hn : N ≤ n) (hnm' : n ≤ m) : dist (u n) (u m) < ε := by
      have h := hN n hn
      rw [Real.dist_eq] at h
      have hlo := (abs_lt.mp h).1
      have hhi : ‖u m‖ ^ 2 ≤ L := le_ciSup hb m
      rw [dist_eq_norm]
      apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      linarith only [hnm n m hnm', hlo, hhi]
    refine ⟨N, ?_⟩
    intro n hn m hm
    rcases le_total n m with h | h
    · exact hordered n m hn h
    · rw [dist_comm]
      exact hordered m n hm h
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  have hmatch (j : ℕ) : inner ℝ (v j) g = y j := by
    have hl : Tendsto (fun n => inner ℝ (v j) (u n)) atTop (𝓝 (inner ℝ (v j) g)) :=
      tendsto_const_nhds.inner hg
    have he : (fun n => inner ℝ (v j) (u n)) =ᶠ[atTop] fun _ => y j := by
      filter_upwards [eventually_ge_atTop (j + 1)] with n hn
      exact hmom n j (by omega)
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' he.symm)
  refine (iInf_le _ ⟨g, hmatch⟩).trans ?_
  calc
    ENNReal.ofReal (‖g‖ ^ 2) ≤ ENNReal.ofReal S.toReal :=
      ENNReal.ofReal_le_ofReal (le_of_tendsto' (hg.norm.pow 2) hB)
    _ = S := ENNReal.ofReal_toReal ht
```
