```lean
open Filter Topology in
theorem compact_cut_anchor_subsequence
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : ℕ → Submodule ℂ H) (hmono : Monotone F) (Pj : ℕ → H →L[ℂ] H)
    (hfix : ∀ j w, w ∈ F j → Pj j w = w)
    (hself : ∀ j u w, inner ℂ (Pj j u) w = inner ℂ u (Pj j w))
    (r : ℕ → ℕ) (y : ℕ → H) (b : H) (j : ℕ) (hb : b ∈ F j)
    (hj : ∀ᶠ n in atTop, j ≤ r n)
    (δ : ℝ) (hδ : 0 < δ) (hanchor : ∀ n, δ ≤ ‖inner ℂ b (y n)‖)
    (hc : IsCompact (closure (Set.range fun n => Pj (r n) (y n)))) :
    ∃ v : H, v ≠ 0 ∧ δ ≤ ‖inner ℂ b v‖ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => Pj (r (φ n)) (y (φ n))) atTop (𝓝 v) := by
  let z (n : ℕ) := Pj (r n) (y n)
  obtain ⟨v, _, φ, hφ, hlim⟩ :=
    hc.tendsto_subseq (x := z) (fun n => subset_closure ⟨n, rfl⟩)
  have he : ∀ᶠ n in atTop, j ≤ r (φ n) := hφ.tendsto_atTop hj
  have hcont : Continuous (fun w : H => ‖inner ℂ b w‖) := by fun_prop
  have hv : δ ≤ ‖inner ℂ b v‖ := by
    apply ge_of_tendsto ((hcont.tendsto v).comp hlim)
    filter_upwards [he] with n hn
    change δ ≤ ‖inner ℂ b (Pj (r (φ n)) (y (φ n)))‖
    rw [← hself, hfix _ b (hmono hn hb)]
    exact hanchor (φ n)
  refine ⟨v, ?_, hv, φ, hφ, hlim⟩
  rintro rfl
  exact hδ.not_ge (by simpa using hv)

theorem polynomial_range_compressed_moments
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : H →L[ℂ] H) (E : Submodule ℂ H) (hE : ∀ w ∈ E, C w ∈ E)
    (p : Polynomial ℂ) (u y : H) (hu : u ∈ E)
    (horth : ∀ w ∈ E, inner ℂ y
      (∑ i ∈ p.support, p.coeff i • ((C : H → H)^[i]) w) = 0) :
    ∀ k : ℕ, inner ℂ y (((C : H → H)^[k])
      (∑ i ∈ p.support, p.coeff i • ((C : H → H)^[i]) u)) = 0 := by
  let q (w : H) := ∑ i ∈ p.support, p.coeff i • ((C : H → H)^[i]) w
  have hcomm (w : H) : C (q w) = q (C w) := by
    dsimp only [q]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ← Function.iterate_succ_apply' (C : H → H) i w,
      Function.iterate_succ_apply]
  have hi (k : ℕ) : ((C : H → H)^[k]) (q u) = q (((C : H → H)^[k]) u) ∧
      ((C : H → H)^[k]) u ∈ E := by
    induction k with
    | zero => exact ⟨rfl, hu⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨(congrArg C ih.1).trans (hcomm _), hE _ ih.2⟩
  intro k
  change inner ℂ y (((C : H → H)^[k]) (q u)) = 0
  rw [(hi k).1]
  exact horth _ (hi k).2
```
