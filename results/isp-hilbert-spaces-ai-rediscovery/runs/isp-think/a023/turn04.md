```lean
theorem adjacent_invariants_of_missing_split_radius
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (u : H) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hbudget : ‖u‖ ^ 2 = r ^ 2 + s ^ 2)
    (hmiss : ∀ x : H, ‖x‖ = s →
      ∃ n : ℕ, inner ℂ (u - x) (((T : H → H)^[n]) x) ≠ 0) :
    ∃ L K : Submodule ℂ H,
      IsClosed (L : Set H) ∧ IsClosed (K : Set H) ∧
      (∀ x ∈ L, T x ∈ L) ∧ (∀ x ∈ K, T x ∈ K) ∧ L < K ∧
      ∀ M : Submodule ℂ H, IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) →
        L ≤ M → M ≤ K → M = L ∨ M = K := by
  classical
  let Good (d : ℝ) (F : Submodule ℂ H) :=
    ∀ z ∈ F, ‖inner ℂ u z‖ ≤ d * ‖z‖
  let Inv (S : H →L[ℂ] H) (F : Submodule ℂ H) := ∀ z ∈ F, S z ∈ F
  have test (d : ℝ) (hd : 0 ≤ d) (F : Submodule ℂ H) (x : H) (hx : x ∈ F)
      (he : ∀ z ∈ F, inner ℂ u z = inner ℂ x z) : Good d F ↔ ‖x‖ ≤ d := by
    constructor
    · intro hg
      have hh := hg x hx
      rw [he x hx] at hh
      have hh' : ‖x‖ ^ 2 ≤ d * ‖x‖ := by
        simpa [inner_self_eq_norm_sq_to_K, norm_pow] using hh
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt hd h)]
    · intro h z hz
      rw [he z hz]
      exact (norm_inner_le_norm x z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have cut (M : Submodule ℂ H) (hc : IsClosed (M : Set H)) (hi : Inv T M) :
      Good s M ↔ ¬ Good r Mᗮ := by
    haveI : IsClosed (M : Set H) := hc
    letI : CompleteSpace M := IsClosed.completeSpace_coe
    have htop : M ⊔ Mᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have hu : u ∈ M ⊔ Mᗮ := by rw [htop]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hu
    have horth : inner ℂ x y = 0 := (M.mem_orthogonal _).mp hy x hx
    have hfx : Good s M ↔ ‖x‖ ≤ s := by
      apply test s hs M x hx
      intro z hz
      rw [← hxy, inner_add_left,
        inner_eq_zero_symm.mp ((M.mem_orthogonal _).mp hy z hz), add_zero]
    have hfy : Good r Mᗮ ↔ ‖y‖ ≤ r := by
      apply test r hr Mᗮ y hy
      intro z hz
      rw [← hxy, inner_add_left, (M.mem_orthogonal _).mp hz x hx, zero_add]
    have hsq : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      first
      | simpa [horth] using (norm_add_sq (𝕜 := ℂ) x y)
      | simpa [horth] using (norm_add_sq ℂ x y)
      | exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero horth
      | have selfRe (z : H) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
          first
          | exact (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
          | exact (norm_sq_eq_re_inner ℂ z).symm
          | exact inner_self_eq_norm_sq (𝕜 := ℂ) z
          | exact inner_self_eq_norm_sq ℂ z
          | simpa [pow_two] using (inner_self_eq_norm_mul_norm (𝕜 := ℂ) z)
          | change RCLike.re (inner ℂ z z) = ‖z‖ ^ 2
            exact?
        have he : inner ℂ (x + y) (x + y) = inner ℂ x x + inner ℂ y y := by
          simp only [inner_add_left, inner_add_right, horth, inner_eq_zero_symm.mp horth,
            zero_add, add_zero]
        simpa only [Complex.add_re, selfRe] using congrArg Complex.re he
      | exact?
    rw [hxy, hbudget] at hsq
    have hne : ‖x‖ ≠ s := by
      intro he
      obtain ⟨n, hn⟩ := hmiss x he
      have hm (k : ℕ) : ((T : H → H)^[k]) x ∈ M := by
        induction k with
        | zero => exact hx
        | succ k ih => rw [Function.iterate_succ_apply']; exact hi _ ih
      have hsub : u - x = y := by rw [← hxy]; abel
      apply hn
      rw [hsub]
      exact inner_eq_zero_symm.mp ((M.mem_orthogonal _).mp hy _ (hm n))
    rw [hfx, hfy]
    constructor
    · intro h₁ h₂
      have hlt := lt_of_le_of_ne h₁ hne
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < s + ‖x‖ by linarith [norm_nonneg x]),
        mul_nonneg (sub_nonneg.mpr h₂) (add_nonneg hr (norm_nonneg y))]
    · intro hn
      have h₂ : r < ‖y‖ := lt_of_not_ge hn
      by_contra! h₁
      nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < ‖y‖ + r by linarith),
        mul_nonneg (sub_nonneg.mpr h₁.le) (add_nonneg (norm_nonneg x) hs)]
  have maxGood (S : H →L[ℂ] H) (E : Submodule ℂ H) (hEc : IsClosed (E : Set H))
      (d : ℝ) : ∃ F, Maximal (fun F : Submodule ℂ H =>
        IsClosed (F : Set H) ∧ Inv S F ∧ F ≤ E ∧ Good d F) F := by
    let D : Set (Submodule ℂ H) :=
      {F | IsClosed (F : Set H) ∧ Inv S F ∧ F ≤ E ∧ Good d F}
    change ∃ F, Maximal (fun F => F ∈ D) F
    apply zorn_le₀
    intro c hc hchain
    by_cases hn : c.Nonempty
    · obtain ⟨F₀, h₀⟩ := hn
      let V : Submodule ℂ H :=
        { carrier := {z | ∃ F ∈ c, z ∈ (F : Submodule ℂ H)}
          zero_mem' := ⟨F₀, h₀, F₀.zero_mem⟩
          add_mem' := by
            rintro x y ⟨F, hF, hx⟩ ⟨G, hG, hy⟩
            rcases hchain.total hF hG with h | h
            · exact ⟨G, hG, G.add_mem (h hx) hy⟩
            · exact ⟨F, hF, F.add_mem hx (h hy)⟩
          smul_mem' := by
            rintro a z ⟨F, hF, hz⟩
            exact ⟨F, hF, F.smul_mem a hz⟩ }
      let U := V.topologicalClosure
      have hUc : IsClosed (U : Set H) := isClosed_closure
      have hVU : V ≤ U := subset_closure
      have hpre : V ≤ U.comap S.toLinearMap := by
        rintro z ⟨F, hF, hz⟩
        exact hVU (show S z ∈ V from ⟨F, hF, (hc hF).2.1 z hz⟩)
      have hiU : U ≤ U.comap S.toLinearMap :=
        closure_minimal
          (show (V : Set H) ⊆ (U.comap S.toLinearMap : Set H) from hpre)
          (hUc.preimage S.continuous)
      have hVE : (V : Set H) ⊆ (E : Set H) := by
        rintro z ⟨F, hF, hz⟩
        exact (hc hF).2.2.1 hz
      have hVG : (V : Set H) ⊆ {z : H | ‖inner ℂ u z‖ ≤ d * ‖z‖} := by
        rintro z ⟨F, hF, hz⟩
        exact (hc hF).2.2.2 z hz
      have hGc : IsClosed {z : H | ‖inner ℂ u z‖ ≤ d * ‖z‖} :=
        isClosed_le (by fun_prop) (by fun_prop)
      refine ⟨U, ⟨hUc, fun z hz => hiU hz, closure_minimal hVE hEc,
        fun z hz => closure_minimal hVG hGc hz⟩, ?_⟩
      intro F hF z hz
      exact hVU (show z ∈ V from ⟨F, hF, hz⟩)
    · refine ⟨⊥, ⟨?_, ?_, bot_le, ?_⟩, fun F hF => (hn ⟨F, hF⟩).elim⟩
      · change IsClosed ({0} : Set H)
        exact isClosed_singleton
      · intro z hz
        have he : z = 0 := by simpa using hz
        simp [he]
      · intro z hz
        have he : z = 0 := by simpa using hz
        simp [he]
  have switch {F G : Submodule ℂ H} (h : F ≤ Gᗮ) : G ≤ Fᗮ := by
    intro z hz
    exact (F.mem_orthogonal _).mpr (fun w hw =>
      inner_eq_zero_symm.mp ((G.mem_orthogonal _).mp (h hw) z hz))
  have rev {F G : Submodule ℂ H} (h : F ≤ G) : Gᗮ ≤ Fᗮ := by
    intro z hz
    exact (F.mem_orthogonal _).mpr (fun w hw => (G.mem_orthogonal _).mp hz w (h hw))
  have bi (F : Submodule ℂ H) (hc : IsClosed (F : Set H)) : (Fᗮ)ᗮ = F := by
    haveI : IsClosed (F : Set H) := hc
    letI : CompleteSpace F := IsClosed.completeSpace_coe
    first | exact F.orthogonal_orthogonal | solve_by_elim | simp
  obtain ⟨L, hL⟩ := maxGood T ⊤ isClosed_univ s
  obtain ⟨A, hA⟩ := maxGood T.adjoint Lᗮ L.isClosed_orthogonal r
  have hLK : L ≤ Aᗮ := switch hA.1.2.2.1
  have hiK : Inv T Aᗮ := by
    intro z hz
    apply (A.mem_orthogonal _).mpr
    intro w hw
    rw [← T.adjoint_inner_left]
    exact (A.mem_orthogonal _).mp hz _ (hA.1.2.1 w hw)
  have hlt : L < Aᗮ := by
    apply lt_of_le_of_ne hLK
    intro he
    have hn := (cut L hL.1.1 hL.1.2.1).mp hL.1.2.2.2
    apply hn
    rw [he, bi A hA.1.1]
    exact hA.1.2.2.2
  refine ⟨L, Aᗮ, hL.1.1, A.isClosed_orthogonal, hL.1.2.1, hiK, hlt, ?_⟩
  intro M hMc hMi hLM hMK
  by_cases hg : Good s M
  · exact Or.inl (le_antisymm (hL.2 ⟨hMc, hMi, le_top, hg⟩ hLM) hLM)
  · have hg' : Good r Mᗮ := by
      by_contra hn
      exact hg ((cut M hMc hMi).mpr hn)
    have hi' : Inv T.adjoint Mᗮ := by
      intro z hz
      apply (M.mem_orthogonal _).mpr
      intro w hw
      rw [T.adjoint_inner_right]
      exact (M.mem_orthogonal _).mp hz _ (hMi w hw)
    have hback : Mᗮ ≤ A :=
      hA.2 ⟨M.isClosed_orthogonal, hi', rev hLM, hg'⟩ (switch hMK)
    have hh := rev hback
    rw [bi M hMc] at hh
    exact Or.inr (le_antisymm hMK hh)
```
