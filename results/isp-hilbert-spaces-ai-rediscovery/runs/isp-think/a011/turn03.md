```lean
/-- Transfer to the compression on `(ker B)ᗮ`. Neither factor needs to be
injective. The approximating operators only need to approximate `JB` pointwise
on `J(X)`, and can depend on the point, provided their norms have a common bound. -/
theorem notP_of_bounded_local_hilbert_transfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hdim : ¬ FiniteDimensional ℂ X)
    (S : X →L[ℂ] X) (T : H →L[ℂ] H)
    (J : X →L[ℂ] H) (B : H →L[ℂ] X)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hJ : DenseRange J) (hA : B.comp J ≠ 0)
    (hJS : ∀ x, J (S x) = T (J x))
    (hBT : ∀ y, B (T y) = S (B y))
    (C : ℝ) (hC : 0 ≤ C)
    (happrox : ∀ (x : X) (ε : ℝ), 0 < ε → ∃ D : H →L[ℂ] H,
      ‖D‖ ≤ C ∧ (∀ y, D y ∈ orbitClosure T y) ∧
      ‖D (J x) - J (B (J x))‖ < ε) : ¬ P := by
  classical
  let F := J.comp B
  have local_mem (y : H) : F y ∈ orbitClosure T y := by
    have hc : F y ∈ closure (orbitClosure T y : Set H) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      let δ := ε / (2 * (C + ‖F‖ + 1))
      have hden : 0 < C + ‖F‖ + 1 := by linarith [norm_nonneg F]
      have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hden)
      obtain ⟨z, ⟨x, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp (hJ y) δ hδ
      have hd : ‖y - J x‖ < δ := by
        rw [← dist_eq_norm]
        first | exact hz | rwa [dist_comm]
      obtain ⟨D, hD, hmem, herr⟩ := happrox x (ε / 2) (half_pos hε)
      have herr' : ‖D (J x) - F (J x)‖ < ε / 2 := herr
      have hsum : D y - F y =
          D (y - J x) + (D (J x) - F (J x)) - F (y - J x) := by
        simp only [map_sub]
        abel
      have hsmall : (C + ‖F‖) * ‖y - J x‖ < ε / 2 := calc
        _ ≤ (C + ‖F‖ + 1) * ‖y - J x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + ‖F‖ + 1) * δ := mul_lt_mul_of_pos_left hd hden
        _ = ε / 2 := by dsimp [δ]; field_simp [hden.ne']
      have hdy : ‖D (y - J x)‖ ≤ C * ‖y - J x‖ :=
        (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
      have hlt : dist (D y) (F y) < ε := by
        rw [dist_eq_norm, hsum]
        have h₁ := norm_sub_le (D (y - J x) + (D (J x) - F (J x))) (F (y - J x))
        have h₂ := norm_add_le (D (y - J x)) (D (J x) - F (J x))
        linarith [F.le_opNorm (y - J x)]
      refine ⟨D y, hmem y, ?_⟩
      first | exact hlt | rwa [dist_comm]
    rwa [(orbitClosure_closed T y).closure_eq] at hc

  have kerA : LinearMap.ker (B.comp J).toLinearMap = ⊥ := by
    rcases hS _ (B.comp J).isClosed_ker (by
      intro x hx
      change B (J x) = 0 at hx
      change B (J (S x)) = 0
      rw [hJS, hBT, hx, map_zero]) with h | h
    · exact h
    · exfalso
      apply hA
      ext x
      have hx : x ∈ LinearMap.ker (B.comp J).toLinearMap := by rw [h]; trivial
      exact hx
  have hinj : Function.Injective (B.comp J) := LinearMap.ker_eq_bot.mp kerA

  let K := LinearMap.ker B.toLinearMap
  let L := Kᗮ
  letI : IsClosed (K : Set H) := B.isClosed_ker
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  letI : IsClosed (L : Set H) := K.isClosed_orthogonal
  letI : CompleteSpace L := IsClosed.completeSpace_coe
  let R : H →L[ℂ] K := by
    first | exact K.orthogonalProjectionOnto | exact K.orthogonalProjection
  let W := ContinuousLinearMap.id ℂ H - K.subtypeL.comp R
  have hWL (x : H) : W x ∈ L := by
    change x - (R x : H) ∈ Kᗮ
    dsimp only [R]
    first
    | exact K.sub_starProjection_mem_orthogonal x
    | exact K.sub_orthogonalProjectionOnto_mem_orthogonal x
    | exact K.sub_orthogonalProjection_mem_orthogonal x
    | exact?
  let Q : H →L[ℂ] L := W.codRestrict L hWL
  have hBQ (x : H) : B (Q x : H) = B x := by
    change B (x - (R x : H)) = B x
    have hz : B (R x : H) = 0 := (R x).property
    rw [map_sub, hz, sub_zero]
  have separate {v w : L} (h : B (v : H) = B (w : H)) : v = w := by
    have hk : (v : H) - (w : H) ∈ K := by
      change B _ = 0
      rw [map_sub, h, sub_self]
    have hl := L.sub_mem v.property w.property
    have hh := (K.mem_orthogonal _).mp hl _ hk
    apply Subtype.ext
    apply sub_eq_zero.mp
    simpa using hh
  have hQid (v : L) : Q (v : H) = v := separate (hBQ _)
  let T' : L →L[ℂ] L := Q.comp (T.comp L.subtypeL)
  have hQT (x : H) : Q (T x) = T' (Q x) := by
    apply separate
    change B (Q (T x) : H) = B (Q (T (Q x : H)) : H)
    simp only [hBQ, hBT]
  have hdimL : ¬ FiniteDimensional ℂ L := by
    intro hf
    letI : FiniteDimensional ℂ L := hf
    apply hdim
    apply FiniteDimensional.of_injective (Q.comp J).toLinearMap
    intro x y h
    apply hinj
    change Q (J x) = Q (J y) at h
    simpa only [ContinuousLinearMap.comp_apply, hBQ] using
      congrArg (fun z : L => B (z : H)) h

  intro hP
  obtain ⟨M, hc, hb, ht, hi⟩ := hP L hdimL T'
  let N := M.comap Q.toLinearMap
  have hcN : IsClosed (N : Set H) := hc.preimage Q.continuous
  have hiN (y : H) (hy : y ∈ N) : T y ∈ N := by
    change Q (T y) ∈ M
    rw [hQT]
    exact hi _ hy
  let V := N.comap J.toLinearMap
  rcases hS V (hcN.preimage J.continuous) (by
    intro x hx
    change J (S x) ∈ N
    rw [hJS]
    exact hiN _ hx) with hV | hV
  · apply hb
    refine le_antisymm ?_ bot_le
    intro v hv
    have hvN : (v : H) ∈ N := by change Q (v : H) ∈ M; rwa [hQid]
    have hpre : B (v : H) ∈ V :=
      orbitClosure_le_of_invariant T (v : H) N hcN hiN hvN (local_mem _)
    rw [hV] at hpre
    have hvz : v = 0 := separate (by simpa using hpre)
    simpa [hvz]
  · apply ht
    refine le_antisymm le_top ?_
    have hr : Set.range J ⊆ (N : Set H) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ V := by rw [hV]; trivial
      exact hx
    intro v _
    have hv : (v : H) ∈ N := closure_minimal hr hcN (hJ (v : H))
    change Q (v : H) ∈ M at hv
    rwa [hQid] at hv
```
