```lean
set_option maxHeartbeats 1000000 in
theorem notP_of_hilbert_core_polynomial_approximation
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hdim : ¬ FiniteDimensional ℂ X)
    (S A : X →L[ℂ] X) (J : X →L[ℂ] H)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hA : Function.Injective A) (hAS : ∀ x, A (S x) = S (A x))
    (hJ : DenseRange J) (b d : ℝ)
    (hb : ∀ x, ‖A x‖ ≤ b * ‖J x‖)
    (hd : ∀ x, ‖J (S x)‖ ≤ d * ‖J x‖)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : ℕ → ℂ), ∀ x : X,
      ‖J (A x - ∑ k ∈ Finset.range m, c k • ((S : X → X)^[k]) x)‖ ≤
        ε * ‖J x‖) :
    ¬ P := by
  classical
  have hJi : Function.Injective J := by
    intro x y h
    apply hA
    apply sub_eq_zero.mp
    have hh : ‖A x - A y‖ ≤ 0 := by
      simpa only [map_sub, h, sub_self, norm_zero, mul_zero] using hb (x - y)
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))

  have extendCore {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
      (F : X →L[ℂ] Y) (a : ℝ) (ha : ∀ x, ‖F x‖ ≤ a * ‖J x‖) :
      ∃ L : H →L[ℂ] Y, ∀ x, L (J x) = F x := by
    let D := LinearMap.range J.toLinearMap
    let e : X ≃ₗ[ℂ] D := LinearEquiv.ofInjective J.toLinearMap hJi
    let l : D →ₗ[ℂ] Y := F.toLinearMap.comp e.symm.toLinearMap
    let f := l.mkContinuous a (fun z => by
      obtain ⟨x, rfl⟩ := e.surjective z
      change ‖F (e.symm (e x))‖ ≤ a * ‖J x‖
      rw [e.symm_apply_apply]
      exact ha x)
    have hden : DenseRange D.subtypeL := by
      have hs : Set.range J ⊆ Set.range D.subtypeL := by
        rintro _ ⟨x, rfl⟩
        exact ⟨e x, rfl⟩
      exact fun y => closure_mono hs (hJ y)
    have hui : IsUniformInducing D.subtypeL := by
      change IsUniformInducing ((↑) : D → H)
      first | exact isUniformInducing_subtype_val | exact?
    refine ⟨f.extend D.subtypeL, fun x => ?_⟩
    calc
      f.extend D.subtypeL (D.subtypeL (e x)) = f (e x) := by
        first
        | exact f.extend_eq hden hui _
        | exact f.extend_eq D.subtypeL hden hui _
        | exact?
      _ = F x := by
        change F (e.symm (e x)) = F x
        rw [e.symm_apply_apply]

  obtain ⟨B, hBJ⟩ := extendCore A b hb
  obtain ⟨T, hTJ⟩ := extendCore (J.comp S) d hd
  change ∀ x, T (J x) = J (S x) at hTJ
  have hBT (y : H) : B (T y) = S (B y) := by
    have hs : Set.range J ⊆ {v : H | B (T v) = S (B v)} := by
      rintro _ ⟨x, rfl⟩
      change B (T (J x)) = S (B (J x))
      simp only [hTJ, hBJ, hAS]
    exact closure_minimal hs
      (isClosed_eq (B.continuous.comp T.continuous) (S.continuous.comp B.continuous))
      (hJ y)
  have hiter (k : ℕ) (x : X) :
      ((T : H → H)^[k]) (J x) = J (((S : X → X)^[k]) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T : H → H),
        Function.iterate_succ_apply' (S : X → X), ih, hTJ]

  have hmem (z : H) : J (B z) ∈ orbitClosure T z := by
    change J (B z) ∈ closure (orbitSpan T z : Set H)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let η := ε / (‖z‖ + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨m, c, hc⟩ := hp η hη
    let w (v : H) := ∑ k ∈ Finset.range m, c k • ((T : H → H)^[k]) v
    have hw : Continuous w := by
      dsimp only [w]
      first
      | exact continuous_finsetSum _ (fun k _ => continuous_const.smul (T.continuous.iterate k))
      | exact continuous_finset_sum _ (fun k _ => continuous_const.smul (T.continuous.iterate k))
      | fun_prop
    have hwJ (x : X) :
        w (J x) = J (∑ k ∈ Finset.range m, c k • ((S : X → X)^[k]) x) := by
      simp only [w, hiter, map_sum, map_smul]
    have hs : Set.range J ⊆ {v : H | ‖J (B v) - w v‖ ≤ η * ‖v‖} := by
      rintro _ ⟨x, rfl⟩
      change ‖J (B (J x)) - w (J x)‖ ≤ η * ‖J x‖
      rw [hBJ, hwJ, ← map_sub]
      exact hc x
    have herr : ‖J (B z) - w z‖ ≤ η * ‖z‖ := closure_minimal hs
      (isClosed_le ((J.continuous.comp B.continuous).sub hw).norm
        (continuous_const.mul continuous_norm)) (hJ z)
    have hlt : η * ‖z‖ < ε := calc
      η * ‖z‖ < η * (‖z‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hη
      _ = ε := div_mul_cancel₀ ε (by positivity : ‖z‖ + 1 ≠ 0)
    have hdist : dist (J (B z)) (w z) < ε := by
      rw [dist_eq_norm]
      exact herr.trans_lt hlt
    have hk (k : ℕ) : ((T : H → H)^[k]) z ∈ orbitSpan T z :=
      Submodule.subset_span ⟨k, rfl⟩
    refine ⟨w z, (orbitSpan T z).sum_mem (fun k _ => (orbitSpan T z).smul_mem _ (hk k)), ?_⟩
    first | exact hdist | simpa only [dist_comm] using hdist

  have hcyc (z : H) (hz : B z ≠ 0) : orbitClosure T z = ⊤ := by
    let M := orbitClosure T z
    let N := M.comap J.toLinearMap
    have hc : IsClosed (M : Set H) := orbitClosure_closed T z
    have hi : ∀ x ∈ N, S x ∈ N := by
      intro x hx
      change J (S x) ∈ M
      rw [← hTJ]
      exact orbitClosure_invariant T z hx
    rcases hS N (hc.preimage J.continuous) hi with he | he
    · have h : B z ∈ N := hmem z
      rw [he] at h
      exact (hz (by simpa using h)).elim
    · have hs : Set.range J ⊆ (M : Set H) := by
        rintro _ ⟨x, rfl⟩
        change x ∈ N
        rw [he]
        trivial
      exact le_antisymm le_top (fun y _ => closure_minimal hs hc (hJ y))

  -- B need not stay injective after completion. Use the adjoint on (ker B)ᗮ.
  let D := LinearMap.ker B.toLinearMap
  haveI : IsClosed (D : Set H) := B.isClosed_ker
  letI : CompleteSpace D := IsClosed.completeSpace_coe
  let K : Submodule ℂ H := Dᗮ
  haveI : IsClosed (K : Set H) := D.isClosed_orthogonal
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  have hK0 (z : K) (hz : B z = 0) : z = 0 := by
    have hh := (D.mem_orthogonal _).mp z.property (z : H) (show (z : H) ∈ D from hz)
    exact Subtype.ext (by simpa using hh)
  have hdimK : ¬ FiniteDimensional ℂ K := by
    intro hK
    letI : FiniteDimensional ℂ K := hK
    let L : K →ₗ[ℂ] X := B.toLinearMap.comp K.subtype
    have hsup : D ⊔ Dᗮ = ⊤ := by
      first | exact D.isCompl_orthogonal.sup_eq_top | exact D.sup_orthogonal_of_completeSpace | exact?
    have hr (x : X) : A x ∈ LinearMap.range L := by
      have hx : J x ∈ D ⊔ Dᗮ := by rw [hsup]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨v, hv⟩, ?_⟩
      change B v = A x
      rw [← hBJ, ← huv, map_add, show B u = 0 from hu, zero_add]
    let L' := A.toLinearMap.codRestrict (LinearMap.range L) hr
    have hi : Function.Injective L' :=
      fun x y h => hA (congrArg Subtype.val h)
    letI : FiniteDimensional ℂ (LinearMap.range L) := by
      first | infer_instance | exact Module.Finite.of_surjective L.rangeRestrict L.rangeRestrict_surjective
    apply hdim
    first | exact FiniteDimensional.of_injective L' hi | exact Module.Finite.of_injective L' hi
  have hstar (z : K) : T.adjoint (z : H) ∈ K := by
    apply (D.mem_orthogonal _).mpr
    intro u hu
    rw [T.adjoint_inner_right]
    apply (D.mem_orthogonal _).mp z.property
    change B (T u) = 0
    rw [hBT, show B u = 0 from hu, map_zero]
  let R : K →L[ℂ] K :=
    { toFun := fun z => ⟨T.adjoint z, hstar z⟩
      map_add' := fun u v => Subtype.ext (map_add T.adjoint (u : H) (v : H))
      map_smul' := fun c u => Subtype.ext (map_smul T.adjoint c (u : H))
      cont := by fun_prop }
  intro hP
  obtain ⟨M, hclosed, hbot, htop, hinv⟩ := hP K hdimK R
  haveI : IsClosed (M : Set K) := hclosed
  letI : CompleteSpace M := IsClosed.completeSpace_coe
  have pick (U : Submodule ℂ K) (hu : U ≠ ⊥) : ∃ z ∈ U, z ≠ (0 : K) := by
    by_contra! hh
    apply hu
    exact le_antisymm (fun z hz => by simpa using hh z hz) bot_le
  obtain ⟨z, hz, hz0⟩ := pick Mᗮ (fun h => htop (Submodule.orthogonal_eq_bot_iff.mp h))
  obtain ⟨w, hw, hw0⟩ := pick M hbot
  have hc := hcyc (z : H) (fun h => hz0 (hK0 z h))
  have hpow (n : ℕ) : ((R : K → K)^[n]) w ∈ M := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ ih
  have hpair (n : ℕ) (x : H) :
      inner ℂ ((((R : K → K)^[n]) w : K) : H) x =
        inner ℂ (w : H) (((T : H → H)^[n]) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (R : K → K), Function.iterate_succ_apply (T : H → H)]
      change inner ℂ (T.adjoint _) x = _
      rw [T.adjoint_inner_left]
      exact ih (T x)
  let f := (InnerProductSpace.toDual ℂ H) (w : H)
  have hf : orbitClosure T (z : H) ≤ LinearMap.ker f.toLinearMap := by
    apply orbitClosure_le_of_iterates_mem T (z : H) _ f.isClosed_ker
    intro n
    change inner ℂ (w : H) (((T : H → H)^[n]) (z : H)) = 0
    rw [← hpair]
    exact (M.mem_orthogonal _).mp hz _ (hpow n)
  rw [hc] at hf
  have hh : inner ℂ (w : H) (w : H) = 0 :=
    hf (show (w : H) ∈ (⊤ : Submodule ℂ H) from trivial)
  exact hw0 (Subtype.ext (by simpa using hh))
```
