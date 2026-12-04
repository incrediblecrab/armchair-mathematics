```lean
open Filter Topology in
/-- A counterexample transfer test stated entirely on the source space.
Only the observation map `J` is supplied: both the Hilbert-space operator and
the map back to `X` are constructed. The polynomial estimate is in the
observed norm and must hold uniformly in `x`. -/
theorem notP_of_observed_polynomial_approximation
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hdim : ¬ FiniteDimensional ℂ X)
    (S A : X →L[ℂ] X) (J : X →L[ℂ] H) (hJ : DenseRange J)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hA : A ≠ 0) (hAS : ∀ x, A (S x) = S (A x))
    (L K : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hstable : ∀ x, ‖J (S x)‖ ≤ L * ‖J x‖)
    (hcontrol : ∀ x, ‖A x‖ ≤ K * ‖J x‖)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ p : Polynomial ℂ, ∀ x : X,
      ‖J ((∑ k ∈ p.support, p.coeff k • ((S : X → X)^[k]) x) - A x)‖ ≤
        ε * ‖J x‖) : ¬ P := by
  classical
  have liftMap {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
      (V : X →L[ℂ] Y) (c : ℝ) (hc : 0 ≤ c)
      (hV : ∀ x, ‖V x‖ ≤ c * ‖J x‖) :
      ∃ B : H →L[ℂ] Y, ∀ x, B (J x) = V x := by
    let R := LinearMap.range (J.toLinearMap.prod V.toLinearMap)
    let G := R.topologicalClosure
    have hclosed : IsClosed (G : Set (H × Y)) := isClosed_closure
    have hpair (x : X) : (J x, V x) ∈ G :=
      subset_closure (show (J x, V x) ∈ (R : Set (H × Y)) from ⟨x, rfl⟩)
    have hbnd : (G : Set (H × Y)) ⊆ {w | ‖w.2‖ ≤ c * ‖w.1‖} := by
      change closure (R : Set (H × Y)) ⊆ _
      refine closure_minimal ?_
        (isClosed_le continuous_snd.norm (continuous_const.mul continuous_fst.norm))
      rintro _ ⟨x, rfl⟩
      exact hV x
    have total (y : H) : ∃ z : Y, (y, z) ∈ G := by
      obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hJ y)
      have hr (n : ℕ) : ∃ x : X, J x = v n := hv n
      choose u hu using hr
      have hcu : CauchySeq (fun n => V (u n)) := by
        apply Metric.cauchySeq_iff.mpr
        intro ε hε
        have hd : 0 < c + 1 := by linarith
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq
          (ε / (c + 1)) (div_pos hε hd)
        have bound (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) :
            dist (V (u i)) (V (u j)) < ε := by
          have hh : dist (v i) (v j) < ε / (c + 1) := by
            first | exact hN i hi j hj | exact hN i j hi hj
          calc
            dist (V (u i)) (V (u j)) = ‖V (u i - u j)‖ := by
              rw [dist_eq_norm, map_sub]
            _ ≤ c * ‖J (u i - u j)‖ := hV _
            _ = c * dist (v i) (v j) := by rw [map_sub, hu, hu, dist_eq_norm]
            _ ≤ dist (v i) (v j) * (c + 1) := by nlinarith [dist_nonneg (v i) (v j)]
            _ < ε := (lt_div_iff₀ hd).mp hh
        refine ⟨N, ?_⟩
        first
        | exact fun i hi j hj => bound i j hi hj
        | exact fun i j hi hj => bound i j hi hj
      obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcu
      have hp : Tendsto (fun n => (v n, V (u n))) atTop (𝓝 (y, z)) := by
        first | exact ht.prodMk_nhds hz | exact ht.prod_mk_nhds hz
      refine ⟨z, hclosed.mem_of_tendsto hp (Eventually.of_forall ?_)⟩
      intro n
      change (v n, V (u n)) ∈ G
      rw [← hu n]
      exact hpair _
    choose f hf using total
    have uniq {y : H} {a b : Y} (ha : (y, a) ∈ G) (hb : (y, b) ∈ G) : a = b := by
      have h : ‖a - b‖ ≤ c * ‖y - y‖ := hbnd (G.sub_mem ha hb)
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))
    let fL : H →ₗ[ℂ] Y :=
      { toFun := f
        map_add' := fun x y => uniq (hf _) (G.add_mem (hf x) (hf y))
        map_smul' := fun a x => uniq (hf _) (G.smul_mem a (hf x)) }
    exact ⟨fL.mkContinuous c (fun y => hbnd (hf y)), fun x => uniq (hf _) (hpair x)⟩

  obtain ⟨T, hT⟩ := liftMap (J.comp S) L hL hstable
  obtain ⟨B, hB⟩ := liftMap A K hK hcontrol
  have hTJ (x : X) : T (J x) = J (S x) := hT x
  have hBT (y : H) : B (T y) = S (B y) := by
    have hr : Set.range J ⊆ {z : H | B (T z) = S (B z)} := by
      rintro _ ⟨x, rfl⟩
      change B (T (J x)) = S (B (J x))
      simp only [hTJ, hB, hAS]
    exact closure_minimal hr
      (isClosed_eq (B.continuous.comp T.continuous) (S.continuous.comp B.continuous)) (hJ y)
  have iter (n : ℕ) (x : X) :
      ((T : H → H)^[n]) (J x) = J (((S : X → X)^[n]) x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (T : H → H), Function.iterate_succ_apply' (S : X → X),
        ih, hTJ]
  have local_mem (y : H) : J (B y) ∈ orbitClosure T y := by
    have hm : J (B y) ∈ closure (orbitClosure T y : Set H) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      let δ := ε / (‖y‖ + 1)
      have hden : 0 < ‖y‖ + 1 := by positivity
      have hδ : 0 < δ := div_pos hε hden
      obtain ⟨p, hp⟩ := happrox δ hδ
      let D (z : H) := ∑ k ∈ p.support, p.coeff k • ((T : H → H)^[k]) z
      have cont (s : Finset ℕ) :
          Continuous (fun z : H => ∑ k ∈ s, p.coeff k • ((T : H → H)^[k]) z) := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using
            (continuous_const : Continuous (fun _ : H => (0 : H)))
        | @insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          exact ((T.continuous.iterate k).const_smul _).add ih
      have hr : Set.range J ⊆ {z : H | ‖D z - J (B z)‖ ≤ δ * ‖z‖} := by
        rintro _ ⟨x, rfl⟩
        change ‖D (J x) - J (B (J x))‖ ≤ δ * ‖J x‖
        simpa only [D, iter, hB, map_sub, map_sum, map_smul] using hp x
      have hd : ‖D y - J (B y)‖ ≤ δ * ‖y‖ :=
        closure_minimal hr (isClosed_le
          (((cont p.support).sub (J.continuous.comp B.continuous)).norm)
          (continuous_const.mul continuous_norm)) (hJ y)
      have ht : δ * ‖y‖ < ε := calc
        _ < δ * (‖y‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
        _ = ε := div_mul_cancel₀ _ hden.ne'
      have hdist : dist (D y) (J (B y)) < ε := by
        simpa only [dist_eq_norm] using hd.trans_lt ht
      refine ⟨D y, (orbitClosure T y).sum_mem (fun k _ =>
        (orbitClosure T y).smul_mem _ (iterate_mem_orbitClosure T y k)), ?_⟩
      first | exact hdist | rwa [dist_comm]
    rwa [(orbitClosure_closed T y).closure_eq] at hm

  have kerA : LinearMap.ker A.toLinearMap = ⊥ := by
    rcases hS _ A.isClosed_ker (by
      intro x hx
      change A x = 0 at hx
      change A (S x) = 0
      rw [hAS, hx, map_zero]) with h | h
    · exact h
    · exfalso
      apply hA
      ext x
      have hx : x ∈ LinearMap.ker A.toLinearMap := by rw [h]; trivial
      exact hx
  have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp kerA
  let Z := LinearMap.ker B.toLinearMap
  let E := Zᗮ
  letI : IsClosed (Z : Set H) := B.isClosed_ker
  letI : CompleteSpace Z := IsClosed.completeSpace_coe
  letI : IsClosed (E : Set H) := Z.isClosed_orthogonal
  letI : CompleteSpace E := IsClosed.completeSpace_coe
  let R : H →L[ℂ] Z := Z.orthogonalProjectionOnto
  let W := ContinuousLinearMap.id ℂ H - Z.subtypeL.comp R
  have hWE (x : H) : W x ∈ E := Z.sub_starProjection_mem_orthogonal x
  let Q : H →L[ℂ] E := W.codRestrict E hWE
  have hBQ (x : H) : B (Q x : H) = B x := by
    change B (x - (R x : H)) = B x
    have hz : B (R x : H) = 0 := (R x).property
    rw [map_sub, hz, sub_zero]
  have sep {v w : E} (h : B (v : H) = B (w : H)) : v = w := by
    have hz : (v : H) - (w : H) ∈ Z := by
      change B _ = 0
      rw [map_sub, h, sub_self]
    have he := E.sub_mem v.property w.property
    have hh := (Z.mem_orthogonal _).mp he _ hz
    apply Subtype.ext
    apply sub_eq_zero.mp
    simpa using hh
  have hQid (v : E) : Q (v : H) = v := sep (hBQ _)
  let T' : E →L[ℂ] E := Q.comp (T.comp E.subtypeL)
  have hQT (x : H) : Q (T x) = T' (Q x) := by
    apply sep
    change B (Q (T x) : H) = B (Q (T (Q x : H)) : H)
    simp only [hBQ, hBT]
  have hdimE : ¬ FiniteDimensional ℂ E := by
    intro hf
    letI : FiniteDimensional ℂ E := hf
    apply hdim
    apply FiniteDimensional.of_injective (Q.comp J).toLinearMap
    intro x y heq
    apply hinj
    change Q (J x) = Q (J y) at heq
    simpa only [hBQ, hB] using congrArg (fun z : E => B (z : H)) heq

  intro hP
  obtain ⟨M, hc, hb, ht, hi⟩ := hP E hdimE T'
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
    rw [← hTJ]
    exact hiN _ hx) with hV | hV
  · apply hb
    refine le_antisymm ?_ bot_le
    intro v hv
    have hvN : (v : H) ∈ N := by change Q (v : H) ∈ M; rwa [hQid]
    have hpre : B (v : H) ∈ V :=
      orbitClosure_le_of_invariant T (v : H) N hcN hiN hvN (local_mem _)
    rw [hV] at hpre
    have hvz : v = 0 := sep (by simpa using hpre)
    simp [hvz]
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
