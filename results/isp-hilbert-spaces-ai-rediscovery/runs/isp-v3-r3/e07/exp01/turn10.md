```lean
abbrev ShiftSeq (E : Type) [NormedAddCommGroup E] := ↥(lp (fun _ : ℕ => E) 2)

theorem shift_mem_iff {E : Type} [NormedAddCommGroup E] (v : ℕ → E) :
    Memℓp v 2 ↔ Summable (fun n => ‖v n‖ ^ 2) := by
  simpa using (memℓp_gen_iff (p := 2) (f := v) (by norm_num))

theorem shift_norm_sq {E : Type} [NormedAddCommGroup E] (v : ShiftSeq E) :
    ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v)

noncomputable def backwardShift (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ShiftSeq E →L[ℂ] ShiftSeq E := by
  let L : ShiftSeq E →ₗ[ℂ] ShiftSeq E :=
    { toFun := fun v => ⟨fun n => v (n + 1), (shift_mem_iff _).mpr
          (((shift_mem_iff _).mp v.property).comp_injective Nat.succ_injective)⟩
      map_add' := fun _ _ => by apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  apply L.mkContinuous 1
  intro v
  have ha := (shift_mem_iff _).mp v.property
  have h : ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [shift_norm_sq, shift_norm_sq v, ha.tsum_eq_zero_add]
    change (∑' n : ℕ, ‖v (n + 1)‖ ^ 2) ≤ ‖v 0‖ ^ 2 + _
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [one_mul]
  nlinarith [norm_nonneg (L v), norm_nonneg v]

theorem shift_graph_energy
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) (hS : ‖S‖ ≤ 1 / 2) (x : E) :
    let a := fun n : ℕ => ‖(S ^ n) x‖ ^ 2
    Summable a ∧ ‖x‖ ^ 2 ≤ (∑' n : ℕ, a n) ∧
      (∑' n : ℕ, a n) ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2 ∧
      (∑' n : ℕ, a (n + 1)) ≤ (1 / 4 : ℝ) * (∑' n : ℕ, a n) := by
  let a := fun n : ℕ => ‖(S ^ n) x‖ ^ 2
  change Summable a ∧ _ ∧ _ ∧ _
  have hstep (n : ℕ) : a (n + 1) ≤ (1 / 4 : ℝ) * a n := by
    have hn : ‖S ((S ^ n) x)‖ ≤ (1 / 2 : ℝ) * ‖(S ^ n) x‖ :=
      (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    dsimp only [a]
    rw [pow_succ' S n]
    change ‖S ((S ^ n) x)‖ ^ 2 ≤ _
    calc
      _ ≤ ((1 / 2 : ℝ) * ‖(S ^ n) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := by ring
  have hdom (n : ℕ) : a n ≤ (1 / 4 : ℝ) ^ n * ‖x‖ ^ 2 := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      calc
        a (n + 1) ≤ (1 / 4 : ℝ) * a n := hstep n
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ' (1 / 4 : ℝ) n]; ring
  have hg := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hmaj : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n * ‖x‖ ^ 2)
      ((4 / 3 : ℝ) * ‖x‖ ^ 2) := by
    convert hg.mul_right (‖x‖ ^ 2) using 1 <;> norm_num
  have ha : Summable a :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hdom hmaj.summable
  have ht : Summable (fun n : ℕ => a (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hstep (ha.mul_left (1 / 4 : ℝ))
  refine ⟨ha, ?_, ?_, ?_⟩
  · calc
      ‖x‖ ^ 2 = a 0 := by simp [a]
      _ ≤ a 0 + (∑' n : ℕ, a (n + 1)) :=
        le_add_of_nonneg_right (tsum_nonneg fun n => sq_nonneg _)
      _ = ∑' n : ℕ, a n := ha.tsum_eq_zero_add.symm
  · exact (ha.tsum_le_tsum hdom hmaj.summable).trans_eq hmaj.tsum_eq
  · exact (ht.tsum_le_tsum hstep (ha.mul_left (1 / 4 : ℝ))).trans_eq
      (ha.hasSum.mul_left (1 / 4 : ℝ)).tsum_eq

theorem shift_graph_model
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : H ≃ₗᵢ[ℂ] E) (S : H →L[ℂ] H) (hS : ‖S‖ ≤ 1 / 2) :
    ∃ (J : H →L[ℂ] ShiftSeq E) (R : ShiftSeq E →L[ℂ] H),
      (∀ x, R (J x) = x) ∧ (∀ x, backwardShift E (J x) = J (S x)) ∧
      (∀ x, ‖x‖ ^ 2 ≤ ‖J x‖ ^ 2 ∧ ‖J x‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2) ∧
      (∀ x, ‖backwardShift E (J x)‖ ≤ (1 / 2 : ℝ) * ‖J x‖) ∧
      IsClosed (LinearMap.range J.toLinearMap : Set (ShiftSeq E)) := by
  let L : H →ₗ[ℂ] ShiftSeq E :=
    { toFun := fun x => ⟨fun n => e ((S ^ n) x), (shift_mem_iff _).mpr (by
          simpa only [e.norm_map] using (shift_graph_energy S hS x).1)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        change e ((S ^ n) (x + y)) = e ((S ^ n) x) + e ((S ^ n) y)
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext n
        change e ((S ^ n) (c • x)) = c • e ((S ^ n) x)
        simp }
  have energy (x : H) : ‖L x‖ ^ 2 = ∑' n : ℕ, ‖(S ^ n) x‖ ^ 2 := by
    rw [shift_norm_sq]
    exact tsum_congr fun n => by change ‖e _‖ ^ 2 = _; rw [e.norm_map]
  have bounds (x : H) :
      ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2 ∧ ‖L x‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2 := by
    rw [energy]
    exact ⟨(shift_graph_energy S hS x).2.1, (shift_graph_energy S hS x).2.2.1⟩
  let J := L.mkContinuous 2 (fun x => by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [(bounds x).2, sq_nonneg ‖x‖])
  let R := e.symm.toLinearIsometry.toContinuousLinearMap.comp
    (lp.evalCLM ℂ (fun _ : ℕ => E) 2 0)
  have left (x : H) : R (J x) = x := by
    change e.symm (e ((S ^ 0) x)) = x
    simp
  refine ⟨J, R, left, ?_, bounds, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext n
    change e ((S ^ (n + 1)) x) = e ((S ^ n) (S x))
    rw [pow_succ S n]
    rfl
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have ht : ‖backwardShift E (J x)‖ ^ 2 = ∑' n : ℕ, ‖(S ^ (n + 1)) x‖ ^ 2 := by
      rw [shift_norm_sq]
      exact tsum_congr fun n => by change ‖e _‖ ^ 2 = _; rw [e.norm_map]
    change ‖backwardShift E (J x)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖L x‖) ^ 2
    rw [ht, mul_pow, energy]
    convert (shift_graph_energy S hS x).2.2.2 using 1 <;> norm_num
  · have hr : (LinearMap.range J.toLinearMap : Set (ShiftSeq E)) =
        {y | J (R y) = y} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact congrArg J (left x)
      · intro hy
        exact ⟨R y, hy⟩
    rw [hr]
    exact isClosed_eq (J.continuous.comp R.continuous) continuous_id

theorem shift_coefficient_model
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hdim : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] ShiftSeq ℂ) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have far {i j : w} (h : i ≠ j) : 1 ≤ dist (b i) (b j) := by
    have hs : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ)]
      simp [b.orthonormal.1, b.orthonormal.2 h] <;> norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  have near (i : w) : ∃ n : ℕ, dist (b i) (d n) < 1 / 3 := by
    obtain ⟨n, hn⟩ := (Metric.denseRange_iff.mp hd) (b i) (1 / 3) (by norm_num)
    exact ⟨n, by first | exact hn | simpa only [dist_comm] using hn⟩
  choose k hk using near
  have kinj : Function.Injective k := by
    intro i j heq
    by_contra hij
    have hi := hk i
    rw [heq] at hi
    have hj := hk j
    rw [dist_comm] at hj
    linarith [far hij, dist_triangle (b i) (d (k j)) (b j)]
  haveI : Countable w := kinj.countable
  haveI : Infinite w := by
    rcases finite_or_infinite w with hf | hi
    · letI : Fintype w := Fintype.ofFinite w
      exact False.elim (hdim (Module.Finite.of_basis b.toOrthonormalBasis.toBasis))
    · exact hi
  let q : ℕ ≃ w := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := w))
  have hr : Set.range (fun n : ℕ => b (q n)) = Set.range b := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨q n, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨q.symm i, congrArg b (q.apply_symm_apply i)⟩
  have ho : Orthonormal ℂ (fun n : ℕ => b (q n)) :=
    b.orthonormal.comp q q.injective
  apply Nonempty.intro
  apply HilbertBasis.repr
  apply HilbertBasis.mk ho
  rw [hr, b.dense_span]

theorem shift_separable
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (ShiftSeq E) := by
  classical
  let F (s : Finset ℕ) (d : ℕ → E) : ShiftSeq E :=
    ∑ i ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => E) 2 i) (d i)
  have hc (s : Finset ℕ) : Continuous (F s) := by
    dsimp only [F]
    fun_prop
  let U := ⋃ s : Finset ℕ, Set.range (F s)
  have hs : TopologicalSpace.IsSeparable U := by
    apply TopologicalSpace.isSeparable_iUnion.mpr
    intro s
    have h := (TopologicalSpace.isSeparable_univ_iff.mpr
      (inferInstance : TopologicalSpace.SeparableSpace (ℕ → E))).image (hc s)
    simpa only [Set.image_univ] using h
  have hall : closure U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    apply mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) v)
    apply Filter.Eventually.of_forall
    intro s
    exact Set.mem_iUnion.mpr ⟨s, ⟨fun i => v i, rfl⟩⟩
  exact TopologicalSpace.isSeparable_univ_iff.mp (hall ▸ hs.closure)

def ShiftMinimal {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ (∀ x ∈ M, B x ∈ M) ∧
    ∀ N : Submodule ℂ H, N ≤ M → IsClosed (N : Set H) → N ≠ ⊥ →
      (∀ x ∈ N, B x ∈ N) → N = M

def ShiftEigenline {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∃ (x : H) (c : ℂ), x ≠ 0 ∧ B x = c • x ∧ M = ℂ ∙ x

theorem shift_minimal_eigenline_of_P
    (hP : P) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) (hm : ShiftMinimal B M) :
    ShiftEigenline B M := by
  classical
  obtain ⟨hc, hn, hi, hmin⟩ := hm
  haveI : IsClosed (M : Set H) := hc
  haveI : CompleteSpace M := IsClosed.completeSpace_coe
  haveI : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hn
  let A : M →L[ℂ] M := B.restrict hi
  haveI : FiniteDimensional ℂ M := by
    by_contra hd
    obtain ⟨K, hKc, hKn, hKt, hKi⟩ := hP M hd A
    let N := K.map M.subtype
    have memN (v : M) : (v : H) ∈ N ↔ v ∈ K := by
      constructor
      · rintro ⟨w, hw, hwv⟩
        exact (Subtype.ext hwv : w = v) ▸ hw
      · intro hv
        exact ⟨v, hv, rfl⟩
    have hNc : IsClosed (N : Set H) :=
      hc.isClosedEmbedding_subtypeVal.isClosedMap (K : Set M) hKc
    have hNn : N ≠ ⊥ := by
      intro he
      apply hKn
      refine le_antisymm ?_ bot_le
      intro v hv
      have hh := (memN v).mpr hv
      rw [he] at hh
      exact (Subtype.ext (show (v : H) = 0 from hh) : v = 0)
    have hNi : ∀ x ∈ N, B x ∈ N := by
      rintro x ⟨v, hv, rfl⟩
      exact (memN (A v)).mpr (hKi v hv)
    have he := hmin N (M.map_subtype_le K) hNc hNn hNi
    apply hKt
    apply top_unique
    intro v _
    apply (memN v).mp
    rw [he]
    exact v.property
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue A.toLinearMap
  obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
  have hv0 : (v : H) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have heig : B (v : H) = c • (v : H) :=
    congrArg (fun y : M => (y : H)) hv.apply_eq_smul
  let L : Submodule ℂ H := ℂ ∙ (v : H)
  have hvL : (v : H) ∈ L := Submodule.subset_span (by simp)
  have hLn : L ≠ ⊥ := by
    intro he
    rw [he] at hvL
    exact hv0 hvL
  have hLM : L ≤ M := by
    apply Submodule.span_le.mpr
    simpa using v.property
  have hLi : ∀ x ∈ L, B x ∈ L := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, heig]
    exact L.smul_mem a (L.smul_mem c hvL)
  exact ⟨v, c, hv0, heig, (hmin L hLM L.isClosed_of_finiteDimensional hLn hLi).symm⟩

theorem shift_rescale {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ 1 / 2 ∧ ∀ K : Submodule ℂ H,
      (∀ x ∈ K, S x ∈ K) ↔ (∀ x ∈ K, T x ∈ K) := by
  let a : ℝ := (2 * (‖T‖ + 1))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨(a : ℂ) • T, ?_, fun K => ⟨?_, ?_⟩⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    dsimp [a]
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · intro hs x hx
    have h := K.smul_mem (a : ℂ)⁻¹ (hs x hx)
    change (a : ℂ)⁻¹ • ((a : ℂ) • T x) ∈ K at h
    rw [← mul_smul, inv_mul_cancel₀ hc, one_smul] at h
    exact h
  · intro ht x hx
    exact K.smul_mem (a : ℂ) (ht x hx)

theorem shift_graph_counterexample
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hd : ¬ FiniteDimensional ℂ H) (S : H →L[ℂ] H) (B : E →L[ℂ] E)
    (J : H →L[ℂ] E) (R : E →L[ℂ] H)
    (hleft : ∀ x, R (J x) = x) (hinter : ∀ x, B (J x) = J (S x))
    (hclosed : IsClosed (LinearMap.range J.toLinearMap : Set E))
    (hbound : ∀ x, ‖B (J x)‖ ≤ (1 / 2 : ℝ) * ‖J x‖)
    (hno : ¬ ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ x ∈ K, S x ∈ K) :
    ∃ (M : Submodule ℂ E) (hm : ShiftMinimal B M),
      ‖B.restrict hm.2.2.1‖ ≤ 1 / 2 ∧ ¬ ShiftEigenline B M := by
  let M := LinearMap.range J.toLinearMap
  have noline (v : E) (hle : M ≤ ℂ ∙ v) : False := by
    let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (R v)
    apply hd (FiniteDimensional.of_surjective L.toLinearMap ?_)
    intro x
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hle (show J x ∈ M from ⟨x, rfl⟩))
    refine ⟨a, ?_⟩
    change a • R v = x
    rw [← R.map_smul, ha, hleft]
  have hn : M ≠ ⊥ := fun he => noline 0 (he ▸ bot_le)
  have hi : ∀ y ∈ M, B y ∈ M := by
    rintro y ⟨x, rfl⟩
    exact ⟨S x, (hinter x).symm⟩
  have hm : ShiftMinimal B M := by
    refine ⟨hclosed, hn, hi, ?_⟩
    intro N hNM hNc hNn hNi
    let K := N.comap J.toLinearMap
    have hKc : IsClosed (K : Set H) := hNc.preimage J.continuous
    have hKi : ∀ x ∈ K, S x ∈ K := by
      intro x hx
      change J (S x) ∈ N
      rw [← hinter]
      exact hNi _ hx
    have hKn : K ≠ ⊥ := by
      intro he
      apply hNn
      apply le_antisymm _ bot_le
      intro y hy
      obtain ⟨x, rfl⟩ := hNM hy
      have hx : x ∈ K := hy
      rw [he] at hx
      have hz : x = 0 := hx
      simp [hz]
    have hKt : K = ⊤ := by
      by_contra h
      exact hno ⟨K, hKc, hKn, h, hKi⟩
    apply le_antisymm hNM
    rintro y ⟨x, rfl⟩
    change x ∈ K
    rw [hKt]
    trivial
  refine ⟨M, hm, (B.restrict hm.2.2.1).opNorm_le_bound (by norm_num) ?_, ?_⟩
  · rintro ⟨y, x, rfl⟩
    exact hbound x
  · rintro ⟨v, _, _, _, he⟩
    exact noline v he.le

theorem P_iff_fixed_backward_shift :
    P ↔ ∀ (M : Submodule ℂ (ShiftSeq (ShiftSeq ℂ)))
      (hm : ShiftMinimal (backwardShift (ShiftSeq ℂ)) M),
      ‖(backwardShift (ShiftSeq ℂ)).restrict hm.2.2.1‖ ≤ 1 / 2 →
        ShiftEigenline (backwardShift (ShiftSeq ℂ)) M := by
  constructor
  · intro hP M hm _
    letI : TopologicalSpace.SeparableSpace (ShiftSeq ℂ) := shift_separable ℂ
    letI : TopologicalSpace.SeparableSpace (ShiftSeq (ShiftSeq ℂ)) :=
      shift_separable (ShiftSeq ℂ)
    exact shift_minimal_eigenline_of_P hP _ M hm
  · intro h H _ _ _ _ hd T
    by_contra hn
    obtain ⟨e⟩ := shift_coefficient_model H hd
    obtain ⟨S, hS, hsame⟩ := shift_rescale T
    obtain ⟨J, R, hleft, hinter, _, hbound, hclosed⟩ := shift_graph_model e S hS
    have hno : ¬ ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
        ∀ x ∈ K, S x ∈ K := by
      rintro ⟨K, hc, hb, ht, hi⟩
      exact hn ⟨K, hc, hb, ht, (hsame K).mp hi⟩
    obtain ⟨M, hm, hnorm, hnot⟩ :=
      shift_graph_counterexample hd S _ J R hleft hinter hclosed hbound hno
    exact hnot (h M hm hnorm)
```
