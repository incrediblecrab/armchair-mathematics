```lean
open MeasureTheory Set
open scoped ContDiff

namespace EnergyFlux

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem compact_of_zero {A B C : Type*} [TopologicalSpace A] [Zero B] [Zero C]
    {f : A → B} {g : A → C} (hf : HasCompactSupport f)
    (hg : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g := by
  apply (show IsCompact (tsupport f) from hf).of_isClosed_subset (isClosed_tsupport g)
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  apply subset_closure
  exact fun hz => hx (hg x hz)

theorem space_time_step {F G : X → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {K : Set X} (hK : IsCompact K)
    (cF : ContinuousOn (Function.uncurry F) (K ×ˢ Icc a b))
    (cG : ContinuousOn (Function.uncurry G) (K ×ˢ Icc a b))
    (zF : ∀ x ∉ K, ∀ t ∈ Icc a b, F x t = 0)
    (zG : ∀ x ∉ K, ∀ t ∈ Icc a b, G x t = 0)
    (dF : ∀ x ∈ K, ∀ t ∈ Ioo a b, HasDerivAt (F x) (G x t) t) :
    (∫ x, F x b) - (∫ x, F x a) = ∫ t in a..b, ∫ x, G x t := by
  have cspace (t : ℝ) (ht : t ∈ Icc a b) : ContinuousOn (fun x => F x t) K :=
    cF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx, ht⟩)
  have ctime {H : X → ℝ → ℝ} (h : ContinuousOn (Function.uncurry H) (K ×ˢ Icc a b))
      (x : X) (hx : x ∈ K) : ContinuousOn (H x) (Icc a b) :=
    h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx, ht⟩)
  have ip : Integrable (Function.uncurry G) ((volume.restrict K).prod
      (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact (μ := volume.prod volume)
      (hK.prod isCompact_Icc) cG).mono_set (fun z hz => ⟨hz.1, ⟨hz.2.1.le, hz.2.2⟩⟩)
  have ep (t : ℝ) (ht : t ∈ Icc a b) : (∫ x in K, F x t) = ∫ x, F x t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => zF x hx t ht)
  rw [← ep b ⟨hab, le_rfl⟩, ← ep a ⟨le_rfl, hab⟩,
    ← integral_sub ((cspace b ⟨hab, le_rfl⟩).integrableOn_compact hK)
      ((cspace a ⟨le_rfl, hab⟩).integrableOn_compact hK),
    intervalIntegral.integral_of_le hab]
  calc
    _ = ∫ x in K, ∫ t in Ioc a b, G x t := by
      apply setIntegral_congr_fun hK.measurableSet
      intro x hx
      change F x b - F x a = ∫ t in Ioc a b, G x t
      rw [← intervalIntegral.integral_of_le hab]
      apply Eq.symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (ctime cF x hx) (dF x hx)
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact ctime cG x hx
    _ = ∫ t in Ioc a b, ∫ x in K, G x t := integral_integral_swap ip
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => zG x hx t ⟨ht.1.le, ht.2⟩)

theorem integral_directional_zero {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (e : X) : (∫ x, fderiv ℝ f x e) = 0 := by
  let I := Icc (0 : ℝ) 1
  let B := tsupport f ∪ tsupport (fderiv ℝ f)
  let K := (fun z : X × ℝ => z.1 - z.2 • e) '' (B ×ˢ I)
  have hB : IsCompact B := hc.union (hc.fderiv ℝ)
  have hK : IsCompact K := (hB.prod isCompact_Icc).image (by fun_prop)
  have cover (x : X) (t : ℝ) (ht : t ∈ I) (hx : x + t • e ∈ B) : x ∈ K :=
    ⟨(x + t • e, t), ⟨hx, ht⟩, add_sub_cancel_right _ _⟩
  let F := fun (x : X) (t : ℝ) => f (x + t • e)
  let G := fun (x : X) (t : ℝ) => fderiv ℝ f (x + t • e) e
  have cf := hf.continuous
  have cd := hf.continuous_fderiv (by simp)
  have cF : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have cG : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have zF (x : X) (hx : x ∉ K) (t : ℝ) (ht : t ∈ I) : F x t = 0 := by
    by_contra hn
    exact hx (cover x t ht (Or.inl (subset_closure hn)))
  have zG (x : X) (hx : x ∉ K) (t : ℝ) (ht : t ∈ I) : G x t = 0 := by
    have hz : fderiv ℝ f (x + t • e) = 0 := by
      by_contra hn
      exact hx (cover x t ht (Or.inr (subset_closure hn)))
    simp [G, hz]
  have dF (x : X) (t : ℝ) : HasDerivAt (F x) (G x t) t := by
    apply ((hf.differentiable (by simp) (x + t • e)).hasFDerivAt).comp_hasDerivAt
    simpa using (((hasDerivAt_id t).smul_const e).const_add x)
  have he := space_time_step (F := F) (G := G) zero_le_one hK
    cF.continuousOn cG.continuousOn zF zG (fun x _ t _ => dF x t)
  have hshift (t : ℝ) : (∫ x, G x t) = ∫ x, fderiv ℝ f x e :=
    integral_add_right_eq_self (fun x => fderiv ℝ f x e) (t • e)
  have hbase (t : ℝ) : (∫ x, F x t) = ∫ x, f x := integral_add_right_eq_self f (t • e)
  simpa only [hbase, sub_self, hshift, intervalIntegral.integral_const, sub_zero, one_smul]
    using he.symm

theorem div_diag (u : X → X) (x : X) :
    divR u x = ∑ i : Fin 3, (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 3) ℝ i)) i := by
  change LinearMap.trace ℝ X ((fderiv ℝ u x) : X →ₗ[ℝ] X) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

theorem integral_div_zero {u : X → X} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (∫ x, divR u x) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let f := fun (i : Fin 3) (x : X) => u x i
  have cf (i) : ContDiff ℝ ∞ (f i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have kf (i) : HasCompactSupport (f i) :=
    compact_of_zero hc (fun x hx => by simp [f, hx])
  have hd (i) (x : X) : fderiv ℝ (f i) x (e i) = (fderiv ℝ u x (e i)) i :=
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((hu.differentiable (by simp) x).hasFDerivAt)).fderiv) (e i)
  have hi (i) : Integrable (fun x => fderiv ℝ (f i) x (e i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((cf i).continuous_fderiv (by simp)).clm_apply continuous_const
    · apply compact_of_zero ((kf i).fderiv ℝ)
      intro x hx
      simp [hx]
  calc
    _ = ∫ x, ∑ i, fderiv ℝ (f i) x (e i) := by simp_rw [div_diag, hd]; rfl
    _ = ∑ i, ∫ x, fderiv ℝ (f i) x (e i) := by
      apply integral_finsetSum
      exact fun i _ => hi i
    _ = 0 := by simp [integral_directional_zero (cf _) (kf _)]

theorem div_smul_at {b : X → ℝ} {u : X → X} {x : X}
    (hb : DifferentiableAt ℝ b x) (hu : DifferentiableAt ℝ u x) :
    divR (fun y => b y • u y) x = fderiv ℝ b x (u x) + b x * divR u x := by
  change LinearMap.trace ℝ X (fderiv ℝ (b • u) x : X →ₗ[ℝ] X) = _
  rw [(hb.hasFDerivAt.smul hu.hasFDerivAt).fderiv]
  change LinearMap.trace ℝ X (b x • (fderiv ℝ u x : X →ₗ[ℝ] X) +
    (fderiv ℝ b x : X →ₗ[ℝ] ℝ).smulRight (u x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  exact add_comm _ _

theorem div_add_at {f g : X → X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    divR (f + g) x = divR f x + divR g x := by
  unfold divR
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  exact map_add (LinearMap.trace ℝ X) _ _

theorem slice_pair {u φ a : X → X} {q : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q) (ca : Continuous a)
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (du : ∀ x, divR u x = 0) (dφ : ∀ x, divR φ x = 0)
    (eqn : ∀ x, a x + fderiv ℝ u x (u x) = -gradient q x) :
    (∫ x, Inner.inner ℝ (a x) (φ x)) =
      ∫ x, Inner.inner ℝ (u x) (fderiv ℝ φ x (u x)) := by
  let b := fun x => Inner.inner ℝ (u x) (φ x)
  let B := fun x => b x • u x
  let C := fun x => q x • φ x
  have cb : ContDiff ℝ ∞ b := hu.inner ℝ hφ
  have cB : ContDiff ℝ ∞ B := cb.smul hu
  have cC : ContDiff ℝ ∞ C := hq.smul hφ
  have k : HasCompactSupport (B + C) :=
    compact_of_zero kφ (fun x hx => by simp [B, C, b, hx])
  let A := fun x => Inner.inner ℝ (a x) (φ x)
  let S := fun x => Inner.inner ℝ (u x) (fderiv ℝ φ x (u x))
  have kA : HasCompactSupport A := compact_of_zero (g := A) kφ (fun x hx => by
    change Inner.inner ℝ (a x) (φ x) = 0
    rw [hx, inner_zero_right])
  have kS : HasCompactSupport S := compact_of_zero (g := S) (kφ.fderiv ℝ) (fun x hx => by
    change Inner.inner ℝ (u x) (fderiv ℝ φ x (u x)) = 0
    simp [hx])
  have iA : Integrable A := (ca.inner hφ.continuous).integrable_of_hasCompactSupport kA
  have iS : Integrable S :=
    (hu.continuous.inner ((hφ.continuous_fderiv (by simp)).clm_apply hu.continuous)
      ).integrable_of_hasCompactSupport kS
  have pt (x : X) : S x - A x = divR (B + C) x := by
    rw [div_add_at (cB.differentiable (by simp) x) (cC.differentiable (by simp) x)]
    dsimp only [B, C]
    rw [div_smul_at (cb.differentiable (by simp) x) (hu.differentiable (by simp) x),
      div_smul_at (hq.differentiable (by simp) x) (hφ.differentiable (by simp) x),
      du x, dφ x]
    dsimp only [b, S, A]
    rw [fderiv_inner_apply ℝ (hu.differentiable (by simp) x)
      (hφ.differentiable (by simp) x), ← inner_gradient_left (f := q)]
    have he := congrArg (fun z => Inner.inner ℝ z (φ x)) (eqn x)
    simp only [inner_add_left, inner_neg_left] at he
    linarith
  have hz : (∫ x, S x - A x) = 0 := by
    simp_rw [pt]
    exact integral_div_zero (cB.add cC) k
  rw [integral_sub iS iA] at hz
  exact (sub_eq_zero.mp hz).symm

theorem slice_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × ℝ → F} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => f (x,t)) :=
  contDiffOn_univ.mp (hf.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ _ => ⟨mem_univ _, ht⟩))

theorem time_field {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) :
    ∃ A : X × ℝ → X, ContinuousOn A (univ ×ˢ Ici 0) ∧
      (∀ x t, 0 < t → HasDerivAt (v x) (A (x,t)) t) ∧
      ∀ t, 0 < t → ∀ x, A (x,t) + fderiv ℝ (v · t) x (v x t) = -gradient (p · t) x := by
  let V : X × ℝ → X := ↿v
  let H : Set (X × ℝ) := univ ×ˢ Ici 0
  let D := fderivWithin ℝ V H
  let A := fun z : X × ℝ => D z (0,1)
  have hd : ContinuousOn D H := hs.v_smooth.continuousOn_fderivWithin
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)) (by simp)
  have cA : ContinuousOn A H := hd.clm_apply continuousOn_const
  have dt (x : X) (t : ℝ) (ht : 0 < t) : HasDerivAt (v x) (A (x,t)) t := by
    have hn : H ∈ nhds (x,t) := prod_mem_nhds (by simp) (Ici_mem_nhds ht)
    have df : DifferentiableAt ℝ V (x,t) :=
      (hs.v_smooth.differentiableOn (by simp) _ (mem_of_mem_nhds hn)).differentiableAt hn
    change HasDerivAt (v x) (fderivWithin ℝ V H (x,t) (0,1)) t
    rw [fderivWithin_of_mem_nhds hn]
    exact df.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  refine ⟨A, cA, dt, ?_⟩
  intro t ht x
  have eqn := hs.equation x t ht.le
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht), (dt x t ht).deriv] at eqn

theorem compact_test_identity {u₀ φ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (dφ : ∀ x, divR φ x = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x, Inner.inner ℝ (v x b) (φ x)) - (∫ x, Inner.inner ℝ (v x a) (φ x)) =
      ∫ t in a..b, ∫ x, Inner.inner ℝ (v x t) (fderiv ℝ φ x (v x t)) := by
  obtain ⟨A, cA, dt, eqn⟩ := time_field hs
  let H : Set (X × ℝ) := univ ×ˢ Ici 0
  let F := fun (x : X) t => Inner.inner ℝ (v x t) (φ x)
  let G := fun (x : X) t => Inner.inner ℝ (A (x,t)) (φ x)
  have cφ : ContinuousOn (fun z : X × ℝ => φ z.1) H :=
    (hφ.continuous.comp continuous_fst).continuousOn
  have cF : ContinuousOn (Function.uncurry F) H := hs.v_smooth.continuousOn.inner cφ
  have cG : ContinuousOn (Function.uncurry G) H := cA.inner cφ
  have sub : tsupport φ ×ˢ Icc a b ⊆ H := fun z hz => ⟨mem_univ _, ha.trans hz.2.1⟩
  have vanish (x : X) (hx : x ∉ tsupport φ) : φ x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  have he := space_time_step (F := F) (G := G) hab kφ (cF.mono sub) (cG.mono sub)
    (fun x hx _ _ => by simp [F, vanish x hx])
    (fun x hx _ _ => by simp [G, vanish x hx])
    (fun x _ t ht => by
      simpa only [F, G, inner_zero_right, zero_add, add_zero] using
        HasDerivAt.inner ℝ (dt x t (ha.trans_lt ht.1)) (hasDerivAt_const t (φ x)))
  refine he.trans ?_
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' := ha.trans_lt ht.1
  have cs : Continuous (fun x : X => A (x,t)) :=
    continuousOn_univ.mp (cA.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ _ => ⟨mem_univ _, ht'.le⟩))
  exact slice_pair (slice_smooth hs.v_smooth ht'.le) (slice_smooth hs.p_smooth ht'.le)
    cs hφ kφ (fun x => hs.incompressible x t ht'.le) dφ (eqn t ht')

theorem stress_bound {u : X → X} {φ : X → X} {K : ℝ}
    (hu : MemLp (fun x => ‖u x‖) 2) (hb : ∀ x, ‖fderiv ℝ φ x‖ ≤ K) :
    |∫ x, Inner.inner ℝ (u x) (fderiv ℝ φ x (u x))| ≤ K * ∫ x, ‖u x‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hi.const_mul K) ?_)
  apply Filter.Eventually.of_forall
  intro x
  calc
    _ ≤ ‖u x‖ * ‖fderiv ℝ φ x (u x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u x‖ * (K * ‖u x‖) := by
      gcongr
      exact ((fderiv ℝ φ x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    _ = _ := by ring

theorem compact_test_bound {u₀ φ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (dφ : ∀ x, divR φ x = 0) {E K a b : ℝ}
    (hE : ∀ t ≥ 0, (∫ x : X, ‖v x t‖ ^ 2) ≤ E) (hK : ∀ x, ‖fderiv ℝ φ x‖ ≤ K)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |(∫ x, Inner.inner ℝ (v x b) (φ x)) - (∫ x, Inner.inner ℝ (v x a) (φ x))| ≤
      E * (b-a) * K := by
  rw [compact_test_identity hs hφ kφ dφ ha hab, ← Real.norm_eq_abs]
  have hk := (norm_nonneg _).trans (hK 0)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => ∫ x, Inner.inner ℝ (v x t) (fderiv ℝ φ x (v x t)))
    (a := a) (b := b) (C := K * E) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      have ht' := ha.trans ht.1.le
      rw [Real.norm_eq_abs]
      exact (stress_bound (hs.square_integrable t ht') hK).trans
        (mul_le_mul_of_nonneg_left (hE t ht') hk))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
  linarith only [he]

theorem slice_energy {u a : X → X} {q χ : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (hq : ContDiff ℝ ∞ q) (ca : Continuous a)
    (hχ : ContDiff ℝ ∞ χ) (kχ : HasCompactSupport χ)
    (du : ∀ x, divR u x = 0)
    (eqn : ∀ x, a x + fderiv ℝ u x (u x) = -gradient q x) :
    (∫ x, 2 * χ x * Inner.inner ℝ (a x) (u x)) =
      ∫ x, (‖u x‖ ^ 2 + 2 * q x) * fderiv ℝ χ x (u x) := by
  let b := fun x => Inner.inner ℝ (u x) (u x)
  let B := fun x => b x • u x
  let C := fun x => q x • u x
  let J := B + (C + C)
  have cb : ContDiff ℝ ∞ b := hu.inner ℝ hu
  have cB : ContDiff ℝ ∞ B := cb.smul hu
  have cC : ContDiff ℝ ∞ C := hq.smul hu
  have cJ : ContDiff ℝ ∞ J := cB.add (cC.add cC)
  have dj (x : X) : divR J x = -(2 * Inner.inner ℝ (a x) (u x)) := by
    have h := hu.differentiable (by simp) x
    have db : divR B x = 2 * Inner.inner ℝ (fderiv ℝ u x (u x)) (u x) := by
      change divR (fun y => b y • u y) x = _
      rw [div_smul_at (cb.differentiable (by simp) x) h, du x, mul_zero, add_zero]
      dsimp only [b]
      rw [fderiv_inner_apply ℝ h h, real_inner_comm (u x) (fderiv ℝ u x (u x))]
      ring
    have dc : divR C x = fderiv ℝ q x (u x) := by
      change divR (fun y => q y • u y) x = _
      rw [div_smul_at (hq.differentiable (by simp) x) h, du x, mul_zero, add_zero]
    change divR (B + (C + C)) x = _
    rw [div_add_at (cB.differentiable (by simp) x) ((cC.add cC).differentiable (by simp) x),
      div_add_at (cC.differentiable (by simp) x) (cC.differentiable (by simp) x), db, dc]
    have he := congrArg (fun z => Inner.inner ℝ z (u x)) (eqn x)
    simp only [inner_add_left, inner_neg_left, inner_gradient_left] at he
    linarith
  let A := fun x => 2 * χ x * Inner.inner ℝ (a x) (u x)
  let S := fun x => (b x + 2 * q x) * fderiv ℝ χ x (u x)
  have cA : Continuous A := (continuous_const.mul hχ.continuous).mul (ca.inner hu.continuous)
  have cS : Continuous S := (cb.continuous.add (continuous_const.mul hq.continuous)).mul
    ((hχ.continuous_fderiv (by simp)).clm_apply hu.continuous)
  have kA : HasCompactSupport A := compact_of_zero kχ (fun x hx => by simp [A, hx])
  have kS : HasCompactSupport S := compact_of_zero (kχ.fderiv ℝ) (fun x hx => by simp [S, hx])
  have kJ : HasCompactSupport (fun x => χ x • J x) :=
    compact_of_zero kχ (fun x hx => by simp [hx])
  have pt (x : X) : S x - A x = divR (fun y => χ y • J y) x := by
    have hj : fderiv ℝ χ x (J x) = (b x + 2 * q x) * fderiv ℝ χ x (u x) := by
      simp [J, B, C, smul_eq_mul] <;> ring
    rw [div_smul_at (hχ.differentiable (by simp) x) (cJ.differentiable (by simp) x), dj, hj]
    dsimp only [S, A]
    ring
  have hz : (∫ x, S x - A x) = 0 := by
    simp_rw [pt]
    exact integral_div_zero (hχ.smul cJ) kJ
  rw [integral_sub (cS.integrable_of_hasCompactSupport kS)
    (cA.integrable_of_hasCompactSupport kA)] at hz
  simpa only [A, S, b, real_inner_self_eq_norm_sq] using (sub_eq_zero.mp hz).symm

theorem cutoff_energy_balance {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (kχ : HasCompactSupport χ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x, χ x * ‖v x b‖ ^ 2) - (∫ x, χ x * ‖v x a‖ ^ 2) =
      ∫ t in a..b, ∫ x, (‖v x t‖ ^ 2 + 2 * p x t) * fderiv ℝ χ x (v x t) := by
  obtain ⟨A, cA, dt, eqn⟩ := time_field hs
  let H : Set (X × ℝ) := univ ×ˢ Ici 0
  let F := fun (x : X) t => χ x * Inner.inner ℝ (v x t) (v x t)
  let G := fun (x : X) t => 2 * χ x * Inner.inner ℝ (A (x,t)) (v x t)
  have cv := hs.v_smooth.continuousOn
  have cχ : ContinuousOn (fun z : X × ℝ => χ z.1) H :=
    (hχ.continuous.comp continuous_fst).continuousOn
  have cF : ContinuousOn (Function.uncurry F) H := cχ.mul (cv.inner cv)
  have cG : ContinuousOn (Function.uncurry G) H := (continuousOn_const.mul cχ).mul (cA.inner cv)
  have sub : tsupport χ ×ˢ Icc a b ⊆ H := fun z hz => ⟨mem_univ _, ha.trans hz.2.1⟩
  have vanish (x : X) (hx : x ∉ tsupport χ) : χ x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  have he := space_time_step (F := F) (G := G) hab kχ (cF.mono sub) (cG.mono sub)
    (fun x hx _ _ => by simp [F, vanish x hx])
    (fun x hx _ _ => by simp [G, vanish x hx])
    (fun x _ t ht => by
      have d := dt x t (ha.trans_lt ht.1)
      convert (HasDerivAt.inner ℝ d d).const_mul (χ x) using 1 <;>
        first | rfl | (simp only [G, real_inner_comm (v x t) (A (x,t))]; ring))
  calc
    _ = ∫ t in a..b, ∫ x, G x t := by
      simpa only [F, real_inner_self_eq_norm_sq] using he
    _ = _ := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht' := ha.trans_lt ht.1
      have cs : Continuous (fun x : X => A (x,t)) :=
        continuousOn_univ.mp (cA.comp (continuousOn_id.prodMk continuousOn_const)
          (fun _ _ => ⟨mem_univ _, ht'.le⟩))
      exact slice_energy (slice_smooth hs.v_smooth ht'.le) (slice_smooth hs.p_smooth ht'.le)
        cs hχ kχ (fun x => hs.incompressible x t ht'.le) (eqn t ht')

end EnergyFlux
```
