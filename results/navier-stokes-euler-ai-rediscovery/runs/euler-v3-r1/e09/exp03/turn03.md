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
    cF.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, ht⟩)
  have ctime {H : X → ℝ → ℝ} (h : ContinuousOn (Function.uncurry H) (K ×ˢ Icc a b))
      (x : X) (hx : x ∈ K) : ContinuousOn (H x) (Icc a b) :=
    h.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx, ht⟩)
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
      rw [← intervalIntegral.integral_of_le hab]
      apply Eq.symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (ctime cF x hx) (dF x hx)
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le hab]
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
      first | apply integral_finsetSum; exact fun i _ => hi i
            | apply integral_finset_sum; exact fun i _ => hi i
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

#check HasFDerivAt.inner
#check fderiv_inner_apply
#check uniqueDiffOn_Ici
#check fderivWithin_of_mem_nhds
#check intervalIntegral.norm_integral_le_of_norm_le_const
#check intervalIntegral.norm_integral_le_of_norm_le_const_ae
#check ContinuousOn.clm_apply
#check HasFDerivAt.smul
#check ContDiff.inner
#check inner_add_left
end EnergyFlux
```
