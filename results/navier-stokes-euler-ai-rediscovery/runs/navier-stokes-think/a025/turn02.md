```lean
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

theorem shrinking_profile_joint_loop_constraint
    {k : ℕ} {X : V₃ → V₃} {B : Fin k → V₃ → V₃}
    (hX : Continuous X) (hB : ∀ j, Continuous (B j))
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f)
    {r t : ℕ → ℝ} {a : ℕ → V₃} {c : ℕ → Fin k → ℝ}
    {p : ℕ → V₃ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (ht : ∀ n, 0 ≤ t n)
    (hp : ∀ n, Differentiable ℝ (p n))
    (hbal : ∀ n y d, inner ℝ (X y) d =
      (∑ j, c n j * inner ℝ (B j y) d) + fderiv ℝ (p n) y d +
        (r n)^3 * inner ℝ (f (a n + r n • y) (t n)) d) :
    ∃ b : Fin k → ℝ, ∀ γ w : ℝ → V₃, Continuous w →
      (∀ s, HasDerivAt γ (w s) s) → γ 0 = γ 1 →
      (∫ s in (0 : ℝ)..1, inner ℝ (X (γ s)) (w s)) =
        ∑ j, b j * ∫ s in (0 : ℝ)..1, inner ℝ (B j (γ s)) (w s) := by
  classical
  obtain ⟨K, hK⟩ := hf.decay 0 0
  have hforce (y : V₃) (n : ℕ) : ‖f y (t n)‖ ≤ K := by
    have H : ‖(↿f) (y, t n)‖ ≤ K := by simpa using hK y (t n) (ht n)
    change ‖f y (t n)‖ ≤ K at H
    exact H
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hforce 0 0)
  let Loop := {z : (ℝ → V₃) × (ℝ → V₃) //
    Continuous z.2 ∧ (∀ s, HasDerivAt z.1 (z.2 s) s) ∧ z.1 0 = z.1 1}
  let W (Y : V₃ → V₃) (z : Loop) : ℝ :=
    ∫ s in (0 : ℝ)..1, inner ℝ (Y (z.val.1 s)) (z.val.2 s)
  let L : (Fin k → ℝ) →ₗ[ℝ] (Loop → ℝ) :=
    { toFun := fun b z => ∑ j, b j * W (B j) z
      map_add' := by
        intro b d
        funext z
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro u b
        funext z
        simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hlim : Tendsto (fun n => L (c n)) atTop (𝓝 (W X)) := by
    apply tendsto_pi_nhds.mpr
    intro z
    let γ := z.val.1
    let w := z.val.2
    have hw : Continuous w := z.property.1
    have hγd (s : ℝ) : HasDerivAt γ (w s) s := z.property.2.1 s
    have hγ : Continuous γ :=
      continuous_iff_continuousAt.mpr fun s => (hγd s).continuousAt
    have hend : γ 0 = γ 1 := z.property.2.2
    let U (s : ℝ) := inner ℝ (X (γ s)) (w s)
    let D (j : Fin k) (s : ℝ) := inner ℝ (B j (γ s)) (w s)
    let F (n : ℕ) (s : ℝ) := inner ℝ (f (a n + r n • γ s) (t n)) (w s)
    have hU : Continuous U := by dsimp only [U]; fun_prop
    have hD (j : Fin k) : Continuous (D j) := by dsimp only [D]; fun_prop
    have hF (n : ℕ) : Continuous (F n) := by
      have hm : MapsTo (fun x : V₃ => (x, t n)) univ (univ ×ˢ Ici 0) :=
        fun x _ => ⟨mem_univ x, ht n⟩
      have hs : Continuous (fun x => f x (t n)) :=
        continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)
      have ha : Continuous (fun s => a n + r n • γ s) := by fun_prop
      exact (hs.comp ha).inner hw
    let S (n : ℕ) (s : ℝ) := ∑ j, c n j * D j s
    have hS (n : ℕ) : Continuous (S n) := by dsimp only [S]; fun_prop
    let G (n : ℕ) (s : ℝ) := U s - S n s - (r n)^3 * F n s
    have hG (n : ℕ) : Continuous (G n) :=
      (hU.sub (hS n)).sub (continuous_const.mul (hF n))
    have hder (n : ℕ) (s : ℝ) :
        HasDerivAt (fun u => p n (γ u)) (G n s) s := by
      have he : G n s = fderiv ℝ (p n) (γ s) (w s) := by
        dsimp only [G, U, S, D, F]
        linarith only [hbal n (γ s) (w s)]
      rw [he]
      exact ((hp n (γ s)).hasFDerivAt).comp_hasDerivAt s (hγd s)
    have hzero (n : ℕ) : (∫ s in (0 : ℝ)..1, G n s) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hder n s) ((hG n).intervalIntegrable _ _), hend, sub_self]
    have hsum (n : ℕ) : (∫ s in (0 : ℝ)..1, S n s) =
        ∑ j, c n j * W (B j) z := by
      change (∫ s in (0 : ℝ)..1, ∑ j, c n j * D j s) =
        ∑ j, c n j * ∫ s in (0 : ℝ)..1, D j s
      have aux (J : Finset (Fin k)) :
          (∫ s in (0 : ℝ)..1, ∑ j ∈ J, c n j * D j s) =
            ∑ j ∈ J, c n j * ∫ s in (0 : ℝ)..1, D j s := by
        induction J using Finset.induction_on with
        | empty => simp
        | @insert j J hj ih =>
          simp only [Finset.sum_insert hj]
          have hcj : Continuous (fun s : ℝ => c n j * D j s) :=
            continuous_const.mul (hD j)
          have hcJ : Continuous (fun s => ∑ i ∈ J, c n i * D i s) := by fun_prop
          have hij : IntervalIntegrable (fun s => c n j * D j s) volume 0 1 :=
            hcj.intervalIntegrable _ _
          have hiJ : IntervalIntegrable (fun s => ∑ i ∈ J, c n i * D i s) volume 0 1 :=
            hcJ.intervalIntegrable _ _
          rw [intervalIntegral.integral_add hij hiJ, intervalIntegral.integral_const_mul, ih]
      exact aux Finset.univ
    have hwork (n : ℕ) : L (c n) z =
        W X z - (r n)^3 * ∫ s in (0 : ℝ)..1, F n s := by
      have hUS : IntervalIntegrable (fun s => U s - S n s) volume 0 1 :=
        (hU.sub (hS n)).intervalIntegrable _ _
      have hCF : Continuous (fun s => (r n)^3 * F n s) :=
        continuous_const.mul (hF n)
      have hiF : IntervalIntegrable (fun s => (r n)^3 * F n s) volume 0 1 :=
        hCF.intervalIntegrable _ _
      have hiU : IntervalIntegrable U volume 0 1 := hU.intervalIntegrable _ _
      have hiS : IntervalIntegrable (S n) volume 0 1 := (hS n).intervalIntegrable _ _
      have hh := hzero n
      dsimp only [G] at hh
      rw [intervalIntegral.integral_sub hUS hiF, intervalIntegral.integral_sub hiU hiS,
        hsum n, intervalIntegral.integral_const_mul] at hh
      change (∑ j, c n j * W (B j) z) =
        (∫ s in (0 : ℝ)..1, U s) - (r n)^3 * ∫ s in (0 : ℝ)..1, F n s
      linarith only [hh]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)
      ).exists_bound_of_continuousOn hw.continuousOn
    have hbound (n : ℕ) : ‖∫ s in (0 : ℝ)..1, F n s‖ ≤ K * M := by
      have hb (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) : ‖F n s‖ ≤ K * M := by
        rw [uIoc_of_le zero_le_one] at hs
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (hforce _ n) (hM s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) hK₀)
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
    have herr : Tendsto (fun n => (r n)^3 * ∫ s in (0 : ℝ)..1, F n s)
        atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg ((r n)^3))))
      simpa using (hr.pow 3).norm.mul_const (K * M)
    simpa only [hwork, sub_zero] using
      (tendsto_const_nhds (x := W X z)).sub herr
  have hclosed : IsClosed (Set.range L) := L.range.isClosed_of_finiteDimensional
  obtain ⟨b, hb⟩ := hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨c n, rfl⟩)
  refine ⟨b, fun γ w hw hγ he => ?_⟩
  exact (congrFun hb (⟨(γ, w), hw, hγ, he⟩ : Loop)).symm
```
