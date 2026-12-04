```lean
open ContDiff Set Filter
open scoped Topology

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

theorem stopped_force_jet_bound
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f) {T : ℝ}
    (hstop : ∀ x s, T < s → f x s = 0)
    (m n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 < t → t < T →
      ‖iteratedFDeriv ℝ m (↿f) (x, t)‖ ≤
        C / (1 + ‖x‖)^K * (2 * (T - t))^n := by
  let F : V₃ × ℝ → V₃ := ↿f
  let S : Set (V₃ × ℝ) := univ ×ˢ Ici 0
  let J := fun j : ℕ => iteratedFDeriv ℝ j F
  have hS : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set V₃)).prod (uniqueDiffOn_Ici 0)
  have hopen {z : V₃ × ℝ} (hz : 0 < z.2) : S ∈ 𝓝 z :=
    prod_mem_nhds univ_mem (Ici_mem_nhds hz)
  have hF {z : V₃ × ℝ} (hz : 0 < z.2) : ContDiffAt ℝ ∞ F z :=
    hf.smooth.contDiffAt (hopen hz)
  have hdJ (j : ℕ) {z : V₃ × ℝ} (hz : 0 < z.2) :
      DifferentiableAt ℝ (J j) z := by
    change DifferentiableAt ℝ (iteratedFDeriv ℝ j F) z
    have h := hF hz
    first
    | exact h.differentiableAt_iteratedFDeriv (by simp)
    | exact (h.contDiffAt_iteratedFDeriv (m := 1) (by simp)).differentiableAt (by simp)
    | exact?
  have hnorm (j : ℕ) (z : V₃ × ℝ) :
      ‖fderiv ℝ (J j) z‖ = ‖J (j + 1) z‖ := by
    change ‖fderiv ℝ (iteratedFDeriv ℝ j F) z‖ = ‖iteratedFDeriv ℝ (j + 1) F z‖
    first
    | exact norm_fderiv_iteratedFDeriv
    | exact norm_fderiv_iteratedFDeriv.symm
    | rw [norm_fderiv_iteratedFDeriv]
  have hvanish (i : ℕ) : ∀ z : V₃ × ℝ, T < z.2 → J i z = 0 := by
    induction i with
    | zero =>
      intro z hz
      have hzero : F z = 0 := hstop z.1 z.2 hz
      apply norm_eq_zero.mp
      simp [J, hzero]
    | succ i ih =>
      intro z hz
      have hnear : ∀ᶠ y : V₃ × ℝ in 𝓝 z, T < y.2 :=
        (continuous_snd.tendsto z) (Ioi_mem_nhds hz)
      have heq : J i =ᶠ[𝓝 z] (fun _ => 0) := hnear.mono (fun y hy => ih y hy)
      have hd0 : fderiv ℝ (J i) z = 0 := by
        first
        | simpa using (heq.fderiv_eq (𝕜 := ℝ))
        | apply HasFDerivAt.fderiv
          first
          | exact (hasFDerivAt_const _ _).congr_of_eventuallyEq heq
          | exact heq.hasFDerivAt_iff.mpr (hasFDerivAt_const _ _)
      apply norm_eq_zero.mp
      rw [← hnorm i z, hd0, norm_zero]
  have hbase (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : V₃) (t : ℝ), 0 < t →
      ‖J j (x,t)‖ ≤ C / (1 + ‖x‖)^K := by
    obtain ⟨C, hC⟩ := hf.decay j K
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro x t ht
    have hz : (x,t) ∈ S := ⟨mem_univ _, ht.le⟩
    have hu := hS (x,t) hz
    have hd : ContDiffAt ℝ j F (x,t) := (hF (z := (x,t)) ht).of_le (by simp)
    have hw : iteratedFDerivWithin ℝ j F S (x,t) = iteratedFDeriv ℝ j F (x,t) := by
      apply iteratedFDerivWithin_eq_iteratedFDeriv <;> assumption
    have h := hC x t ht.le
    change ‖iteratedFDerivWithin ℝ j F S (x,t)‖ ≤ _ at h
    rw [hw] at h
    calc
      ‖J j (x,t)‖ ≤ C / (1 + ‖x‖ + t)^K := h
      _ ≤ max C 0 / (1 + ‖x‖ + t)^K :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 / (1 + ‖x‖)^K :=
        div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
          (Real.rpow_le_rpow (by positivity) (by linarith) hK)
  have hstep : ∀ q j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : V₃) (t b : ℝ), 0 < t → t ≤ b → (∀ i, J i (x,b) = 0) →
        ‖J j (x,t)‖ ≤ C / (1 + ‖x‖)^K * (b - t)^q := by
    intro q
    induction q with
    | zero =>
      intro j
      obtain ⟨C,hC,h⟩ := hbase j
      exact ⟨C,hC,fun x t _ ht _ _ => by simpa using h x t ht⟩
    | succ q ih =>
      intro j
      obtain ⟨C,hC,h⟩ := ih (j + 1)
      refine ⟨C,hC,?_⟩
      intro x t b ht htb hz
      let A : Set (V₃ × ℝ) := ({x} : Set V₃) ×ˢ Icc t b
      let L := C / (1 + ‖x‖)^K * (b - t)^q
      have hc : Convex ℝ A := (convex_singleton x).prod (convex_Icc t b)
      have hd : ∀ z ∈ A, HasFDerivWithinAt (J j) (fderiv ℝ (J j) z) A z :=
        fun z hza => (hdJ j (z := z) (ht.trans_le hza.2.1)).hasFDerivAt.hasFDerivWithinAt
      have hL : ∀ z ∈ A, ‖fderiv ℝ (J j) z‖ ≤ L := by
        rintro ⟨y,s⟩ ⟨hy,hs⟩
        have hy' : y = x := hy
        subst y
        rw [hnorm]
        exact (h x s b (ht.trans_le hs.1) hs.2 hz).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_sub_left hs.1 b) q)
            (div_nonneg hC (by positivity)))
      have htA : (x,t) ∈ A := ⟨rfl,le_rfl,htb⟩
      have hbA : (x,b) ∈ A := ⟨rfl,htb,le_rfl⟩
      have hLip : ‖J j (x,b) - J j (x,t)‖ ≤ L * ‖(x,b) - (x,t)‖ := by
        first
        | exact hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hL htA hbA
        | exact hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hL hbA htA
      have hdist : ‖(x,b) - (x,t)‖ = b - t := by
        simp [Prod.norm_def, abs_of_nonneg (sub_nonneg.mpr htb), sub_nonneg.mpr htb,
          Real.norm_eq_abs]
      simpa only [hz j, zero_sub, norm_neg, hdist, L, pow_succ, mul_assoc] using hLip
  obtain ⟨C,hC,h⟩ := hstep n m
  refine ⟨C,hC,?_⟩
  intro x t ht htT
  let b := 2*T - t
  have hb : T < b := by dsimp [b]; linarith
  have hbsub : b - t = 2 * (T - t) := by dsimp [b]; ring
  simpa only [hbsub] using h x t b ht (htT.trans hb).le (fun i => hvanish i (x,b) hb)
```
