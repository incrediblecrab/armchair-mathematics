```lean
open Complex Filter Set Topology in
theorem hardy_realization_on_compact (K : Set ℝ) (hK : IsCompact K) :
    ∃ H : ℝ → ℝ,
      (∀ x : ℝ, |H x| = ‖riemannZeta ⟨1 / 2, x⟩‖) ∧
      ∀ t ∈ K, ∀ n : ℕ, ContDiffAt ℝ n H t := by
  classical
  let L (x : ℝ) : ℂ := ⟨1 / 2, x⟩
  let m (x : ℝ) := (analyticOrderAt riemannZeta (L x)).toNat
  have hLeq : L = fun x : ℝ => ((1 / 2 : ℝ) : ℂ) + (x : ℂ) * I := by
    funext x
    apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
  have hL (x : ℝ) (n : ℕ) : ContDiffAt ℝ n L x := by
    rw [hLeq]
    have hcast : ContDiffAt ℝ n (fun y : ℝ => (y : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt
    exact contDiffAt_const.add (hcast.mul contDiffAt_const)
  have hA (x : ℝ) : AnalyticAt ℂ riemannZeta (L x) := by
    have hn : L x ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num [L] at this
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
      intro z hz
      exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (by simpa using hn))
  have hm0 (x : ℝ) (hx : riemannZeta (L x) ≠ 0) : m x = 0 := by
    have ho : analyticOrderAt riemannZeta (L x) = ↑(0 : ℕ) :=
      (hA x).analyticOrderAt_eq_natCast.mpr
        ⟨riemannZeta, hA x, hx, by simp⟩
    simp [m, ho]
  have hdist (x t : ℝ) : ‖L x - L t‖ = |x - t| := by
    have he : L x - L t = ((x - t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im]
    rw [he, norm_mul]
    generalize x - t = u
    simp [Real.norm_eq_abs]
  have localData (t : ℝ) :
      (∀ᶠ x in 𝓝 t, m x ≠ 0 → x = t) ∧
      ∃ b : ℝ → ℝ, (∀ n : ℕ, ContDiffAt ℝ n b t) ∧
        ∀ᶠ x in 𝓝 t, ‖riemannZeta (L x)‖ = |x - t| ^ m t * b x := by
    have hLt := (hL t 1).continuousAt.tendsto
    cases ho : analyticOrderAt riemannZeta (L t) using ENat.recTopCoe with
    | top =>
      have hz : ∀ᶠ z in 𝓝 (L t), riemannZeta z = 0 := analyticOrderAt_eq_top.mp ho
      have hz' : ∀ᶠ z in 𝓝 (L t), ∀ᶠ w in 𝓝 z, riemannZeta w = 0 :=
        eventually_eventually_nhds.mpr hz
      constructor
      · filter_upwards [hLt.eventually hz'] with x hx
        have hox : analyticOrderAt riemannZeta (L x) = ⊤ := analyticOrderAt_eq_top.mpr hx
        simp [m, hox]
      · refine ⟨fun _ => 0, fun _ => contDiffAt_const, ?_⟩
        filter_upwards [hLt.eventually hz] with x hx
        simp [hx]
    | coe k =>
      obtain ⟨g, hg, hg₀, hfac⟩ := (hA t).analyticOrderAt_eq_natCast.mp ho
      have hnorm : ∀ᶠ x in 𝓝 t,
          ‖riemannZeta (L x)‖ = |x - t| ^ m t * ‖g (L x)‖ := by
        filter_upwards [hLt.eventually hfac] with x hx
        simpa [m, ho, norm_smul, norm_pow, hdist] using congrArg norm hx
      constructor
      · have hgne : ∀ᶠ x in 𝓝 t, g (L x) ≠ 0 :=
          (hg.continuousAt.comp (hL t 1).continuousAt).eventually_ne hg₀
        filter_upwards [hnorm, hgne] with x hx hgx hmx
        by_contra hxt
        have hp : |x - t| ^ m t * ‖g (L x)‖ ≠ 0 := mul_ne_zero
          (pow_ne_zero _ (abs_pos.mpr (sub_ne_zero.mpr hxt)).ne') (norm_ne_zero_iff.mpr hgx)
        exact hmx (hm0 x (fun h => hp (by simpa [h] using hx.symm)))
      · refine ⟨fun x => ‖g (L x)‖, ?_, hnorm⟩
        intro n
        have hc : ContDiffAt ℂ n g (L t) := hg.contDiffAt
        have hr : ContDiffAt ℝ n g (L t) := by
          first
          | exact hc.restrict_scalars ℝ
          | exact hc.restrict_scalars
          | have ha : AnalyticAt ℝ g (L t) := by
              first
              | exact hg.restrictScalars ℝ
              | exact hg.restrictScalars
              | exact hg.restrict_scalars ℝ
              | exact hg.restrict_scalars
              | obtain ⟨p, hp⟩ := hg
                first
                | exact ⟨_, hp.restrictScalars ℝ⟩
                | exact ⟨_, hp.restrictScalars⟩
                | obtain ⟨r, hpr⟩ := hp
                  exact ⟨_, r, hpr.restrictScalars ℝ⟩
            exact ha.contDiffAt
          | have hw : ContDiffWithinAt ℂ n g Set.univ (L t) := hc.contDiffWithinAt
            change ContDiffWithinAt ℝ n g Set.univ (L t)
            first
            | exact hw.restrictScalars ℝ
            | exact hw.restrict_scalars ℝ
            | exact hw.restrictScalars
            | exact hw.restrict_scalars
          | intro j hj
            obtain ⟨u, hu, p, hp⟩ := hc j hj
            first
            | exact ⟨u, hu, _, hp.restrictScalars ℝ⟩
            | exact ⟨u, hu, _, hp.restrict_scalars ℝ⟩
          | let s : Set ℂ := {z | AnalyticAt ℂ g z}
            have hs : s ∈ 𝓝 (L t) := hg.eventually_analyticAt
            have hcs : ContDiffOn ℂ n g s := fun z hz =>
              (show ContDiffAt ℂ n g z from
                (show AnalyticAt ℂ g z from hz).contDiffAt).contDiffWithinAt
            have hrs : ContDiffOn ℝ n g s := by
              first
              | exact hcs.restrict_scalars ℝ
              | exact hcs.restrictScalars ℝ
              | exact hcs.restrict_scalars
              | exact hcs.restrictScalars
              | exact?
            exact hrs.contDiffAt hs
          | exact?
        have hcomp : ContDiffAt ℝ n (fun x => g (L x)) t := hr.comp t (hL t n)
        first
        | exact hcomp.norm hg₀
        | exact hcomp.norm ℝ hg₀
        | fun_prop (disch := assumption)
  let U (t : ℝ) : Set ℝ := {x | m x ≠ 0 → x = t}
  have hcover : K ⊆ ⋃ t : ℝ, interior (U t) := by
    intro t _
    exact mem_iUnion.mpr ⟨t, mem_interior_iff_mem_nhds.mpr (localData t).1⟩
  obtain ⟨D, hD⟩ := hK.elim_finite_subcover (fun t => interior (U t))
    (fun _ => isOpen_interior) hcover
  have hmem {t : ℝ} (ht : t ∈ K) (hm : m t ≠ 0) : t ∈ D := by
    obtain ⟨c, hc, htc⟩ := mem_iUnion₂.mp (hD ht)
    have he : t = c := (show t ∈ U c from interior_subset htc) hm
    exact he ▸ hc
  let sgn (c x : ℝ) : ℝ := if x < c then (-1) ^ m c else 1
  let H (x : ℝ) := (∏ c ∈ D, sgn c x) * ‖riemannZeta (L x)‖
  refine ⟨H, ?_, ?_⟩
  · intro x
    have habs (s : Finset ℝ) : |∏ c ∈ s, sgn c x| = 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hcs ih =>
        by_cases h : x < c <;>
          simp [Finset.prod_insert hcs, abs_mul, ih, sgn, h, abs_pow]
    change |(∏ c ∈ D, sgn c x) * ‖riemannZeta (L x)‖| = _
    rw [abs_mul, habs, one_mul, abs_of_nonneg (norm_nonneg _)]
  · intro t ht n
    obtain ⟨b, hb, hnorm⟩ := (localData t).2
    have hfreeze (s : Finset ℝ) (hnt : t ∉ s) :
        ∀ᶠ x in 𝓝 t, (∏ c ∈ s, sgn c x) = ∏ c ∈ s, sgn c t := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hcs ih =>
        have htc : t ≠ c := fun he => hnt (by simp [he])
        have hts : t ∉ s := fun hm => hnt (Finset.mem_insert_of_mem hm)
        have hs : ∀ᶠ x in 𝓝 t, sgn c x = sgn c t := by
          rcases lt_or_gt_of_ne htc with h | h
          · filter_upwards [gt_mem_nhds h] with x hx
            simp [sgn, hx, h]
          · filter_upwards [lt_mem_nhds h] with x hx
            simp [sgn, not_lt.mpr hx.le, not_lt.mpr h.le]
        filter_upwards [hs, ih hts] with x hx hxs
        simp only [Finset.prod_insert hcs, hx, hxs]
    have hsplit (x : ℝ) : (∏ c ∈ D, sgn c x) =
        sgn t x * ∏ c ∈ D.erase t, sgn c x := by
      by_cases h : t ∈ D
      · exact (Finset.mul_prod_erase D (fun c => sgn c x) h).symm
      · have hm : m t = 0 := by
          by_contra hh
          exact h (hmem ht hh)
        have he : D.erase t = D := by
          first | exact Finset.erase_eq_of_notMem h | exact Finset.erase_eq_of_not_mem h
        simp [he, sgn, hm]
    let C := ∏ c ∈ D.erase t, sgn c t
    have heq : H =ᶠ[𝓝 t] fun x => (x - t) ^ m t * (C * b x) := by
      filter_upwards [hnorm, hfreeze (D.erase t) (by simp)] with x hx hxf
      have hs : sgn t x * |x - t| ^ m t = (x - t) ^ m t := by
        by_cases h : x < t
        · simp only [sgn, if_pos h, abs_of_neg (sub_neg.mpr h), ← mul_pow]
          ring_nf
        · simp [sgn, h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
      change (∏ c ∈ D, sgn c x) * ‖riemannZeta (L x)‖ = _
      rw [hsplit, hxf, hx, ← hs]
      dsimp only [C]
      ring
    have hsm : ContDiffAt ℝ n (fun x : ℝ => (x - t) ^ m t * (C * b x)) t :=
      ((contDiffAt_id.sub contDiffAt_const).pow _).mul (contDiffAt_const.mul (hb n))
    first
    | exact hsm.congr_of_eventuallyEq heq
    | exact heq.contDiffAt_iff.mpr hsm
```
