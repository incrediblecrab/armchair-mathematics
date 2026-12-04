```lean
set_option maxHeartbeats 1600000 in
theorem anchored_commutant_trials_of_small_scaled_power
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (a : H) (ha : ‖a‖ = 1)
    (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (N : ℕ)
    (hN : ‖(((t : ℂ) • T) ^ N)‖ ≤ 1 - δ) :
    ∃ (x : H) (f : H →L[ℂ] ℂ),
      ‖a - x‖ < δ ∧ ‖f‖ ≤ 1 ∧ δ ≤ (f a).re ∧
      ∀ A : H →L[ℂ] H, (∀ z, A (T z) = T (A z)) →
        t * ‖f (A (T x))‖ ≤ δ * ‖A‖ := by
  classical
  let S : H →L[ℂ] H := (t : ℂ) • T
  let Good (k : ℕ) := ∃ y : H, ‖y‖ ≤ 1 ∧ ‖a - (S ^ k) y‖ < δ
  have hzero : Good 0 := ⟨a, ha.le, by simpa using hδ⟩
  have hlast : ¬ Good N := by
    rintro ⟨y, hy, herr⟩
    have him : ‖(S ^ N) y‖ ≤ 1 - δ := calc
      _ ≤ ‖S ^ N‖ * ‖y‖ := (S ^ N).le_opNorm y
      _ ≤ ‖S ^ N‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ ≤ 1 - δ := by simpa only [mul_one] using hN
    have h := norm_add_le (a - (S ^ N) y) ((S ^ N) y)
    rw [sub_add_cancel, ha] at h
    linarith
  have cross (k : ℕ) (hk : ¬ Good k) : ∃ n, Good n ∧ ¬ Good (n + 1) := by
    induction k with
    | zero => exact (hk hzero).elim
    | succ k ih =>
      by_cases h : Good k
      · exact ⟨k, h, hk⟩
      · exact ih h
  obtain ⟨n, ⟨y, hy, hx⟩, hnext⟩ := cross N hlast

  -- At the first failed approximation, separate the scaled graph from (0,a).
  let d : ℂ := (δ : ℂ)⁻¹
  let B : H →L[ℂ] H := d • (S ^ (n + 1))
  have hbad (w : H) (hw : ‖w‖ < δ) : δ ≤ ‖a - B w‖ := by
    apply le_of_not_gt
    intro herr
    apply hnext
    refine ⟨d • w, ?_, ?_⟩
    · have hd : ‖d‖ = δ⁻¹ := by simp [d, abs_of_pos hδ]
      rw [norm_smul, hd]
      exact (mul_le_mul_of_nonneg_left hw.le (inv_nonneg.mpr hδ.le)).trans
        (inv_mul_cancel₀ hδ.ne').le
    · rw [map_smul]
      exact herr
  let L : H × H →L[ℂ] H :=
    ContinuousLinearMap.snd ℂ H H - B.comp (ContinuousLinearMap.fst ℂ H H)
  let G := LinearMap.ker L.toLinearMap
  haveI : IsClosed (G : Set (H × H)) := L.isClosed_ker
  let u : H × H := (0, a)
  have hdist (w : H × H) (hw : w ∈ G) : δ ≤ dist u w := by
    have hw' : w.2 = B w.1 := sub_eq_zero.mp (show w.2 - B w.1 = 0 from hw)
    rw [dist_eq_norm]
    change δ ≤ max ‖(0 : H) - w.1‖ ‖a - w.2‖
    rw [zero_sub, norm_neg, hw']
    by_cases h : ‖w.1‖ < δ
    · exact (hbad w.1 h).trans (le_max_right _ _)
    · exact (le_of_not_gt h).trans (le_max_left _ _)
  have hq : δ ≤ ‖G.mkQL u‖ := by
    have hfiber (v : H × H) (hv : G.mkQL v = G.mkQL u) : δ ≤ ‖v‖ := by
      have hz : G.mkQL (u - v) = 0 := by rw [map_sub, hv, sub_self]
      have hm := (Submodule.Quotient.mk_eq_zero G).mp hz
      simpa only [dist_eq_norm, sub_sub_cancel] using hdist (u - v) hm
    first
    | change δ ≤ sInf ((norm : H × H → ℝ) '' {v | G.mkQL v = G.mkQL u})
      apply le_csInf ⟨‖u‖, u, rfl, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hfiber v hv
    | change δ ≤ ⨅ v : {w : H × H // G.mkQL w = G.mkQL u}, ‖v.val‖
      letI : Nonempty {w : H × H // G.mkQL w = G.mkQL u} := ⟨⟨u, rfl⟩⟩
      exact le_ciInf fun v => hfiber v.val v.property
    | have he : ‖G.mkQL u‖ = Metric.infDist u (G : Set (H × H)) := by
        first
        | rfl
        | change ‖(QuotientAddGroup.mk u : (H × H) ⧸ G.toAddSubgroup)‖ =
              Metric.infDist u (G.toAddSubgroup : Set _)
          exact?
        | exact?
      rw [he]
      have hne : (G : Set (H × H)).Nonempty := ⟨0, G.zero_mem⟩
      first | exact Metric.le_infDist hne hdist | exact?
  obtain ⟨g, hg, hgu⟩ := exists_dual_vector ℂ (G.mkQL u) (hδ.trans_le hq).ne'
  let F : H × H →L[ℂ] ℂ := g.comp G.mkQL
  let f : H →L[ℂ] ℂ := F.comp (ContinuousLinearMap.inr ℂ H H)
  have hF (v : H × H) : ‖F v‖ ≤ ‖v‖ := by
    have hmk : ‖G.mkQL v‖ ≤ ‖v‖ := by
      first
      | exact Submodule.Quotient.norm_mk_le G v
      | exact Submodule.Quotient.norm_mk_le v
      | change ‖(QuotientAddGroup.mk v : (H × H) ⧸ G.toAddSubgroup)‖ ≤ ‖v‖
        exact?
      | exact?
    calc
      _ ≤ ‖g‖ * ‖G.mkQL v‖ := g.le_opNorm _
      _ ≤ ‖v‖ := by simpa [hg] using hmk
  have hf : ‖f‖ ≤ 1 := by
    apply f.opNorm_le_bound zero_le_one
    intro z
    have h := hF ((0 : H), z)
    change ‖F (0, z)‖ ≤ max ‖(0 : H)‖ ‖z‖ at h
    change ‖F (0, z)‖ ≤ 1 * ‖z‖
    simpa only [norm_zero, max_eq_right (norm_nonneg z), one_mul] using h
  have hanchor : δ ≤ (f a).re := by
    exact hq.trans_eq (congrArg Complex.re hgu).symm
  have hgraph (w : H) : ‖f (B w)‖ ≤ ‖w‖ := by
    have hm : (w, B w) ∈ G := show B w - B w = 0 from sub_self _
    have hz := (Submodule.Quotient.mk_eq_zero G).mpr hm
    have he : f (B w) = -F (w, 0) := by
      apply eq_neg_iff_add_eq_zero.mpr
      change F (0, B w) + F (w, 0) = 0
      rw [← map_add, show ((0 : H), B w) + (w, 0) = (w, B w) from
        Prod.ext (zero_add w) (add_zero (B w))]
      change g (G.mkQL (w, B w)) = 0
      have hz' : G.mkQL (w, B w) = 0 := hz
      rw [hz', map_zero]
    rw [he, norm_neg]
    have h := hF (w, (0 : H))
    change ‖F (w, 0)‖ ≤ max ‖w‖ ‖(0 : H)‖ at h
    simpa only [norm_zero, max_eq_left (norm_nonneg w)] using h
  have hpower (v : H) : ‖f ((S ^ (n + 1)) v)‖ ≤ δ * ‖v‖ := by
    have hc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have he : B ((δ : ℂ) • v) = (S ^ (n + 1)) v := by
      change d • (S ^ (n + 1)) ((δ : ℂ) • v) = _
      rw [map_smul, smul_smul]
      simp [d, hc]
    have h := hgraph ((δ : ℂ) • v)
    rw [he, norm_smul] at h
    simpa [abs_of_pos hδ] using h

  refine ⟨(S ^ n) y, f, hx, hf, hanchor, ?_⟩
  intro A hAT
  have step (k : ℕ) (z : H) : (S ^ (k + 1)) z = S ((S ^ k) z) := by
    rw [pow_succ'] <;> rfl
  have hAS (z : H) : A (S z) = S (A z) := by
    change A ((t : ℂ) • T z) = (t : ℂ) • T (A z)
    rw [map_smul, hAT]
  have hcomm (k : ℕ) (z : H) : A ((S ^ k) z) = (S ^ k) (A z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (congrArg A (step k z)).trans
        ((hAS _).trans ((congrArg S ih).trans (step k (A z)).symm))
  have hid : (S ^ (n + 1)) (A y) = (t : ℂ) • A (T ((S ^ n) y)) := by
    rw [← hcomm, step]
    exact map_smul A (t : ℂ) _
  calc
    t * ‖f (A (T ((S ^ n) y)))‖ = ‖f ((S ^ (n + 1)) (A y))‖ := by
      simp [hid, norm_smul, abs_of_pos ht]
    _ ≤ δ * ‖A y‖ := hpower (A y)
    _ ≤ δ * ‖A‖ := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      exact (A.le_opNorm y).trans
        ((mul_le_mul_of_nonneg_left hy (norm_nonneg A)).trans_eq (mul_one _))
```
