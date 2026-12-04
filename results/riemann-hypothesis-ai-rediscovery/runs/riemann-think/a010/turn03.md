```lean
theorem liXiPull_reciprocal_local_denominator {R : ℝ} (hR : R < 1) :
    ∃ roots : List ℂ,
      (∀ w ∈ roots, w ∈ Metric.closedBall (0 : ℂ) R ∧ liXiPull w = 0 ∧
        ¬ ∃ x : ℝ, 0 ≤ x ∧ w = (x : ℂ)) ∧
      ∀ q : Polynomial ℂ,
        (roots.map (fun w => Polynomial.X - Polynomial.C w)).prod ∣ q →
        AnalyticOnNhd ℂ (fun z => q.eval z / liXiPull z)
          (Metric.closedBall (0 : ℂ) R) := by
  classical
  let K := Metric.closedBall (0 : ℂ) R
  let B (l : List ℂ) : Polynomial ℂ :=
    (l.map (fun w => Polynomial.X - Polynomial.C w)).prod
  let admissible (w : ℂ) : Prop :=
    w ∈ K ∧ liXiPull w = 0 ∧ ¬ ∃ x : ℝ, 0 ≤ x ∧ w = (x : ℂ)
  have hnorm {w : ℂ} (hw : w ∈ K) : ‖w‖ < 1 :=
    (show ‖w‖ ≤ R by simpa [K, Metric.mem_closedBall] using hw).trans_lt hR
  have hXi (w : ℂ) (hw : w ∈ K) : AnalyticAt ℂ liXiPull w := by
    have h1 : 1 - w ≠ 0 := by
      intro he
      have h := hnorm hw
      rw [← sub_eq_zero.mp he, norm_one] at h
      exact lt_irrefl _ h
    have hcoord : AnalyticAt ℂ (fun z : ℂ => (1 - z)⁻¹) w := by
      first
      | exact (analyticAt_const.sub analyticAt_id).inv h1
      | fun_prop (disch := assumption)
    have hH : AnalyticOnNhd ℂ cayleyFilledXi Set.univ :=
      cayleyFilledXi_entire.differentiableOn.analyticOnNhd isOpen_univ
    have hf := hH ((1 - w)⁻¹) (Set.mem_univ _)
    change AnalyticAt ℂ (cayleyFilledXi ∘ (fun z : ℂ => (1 - z)⁻¹)) w
    first | exact hf.comp hcoord | exact hf.comp w hcoord
  have axis (w : ℂ) (hw : w ∈ K) (hz : liXiPull w = 0) : admissible w := by
    refine ⟨hw, hz, ?_⟩
    rintro ⟨x, hx, rfl⟩
    have hx1 : x < 1 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hnorm hw
    let s : ℂ := (1 - (x : ℂ))⁻¹
    have he : s = (((1 - x)⁻¹ : ℝ) : ℂ) := by simp [s]
    have hs : 1 ≤ s.re := by
      rw [he, Complex.ofReal_re]
      exact (one_le_inv₀ (sub_pos.mpr hx1)).2 (by linarith)
    change cayleyFilledXi s = 0 at hz
    by_cases h1 : s = 1
    · rw [h1, cayleyFilledXi_endpoints.2] at hz
      exact one_ne_zero hz
    · exact riemannZeta_ne_zero_of_one_le_re hs
        ((cayleyFilledXi_eq_zero_iff (by linarith only [hs]) h1).mp hz)
  have loc (w : ℂ) (hw : w ∈ K) :
      ∃ l : List ℂ, (∀ z ∈ l, admissible z) ∧
        AnalyticAt ℂ (fun z => (B l).eval z / liXiPull z) w := by
    by_cases hz : liXiPull w = 0
    · have hm : MeromorphicAt (fun z => (liXiPull z)⁻¹) w :=
        (hXi w hw).meromorphicAt.inv
      obtain ⟨n, hn⟩ := hm
      refine ⟨List.replicate n w, ?_, ?_⟩
      · intro z h
        have he : z = w := by
          first
          | exact List.eq_of_mem_replicate h
          | exact (List.mem_replicate.mp h).2
          | exact?
        exact he ▸ axis w hw hz
      · change AnalyticAt ℂ (fun z : ℂ => (z - w) ^ n * (liXiPull z)⁻¹) w at hn
        simpa [B, List.map_replicate, List.prod_replicate, div_eq_mul_inv] using hn
    · refine ⟨[], by simp, ?_⟩
      simpa [B, one_div] using (hXi w hw).inv hz
  choose L hL hA using fun i : K => loc (i : ℂ) i.property
  let V (i : K) := {w : ℂ | AnalyticAt ℂ (fun z => (B (L i)).eval z / liXiPull z) w}
  have hV (i : K) : IsOpen (V i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    change AnalyticAt ℂ (fun z => (B (L i)).eval z / liXiPull z) w at hw
    exact hw.eventually_analyticAt
  have cover : K ⊆ ⋃ i : K, V i := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hA ⟨w, hw⟩⟩
  have compact : IsCompact K := isCompact_closedBall _ _
  obtain ⟨T, hT⟩ := compact.elim_finite_subcover V hV cover
  have merge (S : Finset K) : ∃ l : List ℂ, (∀ z ∈ l, admissible z) ∧
      ∀ i ∈ S, B (L i) ∣ B l := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨l, hl, hd⟩ := ih
      refine ⟨L i ++ l, ?_, ?_⟩
      · intro z hz
        exact (List.mem_append.mp hz).elim (hL i z) (hl z)
      · intro j hj
        rw [show B (L i ++ l) = B (L i) * B l by simp [B]]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨_, rfl⟩
        · exact dvd_mul_of_dvd_right (hd j hj) _
  obtain ⟨l, hl, hd⟩ := merge T
  refine ⟨l, hl, ?_⟩
  intro q hq w hw
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hT hw)
  obtain ⟨hiT, hiw⟩ := Set.mem_iUnion.mp hi
  obtain ⟨e, rfl⟩ := (hd i hiT).trans hq
  have he : AnalyticAt ℂ (fun z : ℂ => e.eval z) w := by
    first
    | exact e.analyticAt w
    | fun_prop
    | induction e using Polynomial.induction_on' with
      | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
      | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop
  have hf : AnalyticAt ℂ (fun z => (B (L i)).eval z / liXiPull z) w := hiw
  have hid : (fun z => (B (L i) * e).eval z / liXiPull z) =
      (fun z => ((B (L i)).eval z / liXiPull z) * e.eval z) := by
    funext z
    rw [Polynomial.eval_mul]
    ring
  rw [hid]
  exact hf.mul he
```
