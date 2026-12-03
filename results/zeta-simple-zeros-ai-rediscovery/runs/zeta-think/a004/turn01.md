```lean
open Filter Set Complex
open scoped Topology

theorem exists_uniform_slit_strip_of_boundary_residues
    (Q : ℂ → ℂ) (c b t : ℝ)
    (hboundary : ∀ y ∈ Icc b t,
      (ContinuousAt Q (⟨c, y⟩ : ℂ) ∧ Q ⟨c, y⟩ ∈ Complex.slitPlane) ∨
      ∃ r : ℂ, 0 < r.re ∧
        Tendsto (fun z : ℂ => (z - (⟨c, y⟩ : ℂ)) * Q z)
          (nhdsWithin (⟨c, y⟩ : ℂ) {z : ℂ | c < z.re}) (𝓝 r)) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, c < z.re → z.re ≤ c + η →
      z.im ∈ Icc b t → Q z ∈ Complex.slitPlane := by
  classical
  by_contra hno
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hcounter (n : ℕ) : ∃ z : ℂ, c < z.re ∧ z.re ≤ c + d n ∧
      z.im ∈ Icc b t ∧ Q z ∉ Complex.slitPlane := by
    by_contra hn
    apply hno
    refine ⟨d n, hd n, ?_⟩
    intro z h₁ h₂ h₃
    by_contra h₄
    exact hn ⟨z, h₁, h₂, h₃, h₄⟩
  choose z hleft hright him hout using hcounter
  obtain ⟨y, hy, φ, hφ, hφy⟩ :=
    (isCompact_Icc : IsCompact (Icc b t)).tendsto_subseq him
  let p : ℂ := ⟨c, y⟩
  have hdlim : Tendsto d atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)
    first | exact tendsto_one_div_add_atTop_nhds_zero_nat | exact?
  have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hu : Tendsto (fun n => c + d n) atTop (𝓝 c) := by
    simpa only [add_zero] using hc.add hdlim
  have hre : Tendsto (fun n => (z n).re) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hc hu (fun n => (hleft n).le) hright
  have hsubRe : Tendsto (fun n => (z (φ n)).re) atTop (𝓝 p.re) :=
    hre.comp hφ.tendsto_atTop
  have hsubIm : Tendsto (fun n => (z (φ n)).im) atTop (𝓝 p.im) := hφy
  have hlim : Tendsto (fun n => z (φ n)) atTop (𝓝 p) := by
    have hR : Tendsto (fun n => ((z (φ n)).re : ℂ)) atTop (𝓝 (p.re : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hsubRe
    have hI : Tendsto (fun n => ((z (φ n)).im : ℂ)) atTop (𝓝 (p.im : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hsubIm
    have hRI : Tendsto (fun n => ((z (φ n)).re : ℂ) + ((z (φ n)).im : ℂ) * I)
        atTop (𝓝 ((p.re : ℂ) + (p.im : ℂ) * I)) :=
      hR.add (hI.mul_const I)
    simpa only [Complex.re_add_im] using hRI
  have hwithin : Tendsto (fun n => z (φ n)) atTop
      (nhdsWithin p {w : ℂ | c < w.re}) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun n => hleft (φ n))⟩
  rcases hboundary y hy with ⟨hQ, hmem⟩ | ⟨r, hr, hres⟩
  · have ho : IsOpen Complex.slitPlane := by
      first | exact Complex.isOpen_slitPlane | exact?
    have hev : ∀ᶠ n : ℕ in atTop, Q (z (φ n)) ∈ Complex.slitPlane :=
      (hQ.tendsto.comp hlim).eventually (ho.mem_nhds hmem)
    obtain ⟨n, hn⟩ := hev.exists
    exact hout (φ n) hn
  · have hres' : Tendsto (fun n => ((z (φ n) - p) * Q (z (φ n))).re)
        atTop (𝓝 r.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hres.comp hwithin)
    have hev : ∀ᶠ n : ℕ in atTop, 0 < ((z (φ n) - p) * Q (z (φ n))).re :=
      hres'.eventually (Ioi_mem_nhds hr)
    obtain ⟨n, hn⟩ := hev.exists
    let w := z (φ n)
    have hslit : Q w ∈ Complex.slitPlane ↔ 0 < (Q w).re ∨ (Q w).im ≠ 0 := by
      first | rfl | exact?
    have hnot : ¬ (0 < (Q w).re ∨ (Q w).im ≠ 0) :=
      fun h => hout (φ n) (hslit.mpr h)
    push_neg at hnot
    have hl : 0 ≤ w.re - p.re := sub_nonneg.mpr (hleft (φ n)).le
    change 0 < ((w - p) * Q w).re at hn
    rw [Complex.mul_re, Complex.sub_re, hnot.2, mul_zero, sub_zero] at hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hl hnot.1)) hn
```
