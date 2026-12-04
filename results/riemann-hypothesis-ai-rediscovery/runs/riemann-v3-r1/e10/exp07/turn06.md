```lean
open Complex Metric Set Filter
open scoped Topology ComplexConjugate

theorem packet_logDeriv_germ {f : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), analyticOrderAt f p = ↑m ∧
      AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] p, logDeriv f z = (m : ℂ) / (z - p) + logDeriv g z := by
  obtain ⟨m, g, hg, hgp, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  refine ⟨m, g, hf.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hgp, he⟩, hg, hgp, ?_⟩
  have H : f =ᶠ[𝓝 p] (fun z => (z - p)^m * g z) := by
    change ∀ᶠ z in 𝓝 p, f z = (z - p)^m * g z
    simpa only [smul_eq_mul] using he
  have H' : ∀ᶠ z in 𝓝 p, f =ᶠ[𝓝 z] (fun w => (w - p)^m * g w) :=
    eventually_eventually_nhds.mpr H
  have Gn : ∀ᶠ z in 𝓝 p, g z ≠ 0 := hg.continuousAt.eventually_ne hgp
  filter_upwards [H'.filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    Gn.filter_mono nhdsWithin_le_nhds,
    show ∀ᶠ z : ℂ in 𝓝[≠] p, z ≠ p from self_mem_nhdsWithin] with z hE hA hG hzp
  have hd : HasDerivAt (fun w : ℂ => w - p) 1 z := (hasDerivAt_id z).sub_const p
  have hD := ((hd.pow m).mul hA.differentiableAt.hasDerivAt).congr_of_eventuallyEq hE
  change deriv f z / f z = (m : ℂ) / (z - p) + deriv g z / g z
  rw [hD.deriv, hE.eq_of_nhds]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Pi.pow_apply, Nat.succ_sub_one, mul_one, pow_succ (z - p) k]
    field_simp [hG, sub_ne_zero.mpr hzp]

theorem packet_zeta_analytic_left {p : ℂ} (hp : p.re < 1) :
    AnalyticAt ℂ riemannZeta p := by
  have ho : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z.re < 1} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    simpa using hz
  exact hd.analyticOnNhd ho p hp

theorem packet_zeta_not_null {p : ℂ} (hp : p.re < 1) :
    ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := by
  intro he
  have H := (he.filter_mono nhdsWithin_le_nhds).and (zeta_punctured_nonzero_left hp)
  obtain ⟨z, hz, hn⟩ := H.exists
  exact hn hz

theorem packet_remove_finite {D : Set ℂ} (S : Finset ℂ) (F : ℂ → ℂ)
    (haway : ∀ z ∈ D, z ∉ S → AnalyticAt ℂ F z)
    (hloc : ∀ p ∈ S, ∃ G : ℂ → ℂ, AnalyticAt ℂ G p ∧ F =ᶠ[𝓝[≠] p] G) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G D ∧ ∀ z ∉ S, G z = F z := by
  classical
  let G (z : ℂ) := if hz : z ∈ S then (hloc z hz).choose z else F z
  have avoid (T : Finset ℂ) {z : ℂ} (hz : z ∉ T) : ∀ᶠ w in 𝓝 z, w ∉ T :=
    T.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  refine ⟨G, ?_, fun z hz => by simp [G, hz]⟩
  intro z hz
  by_cases h : z ∈ S
  · obtain ⟨hA, hE⟩ := (hloc z h).choose_spec
    have HE : G =ᶠ[𝓝 z] (hloc z h).choose := by
      filter_upwards [avoid (S.erase z) (by simp : z ∉ S.erase z),
        eventually_nhdsWithin_iff.mp hE] with w hw he
      by_cases hwz : w = z
      · subst w
        simp [G, h]
      · have ho : w ∉ S := fun hS => hw (Finset.mem_erase.mpr ⟨hwz, hS⟩)
        simpa [G, ho] using he hwz
    exact hA.congr HE.symm
  · have HE : G =ᶠ[𝓝 z] F := (avoid S h).mono (fun w hw => by simp [G, hw])
    exact (haway z hz h).congr HE.symm

noncomputable def packetMultiplicity (p : ℂ) : ℕ :=
  (analyticOrderAt riemannZeta p).toNat

theorem packet_principal_sum_analytic (m : ℂ → ℕ) (A : Finset ℂ) {z : ℂ} (hz : z ∉ A) :
    AnalyticAt ℂ (fun w => ∑ q ∈ A, (m q : ℂ) / (w-q)) z := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  | @insert a A ha ih =>
    simp only [Finset.mem_insert, not_or] at hz
    simp only [Finset.sum_insert ha]
    exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr hz.1)).add (ih hz.2)

theorem packet_zeta_regular_part {D : Set ℂ} (S : Finset ℂ)
    (hD : ∀ z ∈ D, z.re < 1) (hS : ∀ p ∈ S, p ∈ D)
    (hn : ∀ z ∈ D, z ∉ S → riemannZeta z ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G D ∧ ∀ z ∉ S,
      G z = logDeriv riemannZeta z - ∑ p ∈ S, (packetMultiplicity p : ℂ) / (z-p) := by
  classical
  apply packet_remove_finite S
  · intro z hz hzS
    have ha := packet_zeta_analytic_left (hD z hz)
    have hL : AnalyticAt ℂ (logDeriv riemannZeta) z := ha.deriv.div ha (hn z hz hzS)
    exact hL.sub (packet_principal_sum_analytic packetMultiplicity S hzS)
  · intro p hp
    have hr := hD p (hS p hp)
    obtain ⟨m, g, hm, hg, hgp, he⟩ :=
      packet_logDeriv_germ (packet_zeta_analytic_left hr) (packet_zeta_not_null hr)
    have hM : packetMultiplicity p = m := by simp [packetMultiplicity, hm]
    have hL : AnalyticAt ℂ (logDeriv g) p := hg.deriv.div hg hgp
    refine ⟨_, hL.sub (packet_principal_sum_analytic packetMultiplicity (S.erase p)
      (by simp : p ∉ S.erase p)), ?_⟩
    filter_upwards [he] with z hz
    change logDeriv riemannZeta z - ∑ q ∈ S, (packetMultiplicity q : ℂ) / (z-q) =
      logDeriv g z - ∑ q ∈ S.erase p, (packetMultiplicity q : ℂ) / (z-q)
    rw [← Finset.add_sum_erase S (fun q => (packetMultiplicity q : ℂ) / (z-q)) hp, hz, hM]
    ring

theorem packet_finite_zeros {D : Set ℂ} (hD : IsCompact D)
    (hleft : ∀ z ∈ D, z.re < 1) :
    ∃ S : Finset ℂ, ∀ z, z ∈ S ↔ z ∈ D ∧ riemannZeta z = 0 := by
  classical
  let U (z : ℂ) : Set ℂ := {w | w = z ∨ riemannZeta w ≠ 0}
  have hU (z : ℂ) (hz : z ∈ D) : U z ∈ 𝓝 z := by
    filter_upwards [eventually_nhdsWithin_iff.mp
      (zeta_punctured_nonzero_left (hleft z hz))] with w hw
    by_cases he : w = z
    · exact Or.inl he
    · exact Or.inr (hw he)
  obtain ⟨t, _, hcov⟩ := hD.elim_nhds_subcover U hU
  refine ⟨t.filter (fun z => z ∈ D ∧ riemannZeta z = 0), fun z => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcov hz.1)
  obtain ⟨ht, hu⟩ := Set.mem_iUnion.mp hp
  rcases (show z = p ∨ riemannZeta z ≠ 0 from hu) with rfl | hn
  · exact ht
  · exact (hn hz.2).elim

theorem packet_circle_from_regular {c : ℂ} {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (m : ℂ → ℕ) (F G W : ℂ → ℂ)
    (hS : ∀ p ∈ S, p ∈ ball c R)
    (hG : AnalyticOnNhd ℂ G (closedBall c R))
    (hW : AnalyticOnNhd ℂ W (closedBall c R))
    (hreg : ∀ z ∈ sphere c R, G z = F z - ∑ p ∈ S, (m p : ℂ) / (z-p)) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * circleIntegral (fun z => W z * F z) c R =
      ∑ p ∈ S, (m p : ℂ) * W p := by
  classical
  let α := (2 * (Real.pi : ℂ) * I)⁻¹
  let B (A : Finset ℂ) (z : ℂ) :=
    W z * G z + ∑ p ∈ A, (z-p)⁻¹ * ((m p : ℂ) * W z)
  have incl (z : ℂ) (hz : z ∈ sphere c R) : z ∈ closedBall c R :=
    mem_closedBall.mpr (mem_sphere.mp hz).le
  have ha (z : ℂ) (hz : z ∈ closedBall c R) :
      AnalyticAt ℂ (fun w => W w * G w) z := (hW z hz).mul (hG z hz)
  have aux (A : Finset ℂ) (hi : ∀ p ∈ A, p ∈ ball c R) :
      ContinuousOn (B A) (sphere c R) ∧
        α * circleIntegral (B A) c R = ∑ p ∈ A, (m p : ℂ) * W p := by
    induction A using Finset.induction_on with
    | empty =>
      have hz := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
        (f := fun z => W z * G z) hR.le (s := (∅ : Set ℂ)) Set.countable_empty
        (fun z hz => (ha z hz).continuousAt.continuousWithinAt)
        (fun z hz => (ha z (ball_subset_closedBall hz.1)).differentiableAt)
      constructor
      · simpa only [B, Finset.sum_empty, add_zero] using
          (show ContinuousOn (fun z => W z * G z) (sphere c R) from
            fun z h => (ha z (incl z h)).continuousAt.continuousWithinAt)
      · simp [B, hz]
    | @insert p A hpA ih =>
      have hp := hi p (Finset.mem_insert_self _ _)
      obtain ⟨hAc, hAi⟩ := ih (fun q hq => hi q (Finset.mem_insert_of_mem hq))
      let V (z : ℂ) := (m p : ℂ) * W z
      let k (z : ℂ) := (z-p)⁻¹ * V z
      have hV (z : ℂ) (hz : z ∈ closedBall c R) : AnalyticAt ℂ V z :=
        analyticAt_const.mul (hW z hz)
      have hk : ContinuousOn k (sphere c R) := by
        intro z hz
        have hn : z ≠ p := by
          rintro rfl
          exact (ne_of_lt (mem_ball.mp hp)) (mem_sphere.mp hz)
        exact (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hn)).mul
          (hV z (incl z hz)).continuousAt).continuousWithinAt
      have hC : α * circleIntegral k c R = (m p : ℂ) * W p :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (f := V) (s := (∅ : Set ℂ)) Set.countable_empty hp
          (fun z hz => (hV z hz).continuousAt.continuousWithinAt)
          (fun z hz => (hV z (ball_subset_closedBall hz.1)).differentiableAt)
      have he : B (insert p A) = fun z => B A z + k z := by
        funext z
        simp only [B, k, V, Finset.sum_insert hpA]
        ring
      rw [he]
      refine ⟨hAc.add hk, ?_⟩
      rw [circleIntegral.integral_add (ContinuousOn.circleIntegrable hR.le hAc)
        (ContinuousOn.circleIntegrable hR.le hk), mul_add, hAi, hC, Finset.sum_insert hpA,
        add_comm]
  have hb : EqOn (fun z => W z * F z) (B S) (sphere c R) := by
    intro z hz
    have he : F z = G z + ∑ p ∈ S, (m p : ℂ) / (z-p) := by rw [hreg z hz]; ring
    simp only [B, he, mul_add, Finset.mul_sum, div_eq_mul_inv]
    congr 1
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [circleIntegral.integral_congr hR.le hb]
  exact (aux S hS).2

noncomputable def packetCircle (W : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * circleIntegral (fun z => W z * logDeriv riemannZeta z) c R

theorem packet_zeta_disk_sum {c : ℂ} {R : ℝ} (hR : 0 < R) (S : Finset ℂ)
    (hleft : ∀ z ∈ closedBall c R, z.re < 1)
    (hi : ∀ z ∈ S, z ∈ ball c R)
    (hn : ∀ z ∈ closedBall c R, z ∉ S → riemannZeta z ≠ 0)
    {W : ℂ → ℂ} (hW : AnalyticOnNhd ℂ W (closedBall c R)) :
    packetCircle W c R = ∑ p ∈ S, (packetMultiplicity p : ℂ) * W p := by
  obtain ⟨G, hG, hreg⟩ := packet_zeta_regular_part S hleft
    (fun p hp => ball_subset_closedBall (hi p hp)) hn
  apply packet_circle_from_regular hR S packetMultiplicity (logDeriv riemannZeta) G W hi hG hW
  intro z hz
  exact hreg z (fun h => (ne_of_lt (mem_ball.mp (hi z h))) (mem_sphere.mp hz))

theorem packet_excised_zeta_disk {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hleft : ∀ z ∈ closedBall c R, z.re < 1)
    (hb : ∀ z ∈ sphere c R, riemannZeta z ≠ 0)
    (J : Finset ℂ) (d : ℂ → ℂ) (r : ℂ → ℝ)
    (hsub : ∀ p ∈ J, closedBall (d p) (r p) ⊆ closedBall c R)
    (hp : ∀ p ∈ J, p ∈ ball (d p) (r p) ∧ riemannZeta p = 0)
    (hu : ∀ p ∈ J, ∀ z ∈ closedBall (d p) (r p), riemannZeta z = 0 → z = p) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ z ∈ closedBall c R ∧ riemannZeta z = 0 ∧ z ∉ J) ∧
      ∀ W : ℂ → ℂ, AnalyticOnNhd ℂ W (closedBall c R) →
        packetCircle W c R - ∑ p ∈ J, packetCircle W (d p) (r p) =
          ∑ p ∈ S, (packetMultiplicity p : ℂ) * W p := by
  classical
  obtain ⟨A, hA⟩ := packet_finite_zeros (isCompact_closedBall c R) hleft
  have hi (z : ℂ) (hz : z ∈ A) : z ∈ ball c R := by
    obtain ⟨hmem, hzero⟩ := (hA z).mp hz
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hmem)
      (fun he => hb z (mem_sphere.mpr he) hzero))
  have hJA : J ⊆ A := by
    intro p h
    obtain ⟨hp', hz⟩ := hp p h
    exact (hA p).mpr ⟨hsub p h (ball_subset_closedBall hp'), hz⟩
  refine ⟨A \ J, fun z => ?_, fun W hW => ?_⟩
  · rw [Finset.mem_sdiff, hA, and_assoc]
  · have outer := packet_zeta_disk_sum hR A hleft hi
        (fun z hz hnot hzero => hnot ((hA z).mpr ⟨hz, hzero⟩)) hW
    have inner (p : ℂ) (h : p ∈ J) :
        packetCircle W (d p) (r p) = (packetMultiplicity p : ℂ) * W p := by
      have hin := (hp p h).1
      have hr : 0 < r p := dist_nonneg.trans_lt (mem_ball.mp hin)
      have hk : ∀ z ∈ ({p} : Finset ℂ), z ∈ ball (d p) (r p) := by
        intro z hz
        simpa only [Finset.mem_singleton.mp hz] using hin
      have he := packet_zeta_disk_sum hr ({p} : Finset ℂ)
        (fun z hz => hleft z (hsub p h hz)) hk
        (fun z hz hnot hzero => hnot (Finset.mem_singleton.mpr (hu p h z hz hzero)))
        (fun z hz => hW z (hsub p h hz))
      simpa only [Finset.sum_singleton] using he
    rw [outer, Finset.sum_congr rfl inner]
    exact (eq_sub_of_add_eq (Finset.sum_sdiff hJA)).symm

theorem packet_notP_of_negative_sum {S : Finset ℂ} {W : ℂ → ℂ} {v : ℂ}
    (hS : ∀ p ∈ S, 0 < p.re ∧ p.re < 1 ∧ riemannZeta p = 0)
    (hline : ∀ p : ℂ, p.re = 1 / 2 → 0 ≤ (W p).re)
    (he : v = ∑ p ∈ S, (packetMultiplicity p : ℂ) * W p) (hneg : v.re < 0) : ¬ P := by
  intro hP
  rw [he, Complex.re_sum] at hneg
  apply (not_lt_of_ge (Finset.sum_nonneg (s := S) (f := fun p =>
    ((packetMultiplicity p : ℂ) * W p).re) ?_)) hneg
  intro p hp
  obtain ⟨hl, ht, hz⟩ := hS p hp
  have hnt : ¬ ∃ n : ℕ, p = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hl <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : p ≠ 1 := by rintro rfl; norm_num at ht
  have hn := hline p (hP p hz hnt h1)
  simpa [Complex.mul_re] using mul_nonneg (Nat.cast_nonneg (α := ℝ) (packetMultiplicity p)) hn
```
