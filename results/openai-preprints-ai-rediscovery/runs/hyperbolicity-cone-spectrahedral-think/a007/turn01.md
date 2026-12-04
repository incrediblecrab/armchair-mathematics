```lean
/-- Applied to the nonvanishing locus of a homogeneous polynomial, this gives
coordinates in which the entire punctured nonnegative orthant lies in the
component of `e`. It does not require that component to be convex. -/
theorem exists_orthant_chart_in_component {ι : Type} [Fintype ι]
    (e : ι → ℝ) (he : e ≠ 0) {U : Set (ι → ℝ)} (hU : U ∈ nhds e)
    (hscale : ∀ a : ℝ, 0 < a → ∀ y ∈ U, a • y ∈ U) :
    ∃ B : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), B (fun _ => 1) = e ∧
      ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 →
        B z ∈ connectedComponentIn U e := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
    by_contra! h
    exact he (funext h)
  letI : Nonempty ι := ⟨k⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let c : ℝ := (r / 2) / n
  have hc : 0 < c := div_pos (half_pos hr) hn
  let m (z : ι → ℝ) : ℝ := (∑ i, z i) / n
  have hmconst (b : ℝ) : m (fun _ => b) = b := by
    have h : (∑ _i : ι, b) = n * b := by simp [n, nsmul_eq_mul]
    change (∑ _i : ι, b) / n = b
    rw [h]
    field_simp [hn.ne'] <;> ring
  have hma (v w : ι → ℝ) : m (v + w) = m v + m w := by
    simp [m, Finset.sum_add_distrib, add_div]
  have hms (a : ℝ) (v : ι → ℝ) : m (a • v) = a * m v := by
    change (∑ i, a * v i) / n = a * ((∑ i, v i) / n)
    rw [← Finset.mul_sum, mul_div_assoc]
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun z i => m z * e i + c * (z i - z k)
      map_add' := by
        intro v w
        funext i
        change m (v + w) * e i + c * ((v i + w i) - (v k + w k)) =
          (m v * e i + c * (v i - v k)) + (m w * e i + c * (w i - w k))
        rw [hma]
        ring
      map_smul' := by
        intro a v
        funext i
        change m (a • v) * e i + c * (a * v i - a * v k) =
          a * (m v * e i + c * (v i - v k))
        rw [hms]
        ring }
  have hker (v : ι → ℝ) (hv : L v = 0) : v = 0 := by
    have h (i : ι) : m v * e i + c * (v i - v k) = 0 := congrFun hv i
    have hmk : m v * e k = 0 := by simpa only [sub_self, mul_zero, add_zero] using h k
    have hm : m v = 0 := (mul_eq_zero.mp hmk).resolve_right hk
    have hconst : v = fun _ => v k := by
      funext i
      have hh : c * (v i - v k) = 0 := by simpa only [hm, zero_mul, zero_add] using h i
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc.ne')
    have hvk : v k = 0 := calc
      v k = m (fun _ => v k) := (hmconst _).symm
      _ = m v := congrArg m hconst.symm
      _ = 0 := hm
    exact hconst.trans (funext fun _ => hvk)
  have hinj : Function.Injective L := by
    intro v w h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  have hsur : Function.Surjective L := by
    first
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    | exact (FiniteDimensional.injective_iff_surjective L).mp hinj
    | exact (FiniteDimensional.injective_iff_surjective).mp hinj
    | exact?
  let B := LinearEquiv.ofBijective L ⟨hinj, hsur⟩
  have he1 : B (fun _ => 1) = e := by
    funext i
    change m (fun _ => 1) * e i + c * (1 - 1) = e i
    rw [hmconst]
    ring
  let C : Set (ι → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ 0 < m z}
  have hsle {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (i : ι) : z i ≤ ∑ j, z j :=
    Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)
  have him : B '' C ⊆ U := by
    rintro _ ⟨z, ⟨hz, hm⟩, rfl⟩
    let S : ℝ := ∑ j, z j
    let y : ι → ℝ := fun i => e i + c * (z i - z k) / m z
    have hbound : c * S = (r / 2) * m z := by dsimp only [c, S, m]; ring
    have hyest (i : ι) : |y i - e i| ≤ r / 2 := by
      have hi : z i ≤ S := hsle hz i
      have hk' : z k ≤ S := hsle hz k
      have hl := mul_le_mul_of_nonneg_left
        (show -S ≤ z i - z k by linarith [hz i]) hc.le
      have hu := mul_le_mul_of_nonneg_left
        (show z i - z k ≤ S by linarith [hz k]) hc.le
      have hy : y i - e i = c * (z i - z k) / m z := by dsimp only [y]; ring
      rw [hy, abs_le]
      constructor
      · apply (le_div_iff₀ hm).2
        simpa only [mul_neg, neg_mul, hbound] using hl
      · apply (div_le_iff₀ hm).2
        simpa only [hbound] using hu
    have hyU : y ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ (half_lt_self hr)
      have bound (i : ι) : ‖(y - e) i‖ ≤ r / 2 := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hyest i
      exact (pi_norm_le_iff_of_nonneg (half_pos hr).le).2 bound
    have heq : B z = m z • y := by
      funext i
      change m z * e i + c * (z i - z k) =
        m z * (e i + c * (z i - z k) / m z)
      field_simp [hm.ne'] <;> ring
    rw [heq]
    exact hscale _ hm _ hyU
  have hcv : Convex ℝ C := by
    intro v hv w hw a b ha hb hab
    obtain ⟨hv, hmv⟩ := hv
    obtain ⟨hw, hmw⟩ := hw
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))
    · change 0 < m (a • v + b • w)
      rw [hma, hms, hms]
      rcases lt_or_eq_of_le ha with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hmv) (mul_nonneg hb hmw.le)
      · have hb' : 0 < b := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha hmv.le) (mul_pos hb' hmw)
  have h1 : (fun _ : ι => (1 : ℝ)) ∈ C := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    rw [hmconst]
    norm_num
  have hce : e ∈ B '' C := ⟨_, h1, he1⟩
  have hcont : Continuous B := B.toLinearMap.continuous_of_finiteDimensional
  have hpre : IsPreconnected (B '' C) := hcv.isPreconnected.image B hcont.continuousOn
  have hsub : B '' C ⊆ connectedComponentIn U e := by
    first
    | exact hpre.subset_connectedComponentIn hce him
    | exact hpre.subset_connectedComponentIn him hce
    | exact?
  refine ⟨B, he1, ?_⟩
  intro z hz hne
  have hsum : 0 < ∑ j, z j := by
    by_contra! hh
    exact hne (funext fun i => le_antisymm ((hsle hz i).trans hh) (hz i))
  exact hsub ⟨z, ⟨hz, div_pos hsum hn⟩, rfl⟩
```
