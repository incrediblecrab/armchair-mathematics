```lean
open scoped Pointwise Topology

def box' (n : ℕ) (l h : ℝ) : Set (E n) := {x | ∀ i, x i ∈ Icc l h}

noncomputable def sweep' {d : ℕ} (K : Set (E d)) (v : E d) (t : ℝ) : Set (E d) :=
  K + ((fun s : ℝ => s • v) '' Icc 0 t)

noncomputable def down' (n : ℕ) : E n := WithLp.toLp 2 fun _ => (-1 : ℝ)

noncomputable def q' (n : ℕ) := sweep' (box' n 0 1) (down' n) 1

theorem gamma_smul' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    gamma (t • u) = t * gamma u := by
  have hm (a : ℝ) : max (t * a) 0 = t * max a 0 := by
    rcases le_total a 0 with h | h
    · simp [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht h)]
    · simp [max_eq_left h, max_eq_left (mul_nonneg ht h)]
  change max (∑ i, max (t * u i) 0) (∑ i, max (-(t * u i)) 0) = _
  simp only [← mul_neg, hm, ← Finset.mul_sum, gamma]
  rcases le_total (∑ i, max (u i) 0) (∑ i, max (-(u i)) 0) with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ht)]

noncomputable def atom' {n : ℕ} : Option (Fin n) → E n
  | none => 0
  | some i => EuclideanSpace.single i 1

theorem gamma_atom_sub' {n : ℕ} (i j : Option (Fin n)) :
    gamma (atom' i - atom' j) ≤ 1 := by
  have hn (a : Option (Fin n)) (k : Fin n) : 0 ≤ atom' a k := by
    cases a with
    | none => exact le_rfl
    | some a =>
      simp only [atom', EuclideanSpace.single_apply]
      split <;> norm_num
  have hs (a : Option (Fin n)) : (∑ k, atom' a k) ≤ 1 := by
    cases a with
    | none => simp [atom']
    | some a => simp [atom', EuclideanSpace.single_apply]
  change max (∑ k, max (atom' i k - atom' j k) 0)
    (∑ k, max (-(atom' i k - atom' j k)) 0) ≤ 1
  apply max_le
  · exact (Finset.sum_le_sum (fun k _ =>
      max_le (sub_le_self _ (hn j k)) (hn i k))).trans (hs i)
  · apply le_trans _ (hs j)
    apply Finset.sum_le_sum
    intro k _
    exact max_le (by linarith only [hn i k]) (hn j k)

theorem mem_q_of_inner' {n : ℕ} (y : E n) (hy : ∀ v : E n, ⟪v,y⟫ ≤ gamma v) :
    y ∈ q' n := by
  let F : Option (Fin n) → ℝ := fun i => ⟪atom' i,y⟫
  have h₀ : F none = 0 := by simp [F, atom']
  have hsome (i : Fin n) : F (some i) = y i := by
    simp [F, atom', EuclideanSpace.inner_single_left]
  have hpair (i j : Option (Fin n)) : F i - F j ≤ 1 := calc
    _ = ⟪atom' i - atom' j,y⟫ := by rw [inner_sub_left]
    _ ≤ _ := hy _
    _ ≤ 1 := gamma_atom_sub' i j
  obtain ⟨a,ha⟩ := (Set.finite_range F).isCompact.exists_isLeast
    (show (range F).Nonempty from ⟨F none, none, rfl⟩)
  obtain ⟨j,rfl⟩ := ha.1
  have hmin (i : Option (Fin n)) : F j ≤ F i := ha.2 ⟨i,rfl⟩
  let s := -(F j)
  have hs : s ∈ Icc 0 1 := by
    constructor <;> dsimp only [s] <;> linarith only [hmin none,hpair none j,h₀]
  refine ⟨y - s • down' n, ?_, s • down' n, ⟨s,hs,rfl⟩, sub_add_cancel _ _⟩
  intro i
  change 0 ≤ y i - s*(-1) ∧ y i - s*(-1) ≤ 1
  dsimp only [s]
  constructor <;> linarith only [hmin (some i), hpair (some i) j, hsome i]

theorem proj_sub_scaled_q' {n : ℕ} (K : Set (E n)) {c : ℝ} (hc : 0 < c)
    (hp : ∀ u : E n, ‖u‖ = 1 → projectionVolume K u ≤ c * gamma u) :
    projectionBody K ⊆ c • q' n := by
  intro x hx
  have h (v : E n) : ⟪v,x⟫ ≤ c * gamma v := by
    by_cases hz : v = 0
    · subst v
      simp [gamma]
    have hn := norm_pos_iff.mpr hz
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
    have hv : ‖v‖ • u = v := by simp [u, smul_smul, hn.ne']
    calc
      ⟪v,x⟫ = ‖v‖ * ⟪u,x⟫ := by rw [← real_inner_smul_left, hv]
      _ ≤ ‖v‖ * (c * gamma u) :=
        mul_le_mul_of_nonneg_left ((hx u hu).trans (hp u hu)) hn.le
      _ = c * gamma v := by rw [← hv, gamma_smul' u hn.le, hv]; ring
  refine ⟨c⁻¹ • x, mem_q_of_inner' _ (fun v => ?_), by simp [smul_smul, hc.ne']⟩
  rw [real_inner_smul_right]
  have hh := mul_le_mul_of_nonneg_left (h v) (inv_nonneg.mpr hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hh

theorem projection_finite' {n : ℕ} (K : Set (E n)) : volume (projectionBody K) ≠ ⊤ := by
  let b (i : Fin n) (s : ℝ) := projectionVolume K (EuclideanSpace.single i s)
  let B := Set.univ.pi (fun i : Fin n => Icc (-(b i (-1))) (b i 1))
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hv : volume ((WithLp.ofLp : E n → Fin n → ℝ) ⁻¹' B) = volume B :=
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hB.measurableSet.nullMeasurableSet
  have hsub : projectionBody K ⊆ (WithLp.ofLp : E n → Fin n → ℝ) ⁻¹' B := by
    intro x hx i _
    have h₁ := hx (EuclideanSpace.single i 1) (by simp [EuclideanSpace.norm_single])
    have h₂ := hx (EuclideanSpace.single i (-1)) (by simp [EuclideanSpace.norm_single])
    simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      neg_one_mul] at h₁ h₂
    exact ⟨by change -projectionVolume K _ ≤ x i; linarith only [h₂],h₁⟩
  exact (lt_of_le_of_lt (measure_mono hsub) (hv.trans_lt hB.measure_lt_top)).ne

theorem body_dilate' {n : ℕ} (S : Set (E n)) {c : ℝ} (hc : 0 ≤ c) :
    bodyVolume (c • S) = c^n * bodyVolume S := by
  rw [bodyVolume, Measure.addHaar_smul_of_nonneg volume hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc _)]
  simp [E, bodyVolume]
```
