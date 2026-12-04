```lean
/-- A certificate for centrally symmetric polytopes described by slabs.
Take `G i j` to be the squared area of the parallelogram on slab normals `i,j`.
The row bound makes `v ↦ (∑ j, w j * ‖v × n j‖²) / D` a feasible squared
support function for an inscribed ellipsoid. The last bound controls its
determinant on *every* orthonormal two-frame, using the same weights. -/
theorem polarSlab_simultaneous_ellipse_certificate
    {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (M : ℝ)
    (hs : ∀ i j, G i j = G j i) (hn : ∀ i j, 0 ≤ G i j)
    (hM : ∀ i j, G i j ≤ M) (hp : ∃ i j, 0 < G i j) :
    ∃ (w : ι → ℝ) (D : ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ 0 < D ∧ D ≤ M ∧
      (∀ i, (∑ j, w j * G i j) ≤ D) ∧
      ∀ x y z : ι → ℝ,
        (∀ i j, G i j =
          (x i * y j - y i * x j)^2 +
          (x i * z j - z i * x j)^2 +
          (y i * z j - z i * y j)^2) →
        D / 2 ≤
          ((∑ i, w i * y i * y i) + (∑ i, w i * z i * z i)) *
          ((∑ i, w i * x i * x i) + (∑ i, w i * z i * z i)) -
          (∑ i, w i * x i * y i)^2 := by
  classical
  obtain ⟨i₀, j₀, hij⟩ := hp
  let S : Set (ι → ℝ) :=
    Icc (fun _ => 0) (fun _ => 1) ∩ {v | (∑ i, v i) = 1}
  have hcompact : IsCompact S := by
    apply isCompact_Icc.inter_right
    exact isClosed_eq (by fun_prop) continuous_const
  have memS {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv' : (∑ i, v i) = 1) :
      v ∈ S := by
    refine ⟨⟨hv, ?_⟩, hv'⟩
    intro i
    calc
      v i ≤ ∑ j, v j :=
        Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
      _ = 1 := hv'
  let e (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0
  have he (i : ι) : e i ∈ S := by
    apply memS
    · intro j
      by_cases h : i = j <;> simp [e, h]
    · simp [e]
  let mix (t : ℝ) (v u : ι → ℝ) : ι → ℝ :=
    fun i => (1-t) * v i + t * u i
  have mix_mem {v u : ι → ℝ} (hv : v ∈ S) (hu : u ∈ S)
      {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : mix t v u ∈ S := by
    apply memS
    · intro j
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hv.1.1 j))
        (mul_nonneg ht (hu.1.1 j))
    · have h₁ : (∑ i, v i) = 1 := hv.2
      have h₂ : (∑ i, u i) = 1 := hu.2
      simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
      ring
  let B (v u : ι → ℝ) := ∑ i, v i * ∑ j, u j * G i j
  have symB (v u : ι → ℝ) : B v u = B u v := by
    simp only [B, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i j]
    ring
  have leftB (t : ℝ) (v u a : ι → ℝ) :
      B (mix t v u) a = (1-t) * B v a + t * B u a := by
    calc
      _ = ∑ i, ((1-t) * (v i * ∑ j, a j * G i j) +
          t * (u i * ∑ j, a j * G i j)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [mix]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have rightB (t : ℝ) (a v u : ι → ℝ) :
      B a (mix t v u) = (1-t) * B a v + t * B a u := by
    rw [symB a (mix t v u), leftB, symB v a, symB u a]
  have quadB (t : ℝ) (v u : ι → ℝ) :
      B (mix t v u) (mix t v u) =
        (1-t)^2 * B v v + 2*t*(1-t) * B v u + t^2 * B u u := by
    rw [leftB, rightB, rightB, symB u v]
    ring
  have rowB (i : ι) (v : ι → ℝ) : B (e i) v = ∑ j, v j * G i j := by
    simp [B, e, ite_mul]
  have entryB (i j : ι) : B (e i) (e j) = G i j := by
    rw [rowB]
    simp [e, ite_mul]
  have hcont : Continuous (fun v : ι → ℝ => B v v) := by
    dsimp only [B]
    fun_prop
  obtain ⟨w, hw, hmax⟩ :=
    hcompact.exists_isMaxOn ⟨e i₀, he i₀⟩ hcont.continuousOn
  have maximal {v : ι → ℝ} (hv : v ∈ S) : B v v ≤ B w w := hmax hv
  have hw₀ : ∀ i, 0 ≤ w i := hw.1.1
  have hw₁ : (∑ i, w i) = 1 := hw.2
  have hpos : 0 < B w w := by
    have H := maximal (mix_mem (he i₀) (he j₀)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
    simp only [quadB, entryB] at H
    nlinarith only [H, hij, hn i₀ i₀, hn j₀ j₀]
  have hupper : B w w ≤ M := by
    calc
      _ ≤ ∑ i, w i * ∑ j, w j * M := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw₀ i)
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hM i j) (hw₀ j)
      _ = M := by simp only [← Finset.sum_mul, hw₁, one_mul]
  have hrow (i : ι) : (∑ j, w j * G i j) ≤ B w w := by
    rw [← rowB i w, symB (e i) w]
    by_contra! hbad
    let F := B w w
    let R := B w (e i)
    have hF : 0 < F := hpos
    have hFR : F < R := hbad
    have hR : 0 < 2 * R := by linarith
    let t := (R-F)/(2*R)
    have ht : 0 < t := div_pos (sub_pos.mpr hFR) hR
    have ht' : t ≤ 1 := (div_le_one hR).mpr (by linarith)
    have htR : t * (2*R) = R-F := div_mul_cancel₀ _ hR.ne'
    have hm : t * (t * (2*R)) = t * (R-F) :=
      congrArg (fun a : ℝ => t*a) htR
    have H := maximal (mix_mem hw (he i) ht.le ht')
    rw [quadB, entryB] at H
    change (1-t)^2*F + 2*t*(1-t)*R + t^2*G i i ≤ F at H
    nlinarith only [H, hm, mul_pos ht (sub_pos.mpr hFR),
      mul_nonneg (sq_nonneg t) (add_nonneg hF.le (hn i i))]
  refine ⟨w, B w w, hw₀, hw₁, hpos, hupper, hrow, ?_⟩
  have minor (a b : ι → ℝ) :
      (∑ i, w i * ∑ j, w j * (a i*b j - b i*a j)^2) =
      2 * ((∑ i, w i*a i*a i) * (∑ i, w i*b i*b i) -
           (∑ i, w i*a i*b i)^2) := by
    have row (i : ι) :
        (∑ j, w j * (a i*b j - b i*a j)^2) =
        (a i)^2 * (∑ j, w j*b j*b j) + (b i)^2 * (∑ j, w j*a j*a j) -
        (2*a i*b i) * (∑ j, w j*a j*b j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      _ = ∑ i, ((w i*a i*a i) * (∑ j, w j*b j*b j) +
                (w i*b i*b i) * (∑ j, w j*a j*a j) -
                (w i*a i*b i) * (2 * ∑ j, w j*a j*b j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [row]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
  intro x y z hg
  have H : B w w =
      (∑ i, w i * ∑ j, w j * (x i*y j - y i*x j)^2) +
      (∑ i, w i * ∑ j, w j * (x i*z j - z i*x j)^2) +
      (∑ i, w i * ∑ j, w j * (y i*z j - z i*y j)^2) := by
    simp only [B, hg, mul_add, Finset.sum_add_distrib]
  rw [minor x y, minor x z, minor y z] at H
  nlinarith only [H, sq_nonneg (∑ i, w i*z i*z i),
    sq_nonneg (∑ i, w i*x i*z i), sq_nonneg (∑ i, w i*y i*z i)]
```
