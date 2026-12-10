import QuantumRACSharing.Reduction

/-!
# The vector inequality, its geometry, the odd sizes, and the final assembly (layers L2 and L5)

`EllipsoidBound n` is the vector inequality in the eigenframe of `Q = (T₁ᵀT₁ + T₂ᵀT₂)/2`:
for `q ∈ [1/2, 1]` and `a_j² + ‖t_j‖² ≤ 1`, the vectors `v_j = (√q a_j, √(1−q) t_j)` have
`E‖Σ_j s_j v_j‖ ≤ β_n = E|Σ_j s_j|`.

* `meanNorm_le_beta`: the channel constraint puts every `v_j` of `reduction` in one such ellipsoid.
* `classicalValue_eq`: `1/2 + β_n/(2n) = S_C(n, 2)`.
* `ellipsoidBound_odd`: deleting one coordinate, `β_{n+1} = (n+1)β_n/n` for even `n`.
* `sharingBound_of_ellipsoidBound`: the final theorem from `EllipsoidBound n` for even `n ≥ 4`.
-/

open Matrix

namespace QuantumRAC

/-- `β_n = E|Σ_j s_j|` over uniform signs. -/
noncomputable def beta (n : ℕ) : ℝ := (1 / 2 ^ n) * ∑ x : Fin n → Fin 2, |∑ j, sgn (x j)|

/-- The vectors `(√q a_j, √(1−q) t_j)`. -/
noncomputable def ellVec {n : ℕ} (q : ℝ) (a : Fin n → ℝ) (t : Fin n → Fin 2 → ℝ) : Fin n → V3 :=
  fun j => ![Real.sqrt q * a j, Real.sqrt (1 - q) * t j 0, Real.sqrt (1 - q) * t j 1]

/-- The vector inequality for `n` vectors in a common ellipsoid with squared semiaxes
`(q, 1 − q, 1 − q)`, `1/2 ≤ q ≤ 1`. -/
def EllipsoidBound (n : ℕ) : Prop :=
  ∀ q : ℝ, 1 / 2 ≤ q → q ≤ 1 → ∀ (a : Fin n → ℝ) (t : Fin n → Fin 2 → ℝ),
    (∀ j, a j ^ 2 + t j ⬝ᵥ t j ≤ 1) → meanNorm n (ellVec q a t) ≤ beta n


open Matrix
open scoped BigOperators Matrix InnerProductSpace

private noncomputable def ellGram (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ((∑ k, T₁ k i * T₁ k j) + (∑ k, T₂ k i * T₂ k j)) / 2

private lemma ellGram_hermitian (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    (ellGram T₁ T₂).IsHermitian := by
  change (ellGram T₁ T₂)ᴴ = ellGram T₁ T₂
  ext i j
  simp [ellGram, Matrix.conjTranspose_apply, mul_comm]

private lemma ellGram_form (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) (z : V3) :
    z ⬝ᵥ (ellGram T₁ T₂ *ᵥ z) =
      ((T₁ *ᵥ z) ⬝ᵥ (T₁ *ᵥ z) + (T₂ *ᵥ z) ⬝ᵥ (T₂ *ᵥ z)) / 2 := by
  simp [ellGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma ell_dot_nonneg (x : V3) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma ell_dot_sq (x o : V3) (ho : o ⬝ᵥ o ≤ 1) :
    (x ⬝ᵥ o) ^ 2 ≤ x ⬝ᵥ x := by
  calc
    (x ⬝ᵥ o) ^ 2 ≤ (x ⬝ᵥ x) * (o ⬝ᵥ o) := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith only [sq_nonneg (x 0 * o 1 - x 1 * o 0),
        sq_nonneg (x 0 * o 2 - x 2 * o 0),
        sq_nonneg (x 1 * o 2 - x 2 * o 1)]
    _ ≤ x ⬝ᵥ x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ho (ell_dot_nonneg x)

private lemma ell_support (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) (o₁ o₂ z : V3)
    (h₁ : o₁ ⬝ᵥ o₁ ≤ 1) (h₂ : o₂ ⬝ᵥ o₂ ≤ 1) :
    (z ⬝ᵥ ((1 / 2 : ℝ) • (T₁ᵀ *ᵥ o₁ + T₂ᵀ *ᵥ o₂))) ^ 2 ≤
      z ⬝ᵥ (ellGram T₁ T₂ *ᵥ z) := by
  have hz : z ⬝ᵥ ((1 / 2 : ℝ) • (T₁ᵀ *ᵥ o₁ + T₂ᵀ *ᵥ o₂)) =
      ((T₁ *ᵥ z) ⬝ᵥ o₁ + (T₂ *ᵥ z) ⬝ᵥ o₂) / 2 := by
    simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hz, ellGram_form]
  nlinarith only [ell_dot_sq (T₁ *ᵥ z) o₁ h₁, ell_dot_sq (T₂ *ᵥ z) o₂ h₂,
    sq_nonneg ((T₁ *ᵥ z) ⬝ᵥ o₁ - (T₂ *ᵥ z) ⬝ᵥ o₂)]

private lemma ell_sorted_frame (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (hT : ChannelConstraint T₁ T₂) :
    ∃ (E : Matrix (Fin 3) (Fin 3) ℝ) (L : Fin 3 → ℝ),
      (∀ i j, E i ⬝ᵥ E j = if i = j then 1 else 0) ∧
      (∀ i, ellGram T₁ T₂ *ᵥ E i = L i • E i) ∧
      (∀ i, 0 ≤ L i) ∧ (∀ i, L i ≤ L 0) ∧
      (∀ i j, i ≠ j → L i + L j ≤ 1) := by
  classical
  let hQ := ellGram_hermitian T₁ T₂
  let b := hQ.eigenvectorBasis
  let L : Fin 3 → ℝ := hQ.eigenvalues
  -- Pointwise evaluation gives `WithLp.ofLp (b i)` without needing a coercion
  -- between an entire EuclideanSpace vector and a matrix row.
  let f : Fin 3 → V3 := fun i => WithLp.ofLp (b i)
  have ho (i j : Fin 3) : f i ⬝ᵥ f j = if i = j then 1 else 0 := by
    have H : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at H
    exact H
  have he (i : Fin 3) : ellGram T₁ T₂ *ᵥ f i = L i • f i := by
    first
    | exact hQ.mulVec_eigenvectorBasis i
    | simpa [f, L, b] using hQ.mulVec_eigenvectorBasis i
  have hn (i : Fin 3) : f i ⬝ᵥ f i = 1 := by simpa using ho i i
  have hz (i j : Fin 3) (hij : i ≠ j) : f i ⬝ᵥ f j = 0 := by
    simpa [hij] using ho i j
  have hval (i : Fin 3) :
      L i = ((T₁ *ᵥ f i) ⬝ᵥ (T₁ *ᵥ f i) + (T₂ *ᵥ f i) ⬝ᵥ (T₂ *ᵥ f i)) / 2 := by
    have hm : f i ⬝ᵥ (L i • f i) = L i * (f i ⬝ᵥ f i) := by
      simp [dotProduct, Fin.sum_univ_three] <;> ring
    have H := ellGram_form T₁ T₂ (f i)
    rwa [he i, hm, hn i, mul_one] at H
  have hpos (i : Fin 3) : 0 ≤ L i := by
    linarith only [hval i, ell_dot_nonneg (T₁ *ᵥ f i), ell_dot_nonneg (T₂ *ᵥ f i)]
  have hpair (i j : Fin 3) (hij : i ≠ j) : L i + L j ≤ 1 := by
    linarith only [hval i, hval j,
      hT (f i) (f j) (hn i) (hn j) (hz i j hij),
      hT (f j) (f i) (hn j) (hn i) (hz j i hij.symm)]
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3)) L Finset.univ_nonempty
  let p : Equiv.Perm (Fin 3) := Equiv.swap 0 k
  have hp : p 0 = k := by simp [p]
  refine ⟨fun i => f (p i), fun i => L (p i), ?_, fun i => he (p i),
    fun i => hpos (p i), ?_, ?_⟩
  · intro i j
    simpa using ho (p i) (p j)
  · intro i
    change L (p i) ≤ L (p 0)
    rw [hp]
    exact hk (p i) (Finset.mem_univ _)
  · intro i j hij
    exact hpair (p i) (p j) (fun h => hij (p.injective h))

private lemma ell_pull (E : Matrix (Fin 3) (Fin 3) ℝ) (u v : V3) :
    (Eᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (E *ᵥ v) := by
  simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma ell_mv_assoc (A B : Matrix (Fin 3) (Fin 3) ℝ) (u : V3) :
    A *ᵥ (B *ᵥ u) = (A * B) *ᵥ u := by
  first
  | rw [Matrix.mulVec_mulVec]
  | funext i
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma ell_rows_one (E : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, E i ⬝ᵥ E j = if i = j then 1 else 0) : E * Eᵀ = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using h i j

private lemma ell_parseval (E : Matrix (Fin 3) (Fin 3) ℝ) (h : E * Eᵀ = 1) (x : V3) :
    (E *ᵥ x) ⬝ᵥ (E *ᵥ x) = x ⬝ᵥ x := by
  have h' : Eᵀ * E = 1 := by
    first
    | exact Matrix.mul_eq_one_comm.mp h
    | exact mul_eq_one_comm.mp h
  calc
    _ = (Eᵀ *ᵥ (E *ᵥ x)) ⬝ᵥ x := (ell_pull E (E *ᵥ x) x).symm
    _ = x ⬝ᵥ x := by rw [ell_mv_assoc, h', Matrix.one_mulVec]

private lemma ell_mean_rotate {n : ℕ} (E : Matrix (Fin 3) (Fin 3) ℝ)
    (h : E * Eᵀ = 1) (v : Fin n → V3) :
    meanNorm n (fun j => E *ᵥ v j) = meanNorm n v := by
  classical
  unfold meanNorm
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have hx : (∑ j, sgn (x j) • (E *ᵥ v j)) = E *ᵥ (∑ j, sgn (x j) • v j) := by
    funext k
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
      mul_left_comm]
  rw [hx, ell_parseval E h]

private lemma ell_eigen_form (Q E : Matrix (Fin 3) (Fin 3) ℝ) (L : Fin 3 → ℝ)
    (hrows : E * Eᵀ = 1) (he : ∀ i, Q *ᵥ E i = L i • E i) (u : V3) :
    (Eᵀ *ᵥ u) ⬝ᵥ (Q *ᵥ (Eᵀ *ᵥ u)) = ∑ i, L i * u i ^ 2 := by
  let d : V3 := fun i => L i * u i
  have hmove : Q *ᵥ (Eᵀ *ᵥ u) = Eᵀ *ᵥ d := by
    funext i
    have h (j : Fin 3) : (∑ k, Q i k * E j k) = L j * E j i := congrFun (he j) i
    calc
      _ = ∑ j, u j * (∑ k, Q i k * E j k) := by
        simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three] <;> ring
      _ = ∑ j, u j * (L j * E j i) := by simp only [h]
      _ = _ := by
        simp [d, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hmove, ell_pull, ell_mv_assoc E Eᵀ, hrows, Matrix.one_mulVec]
  simp [d, dotProduct, Fin.sum_univ_three] <;> ring

private noncomputable def ellAxes (q : ℝ) : V3 :=
  ![Real.sqrt q, Real.sqrt (1 - q), Real.sqrt (1 - q)]

private lemma ell_pick_axes (L : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ L i)
    (hm : ∀ i, L i ≤ L 0) (hp : ∀ i j, i ≠ j → L i + L j ≤ 1) :
    ∃ q : ℝ, 1 / 2 ≤ q ∧ q ≤ 1 ∧ ∀ i, L i ≤ (ellAxes q i) ^ 2 := by
  let q := max (1 / 2 : ℝ) (L 0)
  have ht : L 0 ≤ 1 := by linarith only [hp 0 1 (by decide), hn 1]
  have hh : 1 / 2 ≤ q := le_max_left _ _
  have hq : q ≤ 1 := max_le (by norm_num) ht
  have hq0 : 0 ≤ q := by linarith only [hh]
  have hr (i : Fin 3) (hi : i ≠ 0) : L i ≤ 1 - q := by
    dsimp only [q]
    rcases le_total (1 / 2 : ℝ) (L 0) with h | h
    · rw [max_eq_right h]
      linarith only [hp i 0 hi]
    · rw [max_eq_left h]
      linarith only [hm i, h]
  refine ⟨q, hh, hq, ?_⟩
  intro i
  fin_cases i
  · change L 0 ≤ (Real.sqrt q) ^ 2
    rw [Real.sq_sqrt hq0]
    exact le_max_right _ _
  · change L 1 ≤ (Real.sqrt (1 - q)) ^ 2
    rw [Real.sq_sqrt (sub_nonneg.mpr hq)]
    exact hr 1 (by decide)
  · change L 2 ≤ (Real.sqrt (1 - q)) ^ 2
    rw [Real.sq_sqrt (sub_nonneg.mpr hq)]
    exact hr 2 (by decide)

private lemma ell_axes_mem (s w : V3)
    (h : ∀ u : V3, (u ⬝ᵥ w) ^ 2 ≤ ∑ i, (s i * u i) ^ 2) :
    ∃ p : V3, p ⬝ᵥ p ≤ 1 ∧ ∀ i, s i * p i = w i := by
  classical
  have hzero (i : Fin 3) (hi : s i = 0) : w i = 0 := by
    have H := h (Pi.single i 1)
    have e1 : (Pi.single i (1 : ℝ) : V3) ⬝ᵥ w = w i := by
      simp [dotProduct, Pi.single_apply]
    have e2 : (∑ k, (s k * (Pi.single i (1 : ℝ) : V3) k) ^ 2) = s i ^ 2 := by
      simp [Pi.single_apply]
    rw [e1, e2, hi] at H
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm (by nlinarith [H]) (sq_nonneg _))
  let p : V3 := fun i => w i / s i
  have hp (i : Fin 3) : s i * p i = w i := by
    by_cases hi : s i = 0
    · simp [hi, hzero i hi]
    · dsimp only [p]
      field_simp [hi] <;> ring
  -- On a collapsed axis both p and the dual test vector u have coordinate zero.
  let u : V3 := fun i => p i / s i
  have hu (i : Fin 3) : s i * u i = p i := by
    by_cases hi : s i = 0
    · simp [u, p, hi]
    · dsimp only [u]
      field_simp [hi] <;> ring
  have huw (i : Fin 3) : u i * w i = (p i) ^ 2 := by
    calc
      _ = (s i * u i) * p i := by rw [← hp i] <;> ring
      _ = _ := by rw [hu i, pow_two]
  have hR : (∑ i, p i ^ 2) ^ 2 ≤ ∑ i, p i ^ 2 := by
    simpa only [dotProduct, huw, hu] using h u
  refine ⟨p, ?_, hp⟩
  have hb : (∑ i, p i ^ 2) ≤ 1 := by
    by_contra! hh
    nlinarith only [hR, mul_pos (lt_trans zero_lt_one hh) (sub_pos.mpr hh)]
  simpa only [dotProduct, pow_two] using hb

/-- The geometric step: under the channel constraint, the vectors of `reduction` lie in one ellipsoid
of the shape of `EllipsoidBound`, so their mean norm is at most `β_n`. -/
theorem meanNorm_le_beta {n : ℕ} (hE : EllipsoidBound n) (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (hT : ChannelConstraint T₁ T₂) (o₁ o₂ : Fin n → V3) (h₁ : ∀ y, o₁ y ⬝ᵥ o₁ y ≤ 1)
    (h₂ : ∀ y, o₂ y ⬝ᵥ o₂ y ≤ 1) :
    meanNorm n (fun y => (1 / 2 : ℝ) • (T₁ᵀ *ᵥ o₁ y + T₂ᵀ *ᵥ o₂ y)) ≤ beta n := by
  classical
  obtain ⟨E, L, ho, he, hn, hm, hp⟩ := ell_sorted_frame T₁ T₂ hT
  have hrows := ell_rows_one E ho
  obtain ⟨q, hhalf, hq, hr⟩ := ell_pick_axes L hn hm hp
  let v : Fin n → V3 := fun j => (1 / 2 : ℝ) • (T₁ᵀ *ᵥ o₁ j + T₂ᵀ *ᵥ o₂ j)
  let w : Fin n → V3 := fun j => E *ᵥ v j
  have hs (j : Fin n) (u : V3) :
      (u ⬝ᵥ w j) ^ 2 ≤ ∑ i, (ellAxes q i * u i) ^ 2 := by
    calc
      _ = ((Eᵀ *ᵥ u) ⬝ᵥ v j) ^ 2 := by rw [ell_pull]
      _ ≤ (Eᵀ *ᵥ u) ⬝ᵥ (ellGram T₁ T₂ *ᵥ (Eᵀ *ᵥ u)) :=
        ell_support T₁ T₂ (o₁ j) (o₂ j) (Eᵀ *ᵥ u) (h₁ j) (h₂ j)
      _ = ∑ i, L i * u i ^ 2 := ell_eigen_form _ E L hrows he u
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  choose p hpn hcoord using (fun j => ell_axes_mem (ellAxes q) (w j) (hs j))
  let a : Fin n → ℝ := fun j => p j 0
  let t : Fin n → Fin 2 → ℝ := fun j => ![p j 1, p j 2]
  have hmem (j : Fin n) : a j ^ 2 + t j ⬝ᵥ t j ≤ 1 := by
    simpa [a, t, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, pow_two, add_assoc]
      using hpn j
  have hw : ellVec q a t = w := by
    funext j i
    fin_cases i
    · exact hcoord j 0
    · exact hcoord j 1
    · exact hcoord j 2
  change meanNorm n v ≤ beta n
  calc
    meanNorm n v = meanNorm n w := (ell_mean_rotate E hrows v).symm
    _ = meanNorm n (ellVec q a t) := by rw [hw]
    _ ≤ beta n := hE q hhalf hq a t hmem




open scoped BigOperators

private lemma rac_pointed_choose (m k : ℕ) :
    ((k : ℝ) + 1) * ((m + 1).choose (k + 1) : ℝ) =
      ((m : ℝ) + 1) * (m.choose k : ℝ) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [Nat.choose]
    | succ k =>
      have h : (1 : ℕ).choose (k + 1 + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have h' : (0 : ℕ).choose (k + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [h, h'] <;> simp
  | succ m ih =>
    cases k with
    | zero => simp [Nat.cast_succ]
    | succ k =>
      have h₀ := ih k
      have h₁ := ih (k + 1)
      rw [Nat.choose_succ_succ (m + 1) (k + 1)]
      rw [Nat.choose_succ_succ m k] at h₀ ⊢
      simp only [Nat.cast_add, Nat.cast_succ, Nat.cast_one] at h₀ h₁ ⊢
      nlinarith only [h₀, h₁]

-- The signed sum through index r telescopes to one binomial coefficient.
private lemma rac_signed_choose_prefix (m r : ℕ) :
    (∑ k ∈ Finset.range (r + 1),
      ((m + 1).choose k : ℝ) * ((m : ℝ) + 1 - 2 * (k : ℝ))) =
      ((m : ℝ) + 1) * (m.choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have h := rac_pointed_choose m r
    rw [Nat.choose_succ_succ m r] at h ⊢
    simp only [Nat.cast_add, Nat.cast_succ, Nat.cast_one] at h ⊢
    nlinarith only [h]

private lemma rac_abs_choose_sum (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1 + 1),
      ((m + 1).choose k : ℝ) * |(m : ℝ) + 1 - 2 * (k : ℝ)|) =
      2 * ((m : ℝ) + 1) * (m.choose (m / 2) : ℝ) := by
  classical
  let w (k : ℕ) : ℝ := ((m + 1).choose k : ℝ) * ((m : ℝ) + 1 - 2 * (k : ℝ))
  have hcut :
      (Finset.range (m + 1 + 1)).filter (fun k => k < m / 2 + 1) =
        Finset.range (m / 2 + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ k ∈ Finset.range (m + 1 + 1),
          ((if k < m / 2 + 1 then 2 * w k else 0) - w k) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k < m / 2 + 1
      · have h : 2 * (k : ℝ) ≤ (m : ℝ) + 1 := by
          exact_mod_cast (show 2 * k ≤ m + 1 by omega)
        simp only [if_pos hk, abs_of_nonneg (sub_nonneg.mpr h), w] <;> ring
      · have h : (m : ℝ) + 1 ≤ 2 * (k : ℝ) := by
          exact_mod_cast (show m + 1 ≤ 2 * k by omega)
        simp only [if_neg hk, abs_of_nonpos (sub_nonpos.mpr h), w] <;> ring
    _ = 2 * (∑ k ∈ Finset.range (m / 2 + 1), w k) -
          ∑ k ∈ Finset.range (m + 1 + 1), w k := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hcut, Finset.mul_sum]
    _ = _ := by
      dsimp only [w]
      rw [rac_signed_choose_prefix m (m / 2), rac_signed_choose_prefix m (m + 1),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
      simp only [Nat.cast_zero, mul_zero, sub_zero, mul_assoc]

theorem sum_abs_sgn (n : ℕ) (hn : 0 < n) :
    ∑ x : Fin n → Fin 2, |∑ j, sgn (x j)| = 2 * n * ((n - 1).choose ((n - 1) / 2) : ℝ) := by
  classical
  let e : Finset (Fin n) ≃ (Fin n → Fin 2) :=
    { toFun := fun s j => if j ∈ s then 1 else 0
      invFun := fun x => Finset.univ.filter (fun j => x j = 1)
      left_inv := by
        intro s
        ext j
        by_cases hj : j ∈ s <;> simp [hj]
      right_inv := by
        intro x
        funext j
        by_cases hj : x j = 1
        · simp [hj]
        · have h : ∀ b : Fin 2, b ≠ 1 → b = 0 := by decide
          simp [h (x j) hj] }
  have hsign (s : Finset (Fin n)) :
      ∑ j, sgn (e s j) = (n : ℝ) - 2 * (s.card : ℝ) := by
    have hs : Finset.univ.filter (fun j : Fin n => j ∈ s) = s := by
      ext j
      simp
    calc
      _ = ∑ j : Fin n, (1 - 2 * (if j ∈ s then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ s <;> norm_num [e, sgn, hj]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hs]
        simp
  let f : ℕ → ℝ := fun k => |(n : ℝ) - 2 * (k : ℝ)|
  have hp : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext s
    simp
  calc
    _ = ∑ s : Finset (Fin n), |∑ j, sgn (e s j)| :=
      (e.sum_comp (fun x : Fin n → Fin 2 => |∑ j, sgn (x j)|)).symm
    _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, f s.card := by
      simp only [hp, hsign, f]
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k := by
      rw [Finset.sum_powerset_apply_card]
      simp [nsmul_eq_mul]
    _ = _ := by
      dsimp only [f]
      cases n with
      | zero => omega
      | succ m => simpa [Nat.cast_succ, Nat.cast_mul] using rac_abs_choose_sum m

theorem classicalValue_eq (n : ℕ) (hn : 0 < n) :
    1 / 2 + beta n / (2 * n) = classicalValue n := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold beta classicalValue
  rw [sum_abs_sgn n hn]
  try push_cast
  field_simp [hn₀, hp] <;> ring

theorem beta_succ_of_even (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    beta (n + 1) = (n + 1) * beta n / n := by
  obtain ⟨r, hr⟩ := he
  cases r with
  | zero => omega
  | succ r =>
    have htop : n - 1 + 1 = n := by omega
    have hmid : n / 2 = r + 1 := by omega
    have hprev : (n - 1) / 2 = r := by omega
    have hc : (n.choose (r + 1) : ℝ) = 2 * ((n - 1).choose r : ℝ) := by
      have hN : ((n - 1 : ℕ) : ℝ) + 1 = 2 * ((r : ℝ) + 1) := by
        exact_mod_cast (show n - 1 + 1 = 2 * (r + 1) by omega)
      have h := rac_pointed_choose (n - 1) r
      rw [htop, hN] at h
      apply mul_left_cancel₀ (show (r : ℝ) + 1 ≠ 0 by positivity)
      nlinarith only [h]
    have hn' : 0 < n := by omega
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn')
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    unfold beta
    rw [sum_abs_sgn (n + 1) (by omega), sum_abs_sgn n hn',
      show n + 1 - 1 = n by omega, hmid, hprev, hc, pow_succ]
    try push_cast
    field_simp [hn₀, hp] <;> ring




private theorem norm_sum_le_deletions {n : ℕ} (f : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    (n : ℝ) * ‖∑ i, f i‖ ≤
      ∑ k : Fin (n + 1), ‖∑ j : Fin n, f (k.succAbove j)‖ := by
  classical
  let S := ∑ i, f i
  have hd (k : Fin (n + 1)) : ∑ j, f (k.succAbove j) = S - f k := by
    have hs : S = f k + ∑ j, f (k.succAbove j) := by
      change (∑ i, f i) = _
      apply Fin.sum_univ_succAbove
    rw [hs] <;> simp
  have htotal : (∑ k : Fin (n + 1), ∑ j, f (k.succAbove j)) = n • S := by
    calc
      _ = ∑ k, (S - f k) := Finset.sum_congr rfl fun k _ => hd k
      _ = (n + 1) • S - S := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = n • S := by simp [succ_nsmul]
  calc
    _ = ‖(n : ℝ) • S‖ := by simp [S, norm_smul, Real.norm_eq_abs]
    _ = ‖∑ k : Fin (n + 1), ∑ j, f (k.succAbove j)‖ := by
      rw [Nat.cast_smul_eq_nsmul, htotal]
    _ ≤ _ := norm_sum_le _ _

private theorem sum_delete_coordinate {n : ℕ} (k : Fin (n + 1))
    (F : (Fin n → Fin 2) → ℝ) :
    (∑ x : Fin (n + 1) → Fin 2, F (fun j => x (k.succAbove j))) =
      2 * ∑ y, F y := by
  classical
  let e : (Fin 2 × (Fin n → Fin 2)) ≃ (Fin (n + 1) → Fin 2) :=
    Fin.insertNthEquiv (fun _ => Fin 2) k
  have h1 : (∑ x : Fin (n + 1) → Fin 2, F (fun j => x (k.succAbove j))) =
      ∑ p : Fin 2 × (Fin n → Fin 2), F (fun j => (e p) (k.succAbove j)) :=
    (e.sum_comp (fun x => F (fun j => x (k.succAbove j)))).symm
  have h2 (p : Fin 2 × (Fin n → Fin 2)) : (fun j => (e p) (k.succAbove j)) = p.2 := by
    funext j
    simp [e, Fin.insertNthEquiv, Fin.insertNth_apply_succAbove]
  rw [h1]
  simp only [h2, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- Deleting one coordinate: `E‖Σ_{j ≤ n+1} s_j v_j‖ ≤ (1/n) Σ_k E‖Σ_{j ≠ k} s_j v_j‖`. -/
theorem meanNorm_succ_le (n : ℕ) (hn : 0 < n) (v : Fin (n + 1) → V3) :
    meanNorm (n + 1) v ≤ (1 / n) * ∑ k : Fin (n + 1), meanNorm n (fun j => v (k.succAbove j)) := by
  classical
  let E : V3 →+ EuclideanSpace ℝ (Fin 3) :=
    { toFun := WithLp.toLp 2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hlen (u : V3) : Real.sqrt (u ⬝ᵥ u) = ‖E u‖ := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, u i * u i) = Real.sqrt (∑ i, ‖u i‖ ^ 2)
    simp only [Real.norm_eq_abs, sq_abs] <;> simp only [pow_two]
  let L {m : ℕ} (u : Fin m → V3) (x : Fin m → Fin 2) : ℝ :=
    let s := ∑ j, sgn (x j) • u j
    Real.sqrt (s ⬝ᵥ s)
  let w (k : Fin (n + 1)) (j : Fin n) := v (k.succAbove j)
  have hx (x : Fin (n + 1) → Fin 2) :
      (n : ℝ) * L v x ≤ ∑ k : Fin (n + 1), L (w k) (fun j => x (k.succAbove j)) := by
    simp only [L, w, hlen, map_sum]
    exact norm_sum_le_deletions (fun i => E (sgn (x i) • v i))
  have hs : (n : ℝ) * (∑ x, L v x) ≤ 2 * ∑ k : Fin (n + 1), ∑ y, L (w k) y := by
    calc
      _ = ∑ x, (n : ℝ) * L v x := by rw [Finset.mul_sum]
      _ ≤ ∑ x : Fin (n + 1) → Fin 2, ∑ k : Fin (n + 1),
            L (w k) (fun j => x (k.succAbove j)) :=
        Finset.sum_le_sum fun x _ => hx x
      _ = ∑ k : Fin (n + 1), ∑ x : Fin (n + 1) → Fin 2,
            L (w k) (fun j => x (k.succAbove j)) := Finset.sum_comm
      _ = ∑ k : Fin (n + 1), 2 * ∑ y, L (w k) y :=
        Finset.sum_congr rfl fun k _ => sum_delete_coordinate k (L (w k))
      _ = _ := by rw [← Finset.mul_sum]
  change (1 / (2 : ℝ) ^ (n + 1)) * (∑ x, L v x) ≤
    (1 / (n : ℝ)) * ∑ k : Fin (n + 1), (1 / (2 : ℝ) ^ n) * ∑ y, L (w k) y
  rw [← Finset.mul_sum, pow_succ]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  calc
    _ = ((n : ℝ) * ∑ x, L v x) / ((2 : ℝ) ^ n * 2 * (n : ℝ)) := by
      field_simp [ne_of_gt hnR, ne_of_gt hp] <;> ring
    _ ≤ (2 * ∑ k : Fin (n + 1), ∑ y, L (w k) y) / ((2 : ℝ) ^ n * 2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp [ne_of_gt hnR, ne_of_gt hp] <;> ring

theorem ellipsoidBound_odd (n : ℕ) (hn : 2 ≤ n) (he : Even n) (hE : EllipsoidBound n) :
    EllipsoidBound (n + 1) := by
  intro q hq hq' a t hat
  calc
    _ ≤ (1 / (n : ℝ)) * ∑ k : Fin (n + 1),
          meanNorm n (fun j => ellVec q a t (k.succAbove j)) :=
      meanNorm_succ_le n (by omega) (ellVec q a t)
    _ ≤ (1 / (n : ℝ)) * ∑ _k : Fin (n + 1), beta n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k _
      exact hE q hq hq' (fun j => a (k.succAbove j)) (fun j => t (k.succAbove j))
        (fun j => hat (k.succAbove j))
    _ = beta (n + 1) := by
      rw [beta_succ_of_even n hn he]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_succ, div_eq_mul_inv] <;> ring

theorem sharingBound_of_ellipsoidBound (hE : ∀ n, 4 ≤ n → Even n → EllipsoidBound n) :
    SharingBound := by
  intro n hn
  have hEll : EllipsoidBound n := by
    by_cases he : Even n
    · exact hE n hn he
    · cases n with
      | zero => omega
      | succ m =>
        rw [Nat.even_iff] at he
        have hm : Even m := Nat.even_iff.mpr (by omega)
        exact ellipsoidBound_odd m (by omega) hm (hE m (by omega) hm)
  intro ρ J M₁ M₂ hρ hJ h₁ h₂
  have hn' : 0 < n := by omega
  obtain ⟨o₁, o₂, ho₁, ho₂, hscore⟩ := reduction hn' ρ J M₁ M₂ hρ hJ h₁ h₂
  have hgeom := meanNorm_le_beta hEll (transfer1 J) (transfer2 J)
    (channelConstraint hJ) o₁ o₂ ho₁ ho₂
  calc
    _ ≤ _ := hscore
    _ ≤ 1 / 2 + beta n / (2 * n) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hgeom (by positivity))
    _ = classicalValue n := classicalValue_eq n hn'


end QuantumRAC
