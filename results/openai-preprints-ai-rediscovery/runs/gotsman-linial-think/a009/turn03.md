```lean
private def bwnFactor (m v : Bool) : ℝ :=
  if m then (if v then 1 else -1) else 1

def bucketWalshChar {n : ℕ} (m x : Cube n) : ℝ :=
  ∏ i, bwnFactor (m i) (x i)

noncomputable def bucketWalshCoeff {n : ℕ} (g : Cube n → ℝ) (m : Cube n) : ℝ :=
  (∑ x, g x * bucketWalshChar m x) / (2 : ℝ)^n

def bucketWalshLevel {n : ℕ} (m : Cube n) : ℕ :=
  (Finset.univ.filter fun i => m i = true).card

noncomputable def bucketNoiseSpectrum {n : ℕ} (g : Cube n → ℝ) (r : ℝ) : ℝ :=
  ∑ m, (bucketWalshCoeff g m)^2 * r^(bucketWalshLevel m)

private theorem bwn_orth {n : ℕ} (x y : Cube n) :
    (∑ m : Cube n, bucketWalshChar m x * bucketWalshChar m y) =
      if x = y then (2 : ℝ)^n else 0 := by
  classical
  let f (i : Fin n) (a : Bool) := bwnFactor a (x i) * bwnFactor a (y i)
  simp only [bucketWalshChar, ← Finset.prod_mul_distrib]
  change (∑ m : Cube n, ∏ i, f i (m i)) = _
  rw [← Fintype.prod_sum]
  have hf (i : Fin n) : (∑ a, f i a) = if x i = y i then 2 else 0 := by
    rw [Fintype.sum_bool]
    cases hx : x i <;> cases hy : y i <;> norm_num [f, bwnFactor, hx, hy]
  simp_rw [hf]
  by_cases he : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact he (funext h)
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem bucketWalsh_invert {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    (∑ m, bucketWalshCoeff g m * bucketWalshChar m x) = g x := by
  classical
  calc
    _ = (∑ m : Cube n, ∑ y : Cube n,
          g y * (bucketWalshChar m y * bucketWalshChar m x)) / (2 : ℝ)^n := by
      simp only [bucketWalshCoeff, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (∑ y : Cube n, g y * ∑ m : Cube n,
          bucketWalshChar m y * bucketWalshChar m x) / (2 : ℝ)^n := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [bwn_orth, mul_ite, (by positivity : (2 : ℝ)^n ≠ 0)]

private noncomputable def bwnMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem bwn_mean_pi {n : ℕ} {α : Type*} [Fintype α] (f : Fin n → α → ℝ) :
    bwnMean (fun u : Fin n → α => ∏ i, f i (u i)) = ∏ i, bwnMean (f i) := by
  classical
  unfold bwnMean
  rw [← Fintype.prod_sum, Finset.prod_div_distrib] <;> simp [Fintype.card_fun]

private theorem bwn_mean_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : β → α → ℝ) :
    bwnMean (fun u => ∑ i, f i u) = ∑ i, bwnMean (f i) := by
  simp only [bwnMean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem bwn_mean_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    bwnMean (fun u => c * f u) = c * bwnMean f := by
  unfold bwnMean
  rw [← Finset.mul_sum]
  ring

private def bwnRead {k : ℕ} (z : Fin k × Bool) (x : Cube k) : Bool :=
  if z.2 then x z.1 else !(x z.1)

private def bwnVertex {n k : ℕ} (u : Fin n → Fin k × Bool) (x : Cube k) : Cube n :=
  fun i => bwnRead (u i) x

private noncomputable def bwnOverlap {k : ℕ} (x y : Cube k) : ℝ :=
  bwnMean (fun i => cubeCoord x i * cubeCoord y i)

private theorem bwn_local {k : ℕ} (hk : 0 < k) (x y : Cube k) (a b : Bool) :
    bwnMean (fun z : Fin k × Bool =>
      bwnFactor a (bwnRead z x) * bwnFactor b (bwnRead z y)) =
      if a = b then (if a then bwnOverlap x y else 1) else 0 := by
  have h (i : Fin k) :
      (∑ s : Bool, bwnFactor a (bwnRead (i,s) x) * bwnFactor b (bwnRead (i,s) y)) =
        if a = b then (if a then 2 * (cubeCoord x i * cubeCoord y i) else 2) else 0 := by
    rw [Fintype.sum_bool]
    cases a <;> cases b <;> cases hx : x i <;> cases hy : y i <;>
      norm_num [bwnRead, bwnFactor, cubeCoord, hx, hy]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold bwnMean
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  cases a <;> cases b <;>
    simp [bwnOverlap, bwnMean, Fintype.card_prod, ← Finset.mul_sum, hk'] <;>
    field_simp [hk'] <;> ring

private theorem bwn_char_kernel {n k : ℕ} (hk : 0 < k) (x y : Cube k) (m l : Cube n) :
    bwnMean (fun u : Fin n → Fin k × Bool =>
      bucketWalshChar m (bwnVertex u x) * bucketWalshChar l (bwnVertex u y)) =
      if m = l then (bwnOverlap x y)^(bucketWalshLevel m) else 0 := by
  classical
  let f (i : Fin n) (z : Fin k × Bool) :=
    bwnFactor (m i) (bwnRead z x) * bwnFactor (l i) (bwnRead z y)
  simp only [bucketWalshChar, ← Finset.prod_mul_distrib]
  change bwnMean (fun u : Fin n → Fin k × Bool => ∏ i, f i (u i)) = _
  rw [bwn_mean_pi]
  have hf (i : Fin n) : bwnMean (f i) =
      if m i = l i then (if m i then bwnOverlap x y else 1) else 0 :=
    bwn_local hk x y (m i) (l i)
  simp_rw [hf]
  by_cases he : m = l
  · subst l
    simp [bucketWalshLevel, ← Finset.prod_filter]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ l i := by
      by_contra! h
      exact he (funext h)
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem bwn_kernel {n k : ℕ} (hk : 0 < k) (g : Cube n → ℝ) (x y : Cube k) :
    bwnMean (fun u : Fin n → Fin k × Bool =>
      g (bwnVertex u x) * g (bwnVertex u y)) =
      bucketNoiseSpectrum g (bwnOverlap x y) := by
  classical
  have he (u : Fin n → Fin k × Bool) : g (bwnVertex u x) * g (bwnVertex u y) =
      ∑ m : Cube n, ∑ l : Cube n,
        (bucketWalshCoeff g m * bucketWalshCoeff g l) *
        (bucketWalshChar m (bwnVertex u x) * bucketWalshChar l (bwnVertex u y)) := by
    calc
      _ = (∑ m, bucketWalshCoeff g m * bucketWalshChar m (bwnVertex u x)) *
          (∑ l, bucketWalshCoeff g l * bucketWalshChar l (bwnVertex u y)) := by
        rw [bucketWalsh_invert, bucketWalsh_invert]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
  simp_rw [he, bwn_mean_sum, bwn_mean_scale, bwn_char_kernel hk]
  simp [bucketNoiseSpectrum, mul_ite, pow_two]

private theorem bwn_self {k : ℕ} (hk : 0 < k) (x : Cube k) : bwnOverlap x x = 1 := by
  have h (i : Fin k) : cubeCoord x i * cubeCoord x i = 1 := by
    cases hx : x i <;> norm_num [cubeCoord, hx]
  simp [bwnOverlap, bwnMean, h, (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]

private theorem bwn_edge {k : ℕ} (hk : 0 < k) (x : Cube k) (i : Fin k) :
    bwnOverlap x (flipAt i x) = 1 - 2 / (k : ℝ) := by
  have h (j : Fin k) : cubeCoord x j * cubeCoord (flipAt i x) j =
      1 - (if j = i then (2 : ℝ) else 0) := by
    by_cases hj : j = i
    · subst j
      cases hx : x i <;> norm_num [cubeCoord, flipAt, hx]
    · cases hx : x j <;> norm_num [cubeCoord, flipAt, hj, hx]
  simp [bwnOverlap, bwnMean, h, Finset.sum_sub_distrib, sub_div,
    (by exact_mod_cast hk.ne' : (k : ℝ) ≠ 0)]

private theorem bwn_point (a b : ℝ) :
    vcG a * vcG a ≤ bucketPairHit a b ∧
    |vcG a - vcG b| = bucketPairHit a b - vcG a * vcG b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [vcG, bucketPairHit, ha, hb, thresholdSign] <;> split_ifs <;> norm_num

/-- A ternary sign's loss of noise correlation at `1-2/k` gives a
degree-preserving `k`-bit witness, with no truncation loss from the cascade. -/
theorem signedBucket_noiseExtraction {n k : ℕ} (hk : 2 ≤ k)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) :
    let g := fun x => vcG (polynomialValue p x)
    0 < bucketNoiseSpectrum g 1 →
    ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      (k : ℝ) * (1 - bucketNoiseSpectrum g (1 - 2 / (k : ℝ)) / bucketNoiseSpectrum g 1) ≤
        2 * averageSensitivity (polynomialThreshold q) := by
  classical
  let g := fun x => vcG (polynomialValue p x)
  let r : ℝ := 1 - 2 / (k : ℝ)
  let ρ := bucketNoiseSpectrum g 1
  let c := bucketNoiseSpectrum g r
  change 0 < ρ → ∃ q : MvPolynomial (Fin k) ℝ, IsMultilinear q ∧
    q.totalDegree ≤ p.totalDegree ∧ (k : ℝ) * (1 - c / ρ) ≤
      2 * averageSensitivity (polynomialThreshold q)
  intro hρ
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hkR).mpr (by simpa using hk2))
  have hc : 0 ≤ c :=
    Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr _)
  let U := Fin n → Fin k × Bool
  letI : NeZero k := ⟨hk0.ne'⟩
  let N : ℝ := Fintype.card U
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos (α := U))
  let v (u : U) (x : Cube k) := polynomialValue p (bwnVertex u x)
  have bound (e : Fin k × Cube k) :
      1 - c / ρ ≤ (∑ u : U, |vcG (v u e.2) - vcG (v u (flipAt e.1 e.2))|) /
        (∑ u : U, bucketPairHit (v u e.2) (v u (flipAt e.1 e.2))) := by
    let x := e.2
    let y := flipAt e.1 e.2
    let H := ∑ u : U, bucketPairHit (v u x) (v u y)
    have hself : (∑ u : U, vcG (v u x) * vcG (v u x)) = ρ * N := by
      have h := bwn_kernel hk0 g x x
      rw [bwn_self hk0] at h
      exact (div_eq_iff hN.ne').mp h
    have hcross : (∑ u : U, vcG (v u x) * vcG (v u y)) = c * N := by
      have h := bwn_kernel hk0 g e.2 (flipAt e.1 e.2)
      rw [bwn_edge hk0] at h
      exact (div_eq_iff hN.ne').mp h
    have hH : ρ * N ≤ H := by
      rw [← hself]
      exact Finset.sum_le_sum fun u _ => (bwn_point (v u x) (v u y)).1
    have hnum : (∑ u : U, |vcG (v u x) - vcG (v u y)|) = H - c * N := by
      rw [← hcross]
      exact (Finset.sum_congr rfl fun u _ => (bwn_point (v u x) (v u y)).2).trans
        Finset.sum_sub_distrib
    change 1 - c / ρ ≤ (∑ u : U, |vcG (v u x) - vcG (v u y)|) / H
    rw [hnum]
    apply (le_div_iff₀ ((mul_pos hρ hN).trans_le hH)).mpr
    have h := mul_le_mul_of_nonneg_left hH (div_nonneg hc hρ.le)
    rw [← mul_assoc (c / ρ) ρ N, div_mul_cancel₀ _ hρ.ne'] at h
    linarith only [h]
  obtain ⟨q, hq, hd, hI⟩ := signedBucketExtraction_exists (α := U) p hp
    (fun u i => (u i).1) (fun u i => (u i).2)
  refine ⟨q, hq, hd, ?_⟩
  apply (mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2^k by positivity)).mp
  calc
    (k : ℝ) * (1 - c / ρ) * 2^k = ∑ _e : Fin k × Cube k, (1 - c / ρ) := by
      simp [Cube, Fintype.card_fun] <;> ring
    _ ≤ _ := Finset.sum_le_sum fun e _ => bound e
    _ ≤ (2 * averageSensitivity (polynomialThreshold q)) * 2^k := by
      simpa only [mul_assoc] using hI

noncomputable def bucketWalshTail {n : ℕ} (g : Cube n → ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Cube n => j ≤ bucketWalshLevel m),
    (bucketWalshCoeff g m)^2

private theorem bwn_tail_gap {n : ℕ} (g : Cube n → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (j : ℕ) :
    (1-r^j) * bucketWalshTail g j ≤ bucketNoiseSpectrum g 1 - bucketNoiseSpectrum g r := by
  classical
  unfold bucketWalshTail bucketNoiseSpectrum
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro m _
  simp only [one_pow, mul_one]
  by_cases hm : j ≤ bucketWalshLevel m
  · rw [if_pos hm]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 hm)
      (sq_nonneg (bucketWalshCoeff g m))
    linarith only [h]
  · rw [if_neg hm]
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr1 (bucketWalshLevel m))
      (sq_nonneg (bucketWalshCoeff g m))
    linarith only [h]

private theorem bwn_decay (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    r^j * (1 + (j : ℝ)*(1-r)) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : r * (1 + ((j : ℝ)+1)*(1-r)) ≤ 1 + (j : ℝ)*(1-r) := by
      nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ)+1 by positivity) (sq_nonneg (1-r))]
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr _)).trans ih

theorem signedBucket_walshTailExtraction {n : ℕ} (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) :
    let g := fun x => vcG (polynomialValue p x)
    0 < bucketNoiseSpectrum g 1 →
    ∃ q : MvPolynomial (Fin (2*j)) ℝ, IsMultilinear q ∧ q.totalDegree ≤ p.totalDegree ∧
      (j : ℝ) * bucketWalshTail g j ≤
        2 * bucketNoiseSpectrum g 1 * averageSensitivity (polynomialThreshold q) := by
  let g := fun x => vcG (polynomialValue p x)
  let ρ := bucketNoiseSpectrum g 1
  let r : ℝ := 1 - 1 / (j : ℝ)
  let c := bucketNoiseSpectrum g r
  intro hρ
  change 0 < ρ at hρ
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ hjR).mpr (by simpa using hj1))
  have hr1 : r ≤ 1 := sub_le_self _ (by positivity)
  have hid : 1 + (j : ℝ)*(1-r) = 2 := by dsimp [r]; field_simp; ring
  have hdec := bwn_decay r hr j
  rw [hid] at hdec
  have ht0 : 0 ≤ bucketWalshTail g j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have gap : bucketWalshTail g j / 2 ≤ ρ - c := by
    have h := bwn_tail_gap g r hr hr1 j
    change (1-r^j) * bucketWalshTail g j ≤ ρ-c at h
    have h' := mul_nonneg (show 0 ≤ 1/2-r^j by linarith only [hdec]) ht0
    linarith only [h, h']
  obtain ⟨q, hq, hd, hI⟩ := signedBucket_noiseExtraction (k := 2*j) (by omega) p hp hρ
  refine ⟨q, hq, hd, ?_⟩
  have he : 1 - 2 / ((2*j : ℕ) : ℝ) = r := by
    push_cast
    dsimp only [r]
    field_simp <;> ring
  rw [he] at hI
  change ((2*j : ℕ) : ℝ) * (1-c/ρ) ≤ 2 * averageSensitivity (polynomialThreshold q) at hI
  have hI' := mul_le_mul_of_nonneg_right hI hρ.le
  have he' : ((2*j : ℕ) : ℝ) * (1-c/ρ) * ρ = 2*(j : ℝ)*(ρ-c) := by
    push_cast
    field_simp [hρ.ne'] <;> ring
  rw [he'] at hI'
  change (j : ℝ) * bucketWalshTail g j ≤ 2 * ρ * averageSensitivity (polynomialThreshold q)
  linarith only [mul_le_mul_of_nonneg_left gap hjR.le, hI']
```
