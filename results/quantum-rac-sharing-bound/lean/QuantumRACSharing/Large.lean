import QuantumRACSharing.Cert
import QuantumRACSharing.CertSound

/-!
# The vector inequality for even n ≥ 100 (analytic smoothing certificate)

With `c = (β + √n)/(2β²)`: round `ℓ` up to an odd `K`, bound the smoothing excess of `S_K` by the
midpoint estimate `β_K τ²/(6(K+1))`, and pay for it with `β_n − β_K`, using that `β_{2i}²/i` is
nondecreasing and `β_100² ≥ (5/8)·100`.
-/

namespace QuantumRAC

open scoped BigOperators

/-! ## Facts about β -/

lemma large_beta_formula (N : ℕ) (hN : 0 < N) :
    beta N = 2 * N * ((N - 1).choose ((N - 1) / 2) : ℝ) / 2 ^ N := by
  unfold beta
  rw [sum_abs_sgn N hN]
  ring

lemma large_choose_rel (i : ℕ) :
    ((2 * i + 1).choose i : ℝ) * ((i : ℝ) + 1) = (2 * (i : ℝ) + 1) * ((2 * i).choose i : ℝ) := by
  have h : (2 * i + 1) * (2 * i).choose i = (2 * i + 1).choose (i + 1) * (i + 1) := by
    first
    | exact Nat.add_one_mul_choose_eq (2 * i) i
    | exact Nat.succ_mul_choose_eq (2 * i) i
    | (rw [Nat.choose_symm_half]
       have h0 := Nat.choose_mul_succ_eq (2 * i) i
       rw [show 2 * i + 1 - i = i + 1 by omega] at h0
       calc (2 * i + 1) * (2 * i).choose i = (2 * i).choose i * (2 * i + 1) := Nat.mul_comm _ _
         _ = _ := h0)
  rw [Nat.choose_symm_half] at h
  have h' : ((2 * i + 1 : ℕ) : ℝ) * ((2 * i).choose i : ℝ) =
      ((2 * i + 1).choose i : ℝ) * ((i + 1 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

lemma large_beta_odd (i : ℕ) :
    beta (2 * i + 1) = 2 * (2 * (i : ℝ) + 1) * ((2 * i).choose i : ℝ) / 2 ^ (2 * i + 1) := by
  rw [large_beta_formula (2 * i + 1) (by omega)]
  have h3 : 2 * i + 1 - 1 = 2 * i := by omega
  have h4 : 2 * i / 2 = i := by omega
  rw [h3, h4]
  push_cast
  ring

lemma large_choose_C0 (i : ℕ) :
    ((2 * i).choose i : ℝ) = ((2 * i + 1).choose i : ℝ) * ((i : ℝ) + 1) / (2 * (i : ℝ) + 1) := by
  have hR := large_choose_rel i
  rw [eq_div_iff (by positivity)]
  linarith

lemma large_beta_even_eq_odd (i : ℕ) : beta (2 * i + 2) = beta (2 * i + 1) := by
  rw [large_beta_odd, large_beta_formula (2 * i + 2) (by omega)]
  have h1 : 2 * i + 2 - 1 = 2 * i + 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [h1, h2, large_choose_C0]
  push_cast
  field_simp <;> ring

/-- The largest atom of `S_{2i+1}`. -/
lemma large_mid_mass (i : ℕ) :
    ((2 * i + 1).choose i : ℝ) / 2 ^ (2 * i + 1) = beta (2 * i + 1) / (2 * (i : ℝ) + 2) := by
  rw [large_beta_odd, large_choose_C0]
  field_simp <;> ring

noncomputable def largeB (i : ℕ) : ℝ := beta (2 * i)

lemma largeB_pos {i : ℕ} (hi : 1 ≤ i) : 0 < largeB i := beta_pos (by omega)

lemma largeB_succ {i : ℕ} (hi : 1 ≤ i) :
    largeB (i + 1) = largeB i * (2 * (i : ℝ) + 1) / (2 * (i : ℝ)) := by
  unfold largeB
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, large_beta_even_eq_odd,
    beta_succ_of_even (2 * i) (by omega) (even_two_mul i)]
  push_cast
  ring

lemma largeB_sq_mono {r : ℕ} (hr : 1 ≤ r) {j : ℕ} (hrj : r ≤ j) :
    largeB r ^ 2 * (j : ℝ) ≤ largeB j ^ 2 * (r : ℝ) := by
  induction j, hrj using Nat.le_induction with
  | base => exact le_of_eq (by ring)
  | succ j hj ih =>
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (le_trans hr hj)
    have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hs := largeB_succ (le_trans hr hj)
    set x := largeB j
    set y := largeB (j + 1)
    have e3 : y ^ 2 * (r : ℝ) * (4 * (j : ℝ) ^ 2) = x ^ 2 * (r : ℝ) * (2 * (j : ℝ) + 1) ^ 2 := by
      rw [hs]
      field_simp <;> ring
    have e1 : largeB r ^ 2 * ((j : ℝ) + 1) * (4 * (j : ℝ) ^ 2) ≤
        largeB r ^ 2 * (j : ℝ) * (2 * (j : ℝ) + 1) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (largeB r)) (Nat.cast_nonneg (α := ℝ) j)]
    have e2 : largeB r ^ 2 * (j : ℝ) * (2 * (j : ℝ) + 1) ^ 2 ≤
        x ^ 2 * (r : ℝ) * (2 * (j : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right ih (sq_nonneg _)
    have h4 : (0 : ℝ) < 4 * (j : ℝ) ^ 2 := by positivity
    push_cast
    exact le_of_mul_le_mul_right (by linarith) h4

lemma largeB_gap {r : ℕ} (hr : 1 ≤ r) {j : ℕ} (hrj : r ≤ j) :
    largeB r + ((j : ℝ) - r) * (largeB j / (2 * (j : ℝ))) ≤ largeB j := by
  induction j, hrj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (le_trans hr hj)
    have hx : 0 < largeB j := largeB_pos (le_trans hr hj)
    have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hs := largeB_succ (le_trans hr hj)
    set x := largeB j
    have hsum : largeB (j + 1) = x + x / (2 * (j : ℝ)) := by
      rw [hs]
      field_simp <;> ring
    have hq : largeB (j + 1) / (2 * ((j : ℝ) + 1)) =
        x / (2 * (j : ℝ)) * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) := by
      rw [hs]
      field_simp <;> ring
    set p := x / (2 * (j : ℝ)) with hpdef
    have hp0 : 0 ≤ p := by positivity
    have hfrac : (2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hq' : largeB (j + 1) / (2 * ((j : ℝ) + 1)) ≤ p := by
      rw [hq]
      exact mul_le_of_le_one_right hp0 hfrac
    have hr' : (r : ℝ) ≤ j := by exact_mod_cast hj
    push_cast
    have h1 : ((j : ℝ) + 1 - r) * (largeB (j + 1) / (2 * ((j : ℝ) + 1))) ≤ ((j : ℝ) + 1 - r) * p :=
      mul_le_mul_of_nonneg_left hq' (by linarith)
    have h2 : ((j : ℝ) + 1 - r) * p = ((j : ℝ) - r) * p + p := by ring
    linarith

/-- `β_n² ≥ (5/8) n` for even `n ≥ 100`. -/
lemma large_beta_sq_ge {M : ℕ} (hM : 50 ≤ M) :
    (5 / 8 : ℝ) * ((2 * M : ℕ) : ℝ) ≤ beta (2 * M) ^ 2 := by
  have hq : ((5 : ℚ) / 8) * 100 ≤ betaQ 100 ^ 2 := by decide +kernel
  have hR : (5 / 8 : ℝ) * 100 ≤ beta 100 ^ 2 := by
    have h2 : (((5 : ℚ) / 8 * 100 : ℚ) : ℝ) ≤ ((betaQ 100 ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
    rw [Rat.cast_pow, betaQ_cast (by norm_num)] at h2
    have h3 : (((5 : ℚ) / 8 * 100 : ℚ) : ℝ) = (5 / 8 : ℝ) * 100 := by push_cast; ring
    rw [h3] at h2
    exact h2
  have hm := largeB_sq_mono (r := 50) (by norm_num) hM
  have h50 : largeB 50 = beta 100 := rfl
  have hMB : largeB M = beta (2 * M) := rfl
  rw [h50, hMB] at hm
  have hM' : (50 : ℝ) ≤ M := by exact_mod_cast hM
  have h50' : ((50 : ℕ) : ℝ) = 50 := by norm_num
  have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [h50'] at hm
  rw [hcast]
  have hRM := mul_le_mul_of_nonneg_right hR (by linarith : (0 : ℝ) ≤ M)
  linarith

/-! ## The vertex value: monotonicity and the odd excess -/

private lemma large_ones (n : ℕ) (φ : ℝ → ℝ) :
    signMean φ (fun _ : Fin n => (1 : ℝ)) = signExp φ n := by
  induction n generalizing φ with
  | zero => simp [signMean_zero, signExp]
  | succ n ih =>
    have he : (Fin.cons (1 : ℝ) (fun _ : Fin n => (1 : ℝ)) : Fin (n + 1) → ℝ) =
        (fun _ => 1) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [← he, signMean_cons]
    simp only [ih, signExp]

lemma large_beta_eq_signExp (n : ℕ) : beta n = signExp (smooth 0) n := by
  have he : smooth 0 = (fun z : ℝ => |z|) := funext smooth_zero
  rw [he]
  simpa only [signMean, beta, mul_one] using (large_ones n (fun z => |z|))

private lemma large_pair_le {F : ℝ → ℝ} (hF : ConvexOn ℝ Set.univ F)
    {d t : ℝ} (hlo : -t ≤ d) (hhi : d ≤ t) :
    F d + F (-d) ≤ F t + F (-t) := by
  by_cases ht : t = 0
  · have hd : d = 0 := by linarith
    simp [hd, ht]
  · let u : ℝ := (t + d) / (2 * t)
    let v : ℝ := (t - d) / (2 * t)
    have hu : 0 ≤ u := div_nonneg (by linarith) (by linarith)
    have hv : 0 ≤ v := div_nonneg (by linarith) (by linarith)
    have huv : u + v = 1 := by
      dsimp only [u, v]
      field_simp [ht] <;> ring
    have hp : u * t + v * (-t) = d := by
      dsimp only [u, v]
      field_simp [ht] <;> ring
    have hm : u * (-t) + v * t = -d := by
      calc
        _ = -(u * t + v * (-t)) := by ring
        _ = -d := by rw [hp]
    have H₁ := hF.2 (Set.mem_univ t) (Set.mem_univ (-t)) hu hv huv
    have H₂ := hF.2 (Set.mem_univ (-t)) (Set.mem_univ t) hu hv huv
    simp only [smul_eq_mul, hp, hm] at H₁ H₂
    calc
      F d + F (-d) ≤ (u * F t + v * F (-t)) + (u * F (-t) + v * F t) :=
        add_le_add H₁ H₂
      _ = (u + v) * (F t + F (-t)) := by ring
      _ = _ := by rw [huv, one_mul]

lemma large_vexp_le {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : vertexExp φ k θ ≤ signExp φ (k + 1) := by
  let F : ℝ → ℝ := fun t => signExp (fun z => φ (z + t)) k
  have hF : ConvexOn ℝ Set.univ F := convexOn_signExp_shift hφ k
  have hV (t : ℝ) : vertexExp φ k t = (F t + F (-t)) / 2 := by
    simp only [vertexExp, F, sub_eq_add_neg]
  rw [← vertexExp_one, hV θ, hV 1]
  have := large_pair_le hF (d := θ) (t := 1) (by linarith) h1
  linarith

lemma large_sexp_le_succ {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (k : ℕ) :
    signExp φ k ≤ signExp φ (k + 1) := by
  rw [← vertexExp_zero φ k]
  exact large_vexp_le hφ k le_rfl zero_le_one

lemma large_sexp_mono {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {k K : ℕ} (h : k ≤ K) :
    signExp φ k ≤ signExp φ K := by
  induction K, h using Nat.le_induction with
  | base => exact le_rfl
  | succ K _ ih => exact ih.trans (large_sexp_le_succ hφ K)

lemma large_smooth_split (τ z : ℝ) :
    smooth τ z = smooth 0 z + (max (τ - |z|) 0) ^ 2 / (2 * τ) := by
  rw [smooth_zero]
  rfl

/-- The midpoint estimate `a₊² ≤ ((a+1)₊³ − (a−1)₊³)/6`. -/
lemma large_mid (a : ℝ) :
    (max a 0) ^ 2 ≤ ((max (a + 1) 0) ^ 3 - (max (a - 1) 0) ^ 3) / 6 := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith : a - 1 ≤ 0)]
    have h3 : 0 ≤ (max (a + 1) 0) ^ 3 := pow_nonneg (le_max_right _ _) 3
    nlinarith
  · rcases le_total a 1 with h' | h'
    · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ a + 1),
        max_eq_right (by linarith : a - 1 ≤ 0)]
      nlinarith [mul_nonneg h (sub_nonneg.mpr h'), pow_nonneg h 3]
    · rw [max_eq_left h, max_eq_left (by linarith : 0 ≤ a + 1),
        max_eq_left (by linarith : 0 ≤ a - 1)]
      nlinarith

lemma large_odd_abs (i j : ℕ) : 1 ≤ |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + 0| := by
  push_cast
  rcases Nat.lt_or_ge j (i + 1) with h | h
  · have : (j : ℝ) ≤ i := by exact_mod_cast Nat.lt_succ_iff.mp h
    rw [abs_of_neg (by linarith)]
    linarith
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith

/-- The smoothing excess over the atoms of `S_{2i+1}`: at most `τ³/3`. -/
lemma large_excess_sum {τ : ℝ} (hτ : 0 ≤ τ) (i : ℕ) :
    ∑ j ∈ Finset.range (2 * i + 1 + 1),
      (max (τ - |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + 0|) 0) ^ 2 ≤ τ ^ 3 / 3 := by
  set K : ℝ := ((2 * i + 1 : ℕ) : ℝ) with hK
  let G : ℝ → ℝ := fun y => (max (τ - y) 0) ^ 3
  let H : ℝ → ℝ := fun y => if y < 0 then -(τ ^ 3 - G (-y)) / 6 else (τ ^ 3 - G y) / 6
  have hG (y : ℝ) (hy : 0 ≤ y) : 0 ≤ G y ∧ G y ≤ τ ^ 3 := by
    have h0 : 0 ≤ max (τ - y) 0 := le_max_right _ _
    have h1 : max (τ - y) 0 ≤ τ := max_le (by linarith) hτ
    exact ⟨pow_nonneg h0 3, pow_le_pow_left₀ h0 h1 3⟩
  have hG0 : G 0 = τ ^ 3 := by
    simp only [G, sub_zero, max_eq_left hτ]
  have hHpos (y : ℝ) (hy : 0 ≤ y) : H y = (τ ^ 3 - G y) / 6 := by
    simp only [H, if_neg (not_lt.mpr hy)]
  have hHneg (y : ℝ) (hy : y ≤ 0) : H y = -(τ ^ 3 - G (-y)) / 6 := by
    rcases lt_or_eq_of_le hy with h | h
    · simp only [H, if_pos h]
    · rw [h, hHpos 0 le_rfl, neg_zero, hG0]
      ring
  have hHbd (y : ℝ) : -(τ ^ 3 / 6) ≤ H y ∧ H y ≤ τ ^ 3 / 6 := by
    rcases le_total 0 y with hy | hy
    · rw [hHpos y hy]
      have := hG y hy
      constructor <;> nlinarith [pow_nonneg hτ 3]
    · rw [hHneg y hy]
      have := hG (-y) (by linarith)
      constructor <;> nlinarith [pow_nonneg hτ 3]
  have hterm (z : ℝ) (hz : 1 ≤ |z|) : (max (τ - |z|) 0) ^ 2 ≤ H (z + 1) - H (z - 1) := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h] at hz ⊢
      rw [hHpos (z + 1) (by linarith), hHpos (z - 1) (by linarith)]
      have hm := large_mid (τ - z)
      rw [show τ - z + 1 = τ - (z - 1) by ring, show τ - z - 1 = τ - (z + 1) by ring] at hm
      simp only [G]
      linarith
    · rw [abs_of_nonpos h] at hz ⊢
      rw [hHneg (z + 1) (by linarith), hHneg (z - 1) (by linarith)]
      have hm := large_mid (τ - -z)
      rw [show τ - -z + 1 = τ - -(z + 1) by ring, show τ - -z - 1 = τ - -(z - 1) by ring] at hm
      simp only [G]
      linarith
  let f : ℕ → ℝ := fun j => H (2 * (j : ℝ) - K + 0 - 1)
  have hstep (j : ℕ) :
      (max (τ - |2 * (j : ℝ) - K + 0|) 0) ^ 2 ≤ f (j + 1) - f j := by
    have h1 : f (j + 1) = H ((2 * (j : ℝ) - K + 0) + 1) := by
      simp only [f]
      congr 1
      push_cast
      ring
    have h2 : f j = H ((2 * (j : ℝ) - K + 0) - 1) := rfl
    rw [h1, h2]
    exact hterm _ (by rw [hK]; exact large_odd_abs i j)
  calc
    _ ≤ ∑ j ∈ Finset.range (2 * i + 1 + 1), (f (j + 1) - f j) :=
      Finset.sum_le_sum fun j _ => hstep j
    _ = f (2 * i + 1 + 1) - f 0 := Finset.sum_range_sub f _
    _ ≤ τ ^ 3 / 3 := by
      have a := (hHbd (2 * ((2 * i + 1 + 1 : ℕ) : ℝ) - K + 0 - 1)).2
      have b := (hHbd (2 * ((0 : ℕ) : ℝ) - K + 0 - 1)).1
      simp only [f]
      linarith

lemma large_odd_excess {τ : ℝ} (hτ : 0 < τ) (i : ℕ) :
    signExp (smooth τ) (2 * i + 1) ≤ beta (2 * i + 1) +
      ((2 * i + 1).choose i : ℝ) / 2 ^ (2 * i + 1) *
        ((∑ j ∈ Finset.range (2 * i + 1 + 1),
          (max (τ - |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + 0|) 0) ^ 2) / (2 * τ)) := by
  have e1 : signExp (smooth τ) (2 * i + 1) = (1 / 2 ^ (2 * i + 1)) *
      ∑ j ∈ Finset.range (2 * i + 1 + 1), ((2 * i + 1).choose j : ℝ) *
        smooth τ (2 * j - ((2 * i + 1 : ℕ) : ℝ) + 0) := by
    rw [← vertexExp_zero]
    exact vertexExp_smooth τ (2 * i + 1) 0
  have e0 : beta (2 * i + 1) = (1 / 2 ^ (2 * i + 1)) *
      ∑ j ∈ Finset.range (2 * i + 1 + 1), ((2 * i + 1).choose j : ℝ) *
        smooth 0 (2 * j - ((2 * i + 1 : ℕ) : ℝ) + 0) := by
    rw [large_beta_eq_signExp, ← vertexExp_zero]
    exact vertexExp_smooth 0 (2 * i + 1) 0
  have hc (j : ℕ) : ((2 * i + 1).choose j : ℝ) ≤ ((2 * i + 1).choose i : ℝ) := by
    have h := Nat.choose_le_middle j (2 * i + 1)
    have h2 : (2 * i + 1) / 2 = i := by omega
    rw [h2] at h
    exact_mod_cast h
  let E : ℕ → ℝ := fun j =>
    (max (τ - |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + 0|) 0) ^ 2 / (2 * τ)
  have hE (j : ℕ) : 0 ≤ E j := div_nonneg (sq_nonneg _) (by linarith)
  have hb : (∑ j ∈ Finset.range (2 * i + 1 + 1), ((2 * i + 1).choose j : ℝ) * E j) ≤
      ((2 * i + 1).choose i : ℝ) * ∑ j ∈ Finset.range (2 * i + 1 + 1), E j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hE j)
  have hsd : (∑ j ∈ Finset.range (2 * i + 1 + 1),
      (max (τ - |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + 0|) 0) ^ 2) / (2 * τ) =
      ∑ j ∈ Finset.range (2 * i + 1 + 1), E j := by
    rw [Finset.sum_div]
  rw [hsd]
  calc
    signExp (smooth τ) (2 * i + 1) = (1 / 2 ^ (2 * i + 1)) *
        ∑ j ∈ Finset.range (2 * i + 1 + 1), ((2 * i + 1).choose j : ℝ) *
          smooth τ (2 * j - ((2 * i + 1 : ℕ) : ℝ) + 0) := e1
    _ = (1 / 2 ^ (2 * i + 1)) *
          ∑ j ∈ Finset.range (2 * i + 1 + 1), ((2 * i + 1).choose j : ℝ) *
            smooth 0 (2 * j - ((2 * i + 1 : ℕ) : ℝ) + 0) +
        (1 / 2 ^ (2 * i + 1)) *
          ∑ j ∈ Finset.range (2 * i + 1 + 1), ((2 * i + 1).choose j : ℝ) * E j := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [large_smooth_split τ]
      dsimp only [E]
      ring
    _ ≤ beta (2 * i + 1) + (1 / 2 ^ (2 * i + 1)) *
          (((2 * i + 1).choose i : ℝ) * ∑ j ∈ Finset.range (2 * i + 1 + 1), E j) := by
      rw [e0]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

lemma large_odd_bound {τ : ℝ} (hτ : 0 < τ) (i : ℕ) :
    signExp (smooth τ) (2 * i + 1) ≤
      beta (2 * i + 1) + beta (2 * i + 1) / (2 * (i : ℝ) + 2) * (τ ^ 2 / 6) := by
  have h := large_odd_excess hτ i
  rw [large_mid_mass] at h
  have hs := large_excess_sum hτ.le i
  have hd : (∑ j ∈ Finset.range (2 * i + 1 + 1),
      (max (τ - |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + 0|) 0) ^ 2) / (2 * τ) ≤ τ ^ 2 / 6 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ τ ^ 3 / 3 := hs
      _ = τ ^ 2 / 6 * (2 * τ) := by ring
  have hp : 0 ≤ beta (2 * i + 1) / (2 * (i : ℝ) + 2) :=
    div_nonneg (beta_pos (by omega)).le (by positivity)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hp))

lemma large_odd_zero {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (i : ℕ) :
    signExp (smooth τ) (2 * i + 1) ≤ beta (2 * i + 1) := by
  have h := large_odd_excess hτ i
  have hz : (∑ j ∈ Finset.range (2 * i + 1 + 1),
      (max (τ - |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + 0|) 0) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have := large_odd_abs i j
    have hm0 : max (τ - |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + 0|) 0 = 0 := max_eq_right (by linarith)
    rw [hm0]
    ring
  rw [hz] at h
  simpa using h

/-- The top cell `ℓ ∈ [n − 1, n)`: no atom is smoothed. -/
lemma large_top (i : ℕ) {τ θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hτ : τ ≤ 1 - θ) :
    vertexExp (smooth τ) (2 * i + 1) θ ≤ beta (2 * i + 1 + 1) := by
  have he : vertexExp (smooth τ) (2 * i + 1) θ = vertexExp (smooth 0) (2 * i + 1) θ := by
    rw [vertexExp_smooth, vertexExp_smooth]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hz : τ ≤ |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + θ| := by
      push_cast
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · have : (j : ℝ) ≤ i := by exact_mod_cast Nat.lt_succ_iff.mp h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    have hm0 : max (τ - |2 * (j : ℝ) - ((2 * i + 1 : ℕ) : ℝ) + θ|) 0 = 0 := max_eq_right (by linarith)
    rw [large_smooth_split τ, hm0]
    ring
  rw [he, large_beta_eq_signExp]
  exact large_vexp_le (convexOn_smooth le_rfl) _ hθ0 hθ1

/-! ## Paying for the excess -/

lemma large_final {i M : ℕ} (hlt : i + 1 < M) (h5 : (5 / 8 : ℝ) * M ≤ (i : ℝ) + 1) {τ : ℝ}
    (hτ : τ ^ 2 ≤ (237 / 50) * ((M : ℝ) - ((i : ℝ) + 1))) :
    beta (2 * i + 2) + beta (2 * i + 2) / (2 * (i : ℝ) + 2) * (τ ^ 2 / 6) ≤ beta (2 * M) := by
  have hr1 : 1 ≤ i + 1 := by omega
  have hB : beta (2 * i + 2) = largeB (i + 1) := by
    unfold largeB
    rw [show 2 * (i + 1) = 2 * i + 2 by ring]
  have hBM : beta (2 * M) = largeB M := rfl
  rw [hB, hBM]
  have hm := largeB_sq_mono hr1 hlt.le
  have hg := largeB_gap hr1 hlt.le
  push_cast at hm hg
  have hx : 0 < largeB (i + 1) := largeB_pos hr1
  have hy : 0 < largeB M := largeB_pos (by omega)
  have hM1 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  set x := largeB (i + 1)
  set y := largeB M
  set r : ℝ := (i : ℝ) + 1 with hrdef
  have hr : 0 < r := by positivity
  -- x ρ M ≤ y r with ρ = 79/100
  have hsq : (x * (79 / 100) * M) ^ 2 ≤ (y * r) ^ 2 := by
    have h1 : (79 / 100 : ℝ) ^ 2 * M ≤ r := by nlinarith
    have h2 : x ^ 2 * M * ((79 / 100 : ℝ) ^ 2 * M) ≤ y ^ 2 * r * r :=
      calc
        x ^ 2 * M * ((79 / 100 : ℝ) ^ 2 * M) ≤ x ^ 2 * M * r :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ y ^ 2 * r * r := mul_le_mul_of_nonneg_right hm hr.le
    nlinarith
  have hxr : x * (79 / 100) * M ≤ y * r := by
    by_contra hc
    push_neg at hc
    have := mul_self_lt_mul_self (by positivity) hc
    nlinarith
  set p := x / (2 * r) with hpdef
  set q := y / (2 * (M : ℝ)) with hqdef
  have hp0 : 0 ≤ p := by positivity
  have hpq : p * (79 / 100) ≤ q := by
    rw [hpdef, hqdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h1 : p * (τ ^ 2 / 6) ≤ p * ((237 / 50) * ((M : ℝ) - r) / 6) :=
    mul_le_mul_of_nonneg_left (by linarith) hp0
  have h2 : p * ((237 / 50) * ((M : ℝ) - r) / 6) = (p * (79 / 100)) * ((M : ℝ) - r) := by ring
  have h3 : (p * (79 / 100)) * ((M : ℝ) - r) ≤ q * ((M : ℝ) - r) :=
    mul_le_mul_of_nonneg_right hpq (by
      have : ((i + 1 : ℕ) : ℝ) < M := by exact_mod_cast hlt
      push_cast at this
      linarith)
  have hp2 : x / (2 * (i : ℝ) + 2) = p := by
    rw [hpdef, hrdef]
    ring
  rw [hp2]
  have hg' : x + ((M : ℝ) - r) * q ≤ y := hg
  linarith

/-! ## The real inequalities -/

lemma large_c_bound {β N : ℝ} (hβ : 0 < β) (hN : 0 < N) (hb : (5 / 8) * N ≤ β ^ 2) :
    ((β + Real.sqrt N) / (2 * β ^ 2)) ^ 2 * N ≤ 103 / 50 := by
  set s := Real.sqrt N with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = N := Real.sq_sqrt hN.le
  have hsb : s ≤ (1265 / 1000) * β := by
    by_contra hc
    push_neg at hc
    have := mul_self_lt_mul_self (by positivity) hc
    nlinarith
  have hcs : (β + s) / (2 * β ^ 2) * s ≤ 14326125 / 10000000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsb hβ.le]
  have hcs0 : 0 ≤ (β + s) / (2 * β ^ 2) * s := by positivity
  have he : ((β + s) / (2 * β ^ 2)) ^ 2 * N = ((β + s) / (2 * β ^ 2) * s) ^ 2 := by
    rw [mul_pow, hs2]
  rw [he]
  nlinarith [mul_self_le_mul_self hcs0 hcs]

lemma large_X {N h : ℝ} (hN : 100 ≤ N) (h0 : 0 ≤ h) (h2 : h ≤ 2 * N) :
    h ^ 2 * (2 * N - h) ^ 2 / N ^ 3 ≤ h ^ 2 / 25 := by
  rw [div_le_iff₀ (by positivity)]
  have a : (2 * N - h) ^ 2 ≤ 4 * N ^ 2 := by nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 4 * N - h)]
  have b : h ^ 2 * (2 * N - h) ^ 2 ≤ h ^ 2 * (4 * N ^ 2) :=
    mul_le_mul_of_nonneg_left a (sq_nonneg h)
  have c : h ^ 2 * (4 * N ^ 2) ≤ h ^ 2 / 25 * N ^ 3 := by
    have h3 : 4 * N ^ 2 * 25 ≤ N ^ 3 := by nlinarith [mul_nonneg (sq_nonneg N) (by linarith : (0 : ℝ) ≤ N - 100)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg h)]
  linarith

lemma large_real {N h d : ℝ} (hN : 100 ≤ N) (h0 : 0 ≤ h) (hh : h ≤ 3 / 8 * N) (hd1 : 1 ≤ d)
    (hhd : h ≤ 2 * d + 3) : (103 / 50) * (h ^ 2 * (2 * N - h) ^ 2 / N ^ 3) ≤ (237 / 50) * d := by
  rcases le_total h 22 with h22 | h22
  · have hX := large_X hN h0 (by linarith)
    rcases le_total h 7 with h7 | h7
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h7) (sub_nonneg.mpr h22)]
  · have hf : h * (2 * N - h) ^ 2 ≤ (507 / 512) * N ^ 3 := by
      have ha : 0 ≤ 3 / 8 * N - h := by linarith
      have hb : 0 ≤ 4 * N ^ 2 - 4 * N * (3 / 8 * N + h) + ((3 / 8 * N) ^ 2 + 3 / 8 * N * h + h ^ 2) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N) ha, sq_nonneg h, sq_nonneg N]
      nlinarith [mul_nonneg ha hb]
    have hX : h ^ 2 * (2 * N - h) ^ 2 / N ^ 3 ≤ (507 / 512) * h := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hf h0]
    nlinarith

/-! ## Assembly -/

lemma large_cell {M i k : ℕ} (hiM : i + 1 ≤ M) (hk : k + 1 ≤ 2 * i + 1) {τ θ : ℝ} (hτ : 0 < τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h5 : (5 / 8 : ℝ) * M ≤ (i : ℝ) + 1)
    (hlast : i + 1 = M → τ ≤ 1)
    (hgen : i + 1 < M → τ ^ 2 ≤ (237 / 50) * ((M : ℝ) - ((i : ℝ) + 1))) :
    vertexExp (smooth τ) k θ ≤ beta (2 * M) := by
  have hconv := convexOn_smooth hτ.le
  have h1 : vertexExp (smooth τ) k θ ≤ signExp (smooth τ) (2 * i + 1) :=
    (large_vexp_le hconv k hθ0 hθ1).trans (large_sexp_mono hconv hk)
  refine h1.trans ?_
  rcases Nat.lt_or_ge (i + 1) M with hlt | hge
  · have h2 := large_odd_bound hτ i
    rw [← large_beta_even_eq_odd] at h2
    exact h2.trans (large_final hlt h5 (hgen hlt))
  · have hM : i + 1 = M := by omega
    have h2 := large_odd_zero hτ (hlast hM) i
    rw [← large_beta_even_eq_odd, show 2 * i + 2 = 2 * M by omega] at h2
    exact h2

set_option maxHeartbeats 1000000 in
theorem ellipsoidBound_large (n : ℕ) (hn : 100 ≤ n) (he : Even n) : EllipsoidBound n := by
  obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by obtain ⟨r, hr⟩ := he; omega⟩
  have hM : 50 ≤ M := by omega
  have hN : (100 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast hn
  have hb0 := large_beta_sq_ge hM
  have hβ : 0 < beta (2 * M) := beta_pos (by omega)
  have hb : ((2 * M : ℕ) : ℝ) ≤ 2 * beta (2 * M) ^ 2 := by linarith
  refine ellipsoidBound_of_smoothCert (by omega) hb
    (c := (beta (2 * M) + Real.sqrt ((2 * M : ℕ) : ℝ)) / (2 * beta (2 * M) ^ 2)) ?_
  unfold SmoothCert
  refine ⟨le_rfl, ?_⟩
  intro ℓ hlo hhi
  set N : ℝ := ((2 * M : ℕ) : ℝ) with hNdef
  set β := beta (2 * M) with hβdef
  set c := (β + Real.sqrt N) / (2 * β ^ 2) with hcdef
  have hℓ0 : 0 < ℓ := lt_of_le_of_lt (sq_nonneg _) hlo
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hc0 : 0 < c := by positivity
  have hcN : c ^ 2 * N ≤ 103 / 50 := large_c_bound hβ hN0 hb0
  have hMN : N = 2 * (M : ℝ) := by rw [hNdef]; push_cast; ring
  -- the smoothing level
  have hd0 : 0 < N - ℓ ^ 2 / N := by
    have : ℓ ^ 2 / N < N := by
      rw [div_lt_iff₀ hN0]
      nlinarith only [hhi, hℓ0]
    linarith
  have hτpos : 0 < c * (N - ℓ ^ 2 / N) := mul_pos hc0 hd0
  have hτsq : (c * (N - ℓ ^ 2 / N)) ^ 2 ≤ (103 / 50) * ((N - ℓ) ^ 2 * (2 * N - (N - ℓ)) ^ 2 / N ^ 3) := by
    have he : (c * (N - ℓ ^ 2 / N)) ^ 2 = (c ^ 2 * N) * ((N - ℓ) ^ 2 * (2 * N - (N - ℓ)) ^ 2 / N ^ 3) := by
      field_simp <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hcN (by positivity)
  have hX := large_X hN (h := N - ℓ) (by linarith) (by linarith)
  set τ := c * (N - ℓ ^ 2 / N) with hτdef
  -- the cell of ℓ
  unfold vertexValue
  set k := ⌊ℓ⌋₊ with hkdef
  have hk1 : (k : ℝ) ≤ ℓ := Nat.floor_le hℓ0.le
  have hk2 : ℓ < (k : ℝ) + 1 := Nat.lt_floor_add_one ℓ
  have hkn : k < 2 * M := (Nat.floor_lt hℓ0.le).mpr hhi
  have hθ0 : 0 ≤ ℓ - k := by linarith
  have hθ1 : ℓ - k ≤ 1 := by linarith
  have hlo' : (5 / 8 : ℝ) * N < ℓ := lt_of_le_of_lt hb0 hlo
  rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
  · -- k = 2j: round up to K = 2j + 1
    have hjM : j + 1 ≤ M := by omega
    have hkj : (k : ℝ) = 2 * (j : ℝ) := by rw [hj]; push_cast; ring
    refine large_cell (M := M) (k := k) (i := j) hjM (by omega) hτpos hθ0 hθ1 ?_ ?_ ?_
    · linarith
    · intro hl
      have hMj : (M : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hl.symm
      have hh3 : N - ℓ ≤ 3 := by linarith
      have h9 : (N - ℓ) ^ 2 ≤ 9 := by nlinarith only [hh3, hhi]
      have : τ ^ 2 ≤ 1 := by linarith
      nlinarith only [this, hτpos]
    · intro hl
      have hl' : j + 1 + 1 ≤ M := hl
      have hMj : (j : ℝ) + 1 + 1 ≤ M := by exact_mod_cast hl'
      have hr := large_real hN (h := N - ℓ) (d := (M : ℝ) - ((j : ℝ) + 1)) (by linarith)
        (by linarith) (by linarith) (by linarith)
      have e : 2 * N - (N - ℓ) = 2 * N - (N - ℓ) := rfl
      linarith
  · -- k = 2j + 1
    rcases Nat.lt_or_ge (j + 1) M with hlt | hge
    · -- round up to K = 2j + 3
      have hkj : (k : ℝ) = 2 * (j : ℝ) + 1 := by rw [hj]; push_cast; ring
      refine large_cell (M := M) (k := k) (i := j + 1) (by omega) (by omega) hτpos hθ0 hθ1 ?_ ?_ ?_
      · push_cast
        linarith
      · intro hl
        have hMj : (M : ℝ) = (j : ℝ) + 1 + 1 := by exact_mod_cast hl.symm
        have hh3 : N - ℓ ≤ 3 := by linarith
        have h9 : (N - ℓ) ^ 2 ≤ 9 := by nlinarith only [hh3, hhi]
        have : τ ^ 2 ≤ 1 := by linarith
        nlinarith only [this, hτpos]
      · intro hl
        have hl' : j + 1 + 1 + 1 ≤ M := hl
        have hMj : (j : ℝ) + 1 + 1 + 1 ≤ M := by exact_mod_cast hl'
        push_cast
        have hr := large_real hN (h := N - ℓ) (d := (M : ℝ) - ((j : ℝ) + 1 + 1)) (by linarith)
          (by linarith) (by linarith) (by linarith)
        linarith
    · -- the top cell k = n − 1
      have hjM : j + 1 = M := by omega
      have hkj : (k : ℝ) = 2 * (j : ℝ) + 1 := by rw [hj]; push_cast; ring
      have hMj : (M : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hjM.symm
      have hh : N - ℓ = 1 - (ℓ - k) := by linarith
      have hτh : τ ≤ 1 - (ℓ - k) := by
        rw [← hh]
        have hpos : 0 < N - ℓ := by linarith
        have : τ ^ 2 ≤ (N - ℓ) ^ 2 := by nlinarith only [hτsq, hX, sq_nonneg (N - ℓ)]
        nlinarith only [this, hpos, hτpos]
      have ht := large_top j hθ0 hθ1 hτh
      rw [show 2 * j + 1 + 1 = 2 * M by omega] at ht
      calc
        vertexExp (smooth τ) k (ℓ - k) = vertexExp (smooth τ) (2 * j + 1) (ℓ - k) := by rw [hj]
        _ ≤ _ := ht

end QuantumRAC
