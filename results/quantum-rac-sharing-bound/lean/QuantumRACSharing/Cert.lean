import QuantumRACSharing.Assembly
import QuantumRACSharing.Smoothing
import QuantumRACSharing.Vertex

/-!
# The vector inequality from a smoothing certificate (layer L2)

For `ℓ = Σ_j |a_j|` in `(β², n)` and `q > β²/n`, put `u = (1 − q)/q` and `τ = c (n − ℓ²/n)`. Pointwise
`√(qA² + (1 − q)|Y|²) = √q √(A² + u|Y|²) ≤ √q (f_τ(A) + u|Y|²/(2τ))`; averaging, the vertex bound
and `E|Y|² = Σ|t_j|² ≤ n − Σ a_j² ≤ n − ℓ²/n` give at most `√q (Φ(ℓ, τ) + u/(2c))`, and a
certificate `Φ(ℓ, c(n − ℓ²/n)) ≤ β` with `c ≥ (β + √n)/(2β²)` closes it. The remaining
`(q, ℓ)` are handled by Jensen's inequality (`ℓ ≤ β²` or `q ≤ β²/n`, using `n ≤ 2β²`) or directly
(`ℓ = n`).
-/

namespace QuantumRAC


/-- `Φ(ℓ, τ)`: the vertex value of the smoothed absolute value. -/
noncomputable def vertexValue (τ ℓ : ℝ) : ℝ := vertexExp (smooth τ) ⌊ℓ⌋₊ (ℓ - ⌊ℓ⌋₊)

/-- A smoothing certificate for size `n` with constant `c`. -/
def SmoothCert (n : ℕ) (c : ℝ) : Prop :=
  (beta n + Real.sqrt n) / (2 * beta n ^ 2) ≤ c ∧
    ∀ ℓ : ℝ, beta n ^ 2 < ℓ → ℓ < n → vertexValue (c * (n - ℓ ^ 2 / n)) ℓ ≤ beta n

lemma convexOn_smooth {t : ℝ} (ht : 0 ≤ t) : ConvexOn ℝ Set.univ (smooth t) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  have he : a * t + (1 - a) * t = t := by ring
  simpa only [hb', smul_eq_mul, he] using
    (smooth_convex (t := t) (t' := t) (z := x) (z' := y) ht ht ha (by linarith))

private lemma cert_shifted_sq {n : ℕ} (a : Fin n → ℝ) (d : ℝ) :
    signMean (fun z => (z + d) ^ 2) a = (∑ j, a j ^ 2) + d ^ 2 := by
  induction n generalizing d with
  | zero => simp [signMean_zero]
  | succ n ih =>
    let b : Fin n → ℝ := fun j => a j.succ
    have he : (Fin.cons (a 0) b : Fin (n + 1) → ℝ) = a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [b]
    rw [← he, signMean_cons, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, sub_eq_add_neg, add_assoc, ih] <;> ring

/-- `E (Σ_j s_j a_j)² = Σ_j a_j²`. -/
lemma signMean_sq {n : ℕ} (a : Fin n → ℝ) :
    (1 / 2 ^ n) * ∑ x : Fin n → Fin 2, (∑ j, sgn (x j) * a j) ^ 2 = ∑ j, a j ^ 2 := by
  simpa [signMean] using cert_shifted_sq a 0

private lemma cert_sum_sq_le {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
  classical
  first
  | simpa using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) f)
  | -- Equivalently, sum the nonnegative squared pairwise differences.
    have h : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have e (u v : ℝ) : (u - v) ^ 2 = u ^ 2 + v ^ 2 - (2 * u) * v := by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
    nlinarith only [h]

/-- Jensen for the square root: `E √Z ≤ √(E Z)`. -/
lemma mean_sqrt_le {n : ℕ} (Z : (Fin n → Fin 2) → ℝ) (hZ : ∀ x, 0 ≤ Z x) :
    (1 / 2 ^ n) * ∑ x, Real.sqrt (Z x) ≤ Real.sqrt ((1 / 2 ^ n) * ∑ x, Z x) := by
  let d : ℝ := 2 ^ n
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : (∑ x, Real.sqrt (Z x)) ^ 2 ≤ d * ∑ x, Z x := by
    simpa [d, Fintype.card_fun, Real.sq_sqrt, hZ] using
      (cert_sum_sq_le (fun x => Real.sqrt (Z x)))
  have hm : ((1 / d) * ∑ x, Real.sqrt (Z x)) ^ 2 ≤ (1 / d) * ∑ x, Z x := by
    rw [mul_pow]
    calc
      (1 / d) ^ 2 * (∑ x, Real.sqrt (Z x)) ^ 2 ≤
          (1 / d) ^ 2 * (d * ∑ x, Z x) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _ := by field_simp [hd.ne'] <;> ring
  calc
    _ ≤ |(1 / d) * ∑ x, Real.sqrt (Z x)| := le_abs_self _
    _ = Real.sqrt (((1 / d) * ∑ x, Real.sqrt (Z x)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hm

/-- `β_n² ≤ n`. -/
lemma beta_sq_le (n : ℕ) : beta n ^ 2 ≤ n := by
  let A : (Fin n → Fin 2) → ℝ := fun x => ∑ j, sgn (x j)
  have hA : (1 / 2 ^ n) * ∑ x, (A x) ^ 2 = (n : ℝ) := by
    simpa [A] using (signMean_sq (fun _ : Fin n => (1 : ℝ)))
  have h := mean_sqrt_le (fun x => (A x) ^ 2) (fun x => sq_nonneg _)
  rw [hA] at h
  have hb : beta n ≤ Real.sqrt n := by simpa [beta, A, Real.sqrt_sq_eq_abs] using h
  have hb0 : 0 ≤ beta n := by
    unfold beta
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  calc
    beta n ^ 2 ≤ (Real.sqrt n) ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self hb0 hb
    _ = _ := Real.sq_sqrt (Nat.cast_nonneg n)

lemma beta_pos {n : ℕ} (hn : 0 < n) : 0 < beta n := by
  classical
  unfold beta
  refine mul_pos (by positivity) ?_
  let x₀ : Fin n → Fin 2 := fun _ => 0
  have hx : 0 < |∑ j, sgn (x₀ j)| := by
    simpa [x₀, sgn] using (show (0 : ℝ) < n by exact_mod_cast hn)
  exact lt_of_lt_of_le hx
    (Finset.single_le_sum (fun (x : Fin n → Fin 2) _ => abs_nonneg (∑ j, sgn (x j)))
      (Finset.mem_univ x₀))

/-- The squared norm of `Σ_j s_j (√q a_j, √(1−q) t_j)`. -/
lemma ellVec_sum_sq {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : Fin n → ℝ)
    (t : Fin n → Fin 2 → ℝ) (x : Fin n → Fin 2) :
    (∑ j, sgn (x j) • ellVec q a t j) ⬝ᵥ (∑ j, sgn (x j) • ellVec q a t j) =
      q * (∑ j, sgn (x j) * a j) ^ 2 +
        (1 - q) * ((∑ j, sgn (x j) * t j 0) ^ 2 + (∑ j, sgn (x j) * t j 1) ^ 2) := by
  let S : V3 := ∑ j, sgn (x j) • ellVec q a t j
  have coord (i : Fin 3) : S i = ∑ j, sgn (x j) * ellVec q a t j i := by
    simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have pull (r : ℝ) (f : Fin n → ℝ) :
      (∑ j, sgn (x j) * (r * f j)) = r * ∑ j, sgn (x j) * f j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h0 : S 0 = Real.sqrt q * ∑ j, sgn (x j) * a j := by
    rw [coord]
    exact pull _ a
  have h1 : S 1 = Real.sqrt (1 - q) * ∑ j, sgn (x j) * t j 0 := by
    rw [coord]
    exact pull _ (fun j => t j 0)
  have h2 : S 2 = Real.sqrt (1 - q) * ∑ j, sgn (x j) * t j 1 := by
    rw [coord]
    exact pull _ (fun j => t j 1)
  change S ⬝ᵥ S = _
  simp only [dotProduct, Fin.sum_univ_three, h0, h1, h2, ← pow_two, mul_pow,
    Real.sq_sqrt hq0, Real.sq_sqrt (sub_nonneg.mpr hq1)] <;> ring

private noncomputable def certAvg {n : ℕ} (f : (Fin n → Fin 2) → ℝ) : ℝ :=
  (1 / 2 ^ n) * ∑ x, f x

private noncomputable def certA {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Fin 2) : ℝ :=
  ∑ j, sgn (x j) * a j

private noncomputable def certY {n : ℕ} (t : Fin n → Fin 2 → ℝ) (x : Fin n → Fin 2) : ℝ :=
  certA (fun j => t j 0) x ^ 2 + certA (fun j => t j 1) x ^ 2

private lemma certAvg_mono {n : ℕ} {f g : (Fin n → Fin 2) → ℝ} (h : ∀ x, f x ≤ g x) :
    certAvg f ≤ certAvg g := by
  unfold certAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma certAvg_add {n : ℕ} (f g : (Fin n → Fin 2) → ℝ) :
    certAvg (fun x => f x + g x) = certAvg f + certAvg g := by
  simp only [certAvg, Finset.sum_add_distrib, mul_add]

private lemma certAvg_scale {n : ℕ} (r : ℝ) (f : (Fin n → Fin 2) → ℝ) :
    certAvg (fun x => r * f x) = r * certAvg f := by
  simp only [certAvg, ← Finset.mul_sum] <;> ring

private lemma cert_coord_bound {v b d : ℝ} (h : v ^ 2 + (b ^ 2 + d ^ 2) ≤ 1) :
    |v| ≤ 1 ∧ v ^ 2 ≤ |v| := by
  have hv : |v| ^ 2 ≤ 1 := by
    rw [sq_abs]
    nlinarith only [h, sq_nonneg b, sq_nonneg d]
  have hv1 : |v| ≤ 1 := by
    simpa only [Real.sqrt_sq (abs_nonneg v), Real.sqrt_one] using Real.sqrt_le_sqrt hv
  refine ⟨hv1, ?_⟩
  simpa only [← pow_two, sq_abs, mul_one] using mul_le_mul_of_nonneg_left hv1 (abs_nonneg v)

private lemma cert_Y_le {n : ℕ} (a : Fin n → ℝ) (t : Fin n → Fin 2 → ℝ)
    (h : ∀ j, a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2) ≤ 1) :
    certAvg (certY t) ≤ (n : ℝ) - ∑ j, a j ^ 2 := by
  have hs : (∑ j, (a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2))) ≤ ∑ _j : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => h j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  have he (b : Fin n → ℝ) : certAvg (fun x => certA b x ^ 2) = ∑ j, b j ^ 2 :=
    signMean_sq b
  unfold certY
  simp only [certAvg_add, he]
  linarith

private lemma cert_jensen_region {n : ℕ} (A Y : (Fin n → Fin 2) → ℝ) {q W B : ℝ}
    (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hB : 0 ≤ B) (hN : (n : ℝ) ≤ 2 * B ^ 2)
    (hW : W ≤ n) (hs : W ≤ B ^ 2 ∨ q * n ≤ B ^ 2)
    (hA : certAvg (fun x => A x ^ 2) = W) (hY : ∀ x, 0 ≤ Y x)
    (hE : certAvg Y ≤ (n : ℝ) - W) :
    certAvg (fun x => Real.sqrt (q * A x ^ 2 + (1 - q) * Y x)) ≤ B := by
  have hq0 : 0 ≤ q := by linarith
  have hk : 0 ≤ 2 * q - 1 := by linarith
  have hv : (1 - q) * n + (2 * q - 1) * W ≤ B ^ 2 := by
    rcases hs with h | h
    · nlinarith only [mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr hq1),
        mul_le_mul_of_nonneg_left h hk]
    · nlinarith only [h, mul_le_mul_of_nonneg_left hW hk]
  calc
    _ ≤ Real.sqrt (certAvg (fun x => q * A x ^ 2 + (1 - q) * Y x)) :=
      mean_sqrt_le (fun x => q * A x ^ 2 + (1 - q) * Y x) fun x =>
        add_nonneg (mul_nonneg hq0 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hq1) (hY x))
    _ ≤ Real.sqrt (B ^ 2) := by
      apply Real.sqrt_le_sqrt
      simp only [certAvg_add, certAvg_scale, hA]
      nlinarith only [hv, mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hq1)]
    _ = B := Real.sqrt_sq hB

private lemma cert_ones (n : ℕ) (φ : ℝ → ℝ) :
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

private lemma cert_abs_endpoint {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (hℓ : (∑ j, |a j|) = (n : ℝ)) : signMean (fun z : ℝ => |z|) a ≤ beta n := by
  have habs : ConvexOn ℝ Set.univ (fun z : ℝ => |z|) := by
    have he : smooth 0 = (fun z : ℝ => |z|) := funext smooth_zero
    rw [← he]
    exact convexOn_smooth le_rfl
  have hb : signExp (fun z : ℝ => |z|) n = beta n := by
    simpa only [signMean, beta, mul_one] using (cert_ones n (fun z => |z|)).symm
  simpa [hℓ, vertexExp_zero, hb] using signMean_le_vertexExp habs a ha

private lemma cert_endpoint {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (Y : (Fin n → Fin 2) → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : ∀ j, |a j| ≤ 1) (hℓ : (∑ j, |a j|) = (n : ℝ))
    (hY : ∀ x, 0 ≤ Y x) (hE : certAvg Y ≤ 0) :
    certAvg (fun x => Real.sqrt (q * certA a x ^ 2 + (1 - q) * Y x)) ≤ beta n := by
  classical
  have hs : ∑ x, Y x ≤ 0 := by
    by_contra! hp
    exact (not_lt_of_ge hE) (mul_pos (by positivity : 0 < (1 : ℝ) / 2 ^ n) hp)
  have hz (x : Fin n → Fin 2) : Y x = 0 :=
    le_antisymm ((Finset.single_le_sum (fun i _ => hY i) (Finset.mem_univ x)).trans hs) (hY x)
  have hr : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq1
  calc
    _ = certAvg (fun x => Real.sqrt q * |certA a x|) := by
      simp only [hz, mul_zero, add_zero, Real.sqrt_mul hq0, Real.sqrt_sq_eq_abs]
    _ = Real.sqrt q * signMean (fun z : ℝ => |z|) a := certAvg_scale _ _
    _ ≤ Real.sqrt q * beta n :=
      mul_le_mul_of_nonneg_left (cert_abs_endpoint a ha hℓ) (Real.sqrt_nonneg _)
    _ ≤ beta n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (beta_pos hn).le

private lemma cert_smoothed_mean {n : ℕ} (A Y : (Fin n → Fin 2) → ℝ) {q u τ : ℝ}
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hqu : q * u = 1 - q) (hτ : 0 < τ) (hY : ∀ x, 0 ≤ Y x) :
    certAvg (fun x => Real.sqrt (q * A x ^ 2 + (1 - q) * Y x)) ≤
      Real.sqrt q * (certAvg (fun x => smooth τ (A x)) + (u / (2 * τ)) * certAvg Y) := by
  calc
    _ ≤ certAvg (fun x => Real.sqrt q * (smooth τ (A x) + (u / (2 * τ)) * Y x)) := by
      apply certAvg_mono
      intro x
      have hf : q * A x ^ 2 + (1 - q) * Y x = q * (A x ^ 2 + u * Y x) := by
        rw [← hqu]
        ring
      rw [hf, Real.sqrt_mul hq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc
        _ ≤ smooth τ (A x) + u * Y x / (2 * τ) := sqrt_le_smooth hτ (mul_nonneg hu (hY x)) _
        _ = _ := by ring
    _ = _ := by simp only [certAvg_scale, certAvg_add]

private lemma cert_budget {N ℓ W E c u : ℝ} (hN : 0 < N) (hc : 0 < c) (hu : 0 ≤ u)
    (hd : 0 < N - ℓ ^ 2 / N) (hW : ℓ ^ 2 ≤ N * W) (hE : E ≤ N - W) :
    u / (2 * (c * (N - ℓ ^ 2 / N))) * E ≤ u / (2 * c) := by
  let D := N - ℓ ^ 2 / N
  have hD : 0 < D := hd
  have hs : ℓ ^ 2 / N ≤ W := (div_le_iff₀ hN).2 (by linarith only [hW])
  have he : E ≤ D := by dsimp [D]; linarith only [hE, hs]
  calc
    _ ≤ u / (2 * (c * D)) * D := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp [hc.ne', hD.ne'] <;> ring

private lemma cert_finish {B N q c : ℝ} (hB : 0 < B) (hN : B ^ 2 ≤ N)
    (hq : 0 < q) (hq1 : q ≤ 1) (hbq : B ^ 2 ≤ q * N)
    (hc : (B + Real.sqrt N) / (2 * B ^ 2) ≤ c) :
    Real.sqrt q * (B + ((1 - q) / q) / (2 * c)) ≤ B := by
  let u := (1 - q) / q
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hq1) hq.le
  have hqu : q * (1 + u) = 1 := by dsimp [u]; field_simp [hq.ne'] <;> ring
  have hu₁ : 1 + u ≤ N / B ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < B ^ 2)).2
    calc
      (1 + u) * B ^ 2 ≤ (1 + u) * (q * N) := mul_le_mul_of_nonneg_left hbq (by positivity)
      _ = (q * (1 + u)) * N := by ring
      _ = N := by rw [hqu, one_mul]
  have hl := linear_le_beta_sqrt hB hN hc hu (by linarith only [hu₁])
  calc
    _ ≤ Real.sqrt q * (B * Real.sqrt (1 + u)) := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
    _ = B * Real.sqrt (q * (1 + u)) := by rw [Real.sqrt_mul hq.le]; ring
    _ = B := by rw [hqu, Real.sqrt_one, mul_one]

private lemma cert_interior {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (Y : (Fin n → Fin 2) → ℝ)
    {q c ℓ W : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hC : SmoothCert n c)
    (ha : ∀ j, |a j| ≤ 1) (hℓ : (∑ j, |a j|) = ℓ) (hℓ0 : 0 ≤ ℓ)
    (hlo : beta n ^ 2 < ℓ) (hhi : ℓ < n) (hbq : beta n ^ 2 ≤ q * n)
    (hCS : ℓ ^ 2 ≤ n * W) (hY : ∀ x, 0 ≤ Y x) (hE : certAvg Y ≤ (n : ℝ) - W) :
    certAvg (fun x => Real.sqrt (q * certA a x ^ 2 + (1 - q) * Y x)) ≤ beta n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hB := beta_pos hn
  have hc : 0 < c := lt_of_lt_of_le
    (div_pos (add_pos_of_pos_of_nonneg hB (Real.sqrt_nonneg _)) (by positivity)) hC.1
  have hd : 0 < (n : ℝ) - ℓ ^ 2 / n := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hN).2
    nlinarith only [mul_pos (sub_pos.mpr hhi) (add_pos_of_pos_of_nonneg hN hℓ0)]
  let τ := c * ((n : ℝ) - ℓ ^ 2 / n)
  let u := (1 - q) / q
  have hτ : 0 < τ := mul_pos hc hd
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hq1) hq.le
  have hqu : q * u = 1 - q := by dsimp [u]; field_simp [hq.ne'] <;> ring
  have hv : signMean (smooth τ) a ≤ vertexValue τ (∑ j, |a j|) :=
    signMean_le_vertexExp (convexOn_smooth hτ.le) a ha
  rw [hℓ] at hv
  have hs : certAvg (fun x => smooth τ (certA a x)) ≤ beta n := hv.trans (hC.2 ℓ hlo hhi)
  have he : u / (2 * τ) * certAvg Y ≤ u / (2 * c) := cert_budget hN hc hu hd hCS hE
  calc
    _ ≤ Real.sqrt q * (certAvg (fun x => smooth τ (certA a x)) + u / (2 * τ) * certAvg Y) :=
      cert_smoothed_mean (certA a) Y hq.le hu hqu hτ hY
    _ ≤ Real.sqrt q * (beta n + u / (2 * c)) :=
      mul_le_mul_of_nonneg_left (add_le_add hs he) (Real.sqrt_nonneg _)
    _ ≤ beta n := cert_finish hB (beta_sq_le n) hq hq1 hbq hC.1

theorem ellipsoidBound_of_smoothCert {n : ℕ} (hn : 0 < n) (hb : (n : ℝ) ≤ 2 * beta n ^ 2) {c : ℝ}
    (hC : SmoothCert n c) : EllipsoidBound n := by
  classical
  intro q hq hq1 a t hat
  let ℓ := ∑ j, |a j|
  let W := ∑ j, a j ^ 2
  have hqpos : 0 < q := by linarith
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have ht (j : Fin n) : a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2) ≤ 1 := by
    simpa only [dotProduct, Fin.sum_univ_two, pow_two] using hat j
  have ha (j : Fin n) : |a j| ≤ 1 := (cert_coord_bound (ht j)).1
  have hW : W ≤ ℓ := Finset.sum_le_sum fun j _ => (cert_coord_bound (ht j)).2
  have hℓn : ℓ ≤ n := by
    have h : (∑ j, |a j|) ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => ha j
    simpa [ℓ] using h
  have hCS : ℓ ^ 2 ≤ n * W := by
    simpa [ℓ, W, sq_abs] using (cert_sum_sq_le (fun j => |a j|))
  have hY (x : Fin n → Fin 2) : 0 ≤ certY t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE : certAvg (certY t) ≤ (n : ℝ) - W := cert_Y_le a t ht
  have hm : meanNorm n (ellVec q a t) =
      certAvg (fun x => Real.sqrt (q * certA a x ^ 2 + (1 - q) * certY t x)) := by
    simp only [meanNorm, certAvg, certY, certA, ellVec_sum_sq hqpos.le hq1]
  rw [hm]
  by_cases hs : ℓ ≤ beta n ^ 2 ∨ q * n ≤ beta n ^ 2
  · exact cert_jensen_region (certA a) (certY t) hq hq1 (beta_pos hn).le hb (hW.trans hℓn)
      (hs.elim (fun h => Or.inl (hW.trans h)) Or.inr) (signMean_sq a) hY hE
  by_cases he : ℓ = n
  · have hNW : (n : ℝ) ≤ W := by
      by_contra! h
      rw [he] at hCS
      nlinarith only [hCS, mul_lt_mul_of_pos_left h hN]
    exact cert_endpoint hn a (certY t) hqpos.le hq1 ha he hY (by linarith only [hE, hNW])
  have hlo : beta n ^ 2 < ℓ := lt_of_not_ge (fun h => hs (Or.inl h))
  have hbq : beta n ^ 2 < q * n := lt_of_not_ge (fun h => hs (Or.inr h))
  exact cert_interior hn a (certY t) hqpos hq1 hC ha rfl
    (Finset.sum_nonneg fun j _ => abs_nonneg (a j)) hlo (lt_of_le_of_ne hℓn he) hbq.le hCS hY hE


end QuantumRAC
