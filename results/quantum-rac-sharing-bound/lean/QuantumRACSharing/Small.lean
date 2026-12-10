import QuantumRACSharing.CertSound

/-!
# The vector inequality for n = 4, 6, 8 (small sizes)

`n = 8`: cells `k < n − 1` of the smoothing certificate, the tie shell `n − 1 ≤ ℓ < n` by tangent
bounds on and off the ties of `Σ_j s_j`, and the Jensen and endpoint cases as in `Cert.lean`.

`n = 4, 6` (second half of the file), where smoothing fails: below the tie shell a tangent bound
weighted by `1/|s₁ + ⋯ + s_{n−1}|`, with degree-two certificates on the sorted polytope, and the
tie shell with its exact constants.
-/

namespace QuantumRAC

open Matrix

/-- `certOK` without the last cell. -/
def smallCertOKBelow (n : ℕ) (c : ℚ) : Bool :=
  let β := betaQ n
  let b2 := β ^ 2
  decide (0 ≤ 2 * b2 * c - β) && decide ((n : ℚ) ≤ (2 * b2 * c - β) ^ 2) &&
    (List.range (n - 1)).all (cellOK n c b2 β)

/-- The smoothing certificate on `(β², n − 1)`. -/
def SmallSmoothCertBelow (n : ℕ) (c : ℝ) : Prop :=
  (beta n + Real.sqrt n) / (2 * beta n ^ 2) ≤ c ∧
    ∀ ℓ : ℝ, beta n ^ 2 < ℓ → ℓ < (n : ℝ) - 1 → vertexValue (c * (n - ℓ ^ 2 / n)) ℓ ≤ beta n

private lemma small_lower_bound {n : ℕ} (hn : 0 < n) {B c : ℚ} (hB : (B : ℝ) = beta n)
    (hz : 0 ≤ 2 * B ^ 2 * c - B) (hs : (n : ℚ) ≤ (2 * B ^ 2 * c - B) ^ 2) :
    (beta n + Real.sqrt n) / (2 * beta n ^ 2) ≤ (c : ℝ) := by
  have hz' : (0 : ℝ) ≤ 2 * (B : ℝ) ^ 2 * (c : ℝ) - (B : ℝ) := by exact_mod_cast hz
  have hs' : (n : ℝ) ≤ (2 * (B : ℝ) ^ 2 * (c : ℝ) - (B : ℝ)) ^ 2 := by exact_mod_cast hs
  rw [hB] at hz' hs'
  have hroot := Real.sqrt_le_sqrt hs'
  rw [Real.sqrt_sq hz'] at hroot
  have hden : 0 < 2 * beta n ^ 2 := mul_pos (by norm_num) (pow_pos (beta_pos hn) _)
  apply (div_le_iff₀ hden).2
  nlinarith only [hroot]

private lemma small_tangent_bounds {N c m x : ℝ} (hN : 0 < N) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hxN : x ≤ N) :
    0 ≤ c * (N - x ^ 2 / N) ∧ c * (N - x ^ 2 / N) ≤ c * (N + (m ^ 2 - 2 * m * x) / N) := by
  constructor
  · apply mul_nonneg hc
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hN).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxN) (add_nonneg hN.le hx)]
  · apply mul_le_mul_of_nonneg_left _ hc
    have hs : -(x ^ 2) / N ≤ (m ^ 2 - 2 * m * x) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      nlinarith only [sq_nonneg (m - x)]
    rw [neg_div] at hs
    linarith only [hs]

private lemma small_endpoint {k : ℕ} {t w B : ℚ} (h : cellSum k t w ≤ 2 ^ k * B) :
    (1 / (2 : ℝ) ^ k) * (∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * smooth t (2 * j - k + w)) ≤ (B : ℝ) := by
  have hs : ((cellSum k t w : ℚ) : ℝ) ≤ (2 : ℝ) ^ k * (B : ℝ) := by exact_mod_cast h
  rw [← cellSum_cast]
  calc
    _ ≤ (1 / (2 : ℝ) ^ k) * (2 ^ k * (B : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hp] <;> ring

private lemma small_interval_bound {f : ℝ → ℝ} {l r x B : ℝ}
    (hf : ConvexOn ℝ (Set.Icc l r) f) (hlx : l ≤ x) (hxr : x < r)
    (hl : f l ≤ B) (hr : f r ≤ B) : f x ≤ B := by
  have hlr : l < r := lt_of_le_of_lt hlx hxr
  have hp : 0 < r - l := sub_pos.mpr hlr
  let a := (r - x) / (r - l)
  let b := (x - l) / (r - l)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxr.le) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlx) hp.le
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [hp.ne'] <;> ring
  have hx : a * l + b * r = x := by
    dsimp only [a, b]
    field_simp [hp.ne'] <;> ring
  have hj : f (a * l + b * r) ≤ a * f l + b * f r :=
    hf.2 (show l ∈ Set.Icc l r from ⟨le_rfl, hlr.le⟩)
      (show r ∈ Set.Icc l r from ⟨hlr.le, le_rfl⟩) ha hb hab
  rw [hx] at hj
  calc
    f x ≤ a * f l + b * f r := hj
    _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left hl ha)
      (mul_le_mul_of_nonneg_left hr hb)
    _ = B := by rw [← add_mul, hab, one_mul]

theorem smallSmoothCertBelow_of_check {n : ℕ} (hn : 0 < n) {c : ℚ}
    (h : smallCertOKBelow n c = true) : SmallSmoothCertBelow n (c : ℝ) := by
  classical
  let B := betaQ n
  let D := B ^ 2
  have checks : 0 ≤ 2 * D * c - B ∧ (n : ℚ) ≤ (2 * D * c - B) ^ 2 ∧
      ∀ k : ℕ, k < n - 1 → cellOK n c D B k = true := by
    simpa only [smallCertOKBelow, D, B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, and_assoc] using h
  have hB : (B : ℝ) = beta n := betaQ_cast hn
  have hD : (D : ℝ) = beta n ^ 2 := by
    change ((B ^ 2 : ℚ) : ℝ) = _
    rw [Rat.cast_pow, hB]
  have hbound := small_lower_bound hn hB (c := c) checks.1 checks.2.1
  have hβ := beta_pos hn
  have hc : 0 ≤ (c : ℝ) :=
    (show 0 ≤ (beta n + Real.sqrt n) / (2 * beta n ^ 2) by positivity).trans hbound
  refine ⟨hbound, ?_⟩
  intro x hBx hxn1
  let k := ⌊x⌋₊
  have hx0 : 0 ≤ x := (sq_nonneg (beta n)).trans hBx.le
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hxk : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk1R : (k : ℝ) + 1 < (n : ℝ) := by linarith only [hkx, hxn1]
  have hk1 : k + 1 < n := by exact_mod_cast hk1R
  have hkn1 : k < n - 1 := by omega
  have hkn : k < n := by omega
  have hxn : x < (n : ℝ) := by linarith only [hxn1]
  have hskip : ¬ (k + 1 : ℚ) ≤ D := by
    intro hs
    have hs' : (k : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hs
    rw [hD] at hs'
    linarith only [hs', hBx, hxk]
  let l : ℚ := max (k : ℚ) D
  let r : ℚ := k + 1
  let m : ℚ := if k + 1 = n then n else (l + r) / 2
  have hends : cellSum k (tangentQ n c m l) (l - k) ≤ 2 ^ k * B ∧
      cellSum k (tangentQ n c m r) (r - k) ≤ 2 ^ k * B := by
    simpa only [cellOK, if_neg hskip, m, l, r, Bool.and_eq_true, decide_eq_true_eq]
      using checks.2.2 k hkn1
  have hl : (l : ℝ) = max (k : ℝ) (beta n ^ 2) := by
    change ((max (k : ℚ) D : ℚ) : ℝ) = _
    rw [← hD]
    first
    | push_cast <;> rfl
    | simp [Rat.cast_max]
  have hr : (r : ℝ) = (k : ℝ) + 1 := by simp [r]
  have hlx : (l : ℝ) ≤ x := by rw [hl]; exact max_le hkx hBx.le
  have hxr : x < (r : ℝ) := by rwa [hr]
  have hl0 : 0 ≤ (l : ℝ) := by
    rw [hl]
    exact (sq_nonneg _).trans (le_max_right _ _)
  have hrn : (r : ℝ) ≤ n := by
    rw [hr]
    exact_mod_cast (Nat.succ_le_of_lt hkn)
  let T (u : ℝ) := (c : ℝ) * (n + ((m : ℝ) ^ 2 - 2 * (m : ℝ) * u) / n)
  let G (u : ℝ) := (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * smooth (T u) (2 * j - k + (u - k))
  have hend (u : ℚ) (hu : cellSum k (tangentQ n c m u) (u - k) ≤ 2 ^ k * B) :
      G (u : ℝ) ≤ beta n := by
    have he := small_endpoint hu
    unfold tangentQ at he
    push_cast at he
    simpa only [G, T, hB] using he
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hT (u : ℝ) (hu : u ∈ Set.Icc (l : ℝ) (r : ℝ)) : 0 ≤ T u := by
    have ht := small_tangent_bounds (m := (m : ℝ)) hn' hc (hl0.trans hu.1) (hu.2.trans hrn)
    exact ht.1.trans ht.2
  have hconv : ConvexOn ℝ (Set.Icc (l : ℝ) (r : ℝ)) G :=
    cell_convexOn n k hn (c := (c : ℝ)) (m := (m : ℝ)) hc hT
  let s := (c : ℝ) * (n - x ^ 2 / n)
  have hs : 0 ≤ s ∧ s ≤ T x := small_tangent_bounds (m := (m : ℝ)) hn' hc hx0 hxn.le
  change vertexExp (smooth s) k (x - k) ≤ beta n
  calc
    vertexExp (smooth s) k (x - k) ≤ G x := by
      rw [vertexExp_smooth]
      dsimp only [G]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (smooth_mono hs.1 hs.2 _) (by positivity)
    _ ≤ beta n := small_interval_bound hconv hlx hxr (hend l hends.1) (hend r hends.2)

theorem small_check_8 :
    (smallCertOKBelow 8 (5243 / 10000) && decide (((8 : ℕ) : ℚ) ≤ 2 * betaQ 8 ^ 2)) = true := by
  decide +kernel

theorem smallSmoothCertBelow_8 : SmallSmoothCertBelow 8 ((5243 / 10000 : ℚ) : ℝ) := by
  have h := small_check_8
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact smallSmoothCertBelow_of_check (by norm_num) h.1

theorem small_meanNorm_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → V3) :
    meanNorm n (fun j => v (σ j)) = meanNorm n v := by
  classical
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) := Equiv.arrowCongr σ (Equiv.refl _)
  have he (x : Fin n → Fin 2) (y : Fin n) : e x (σ y) = x y := by
    simp [e, Equiv.arrowCongr_apply]
  have hs (x : Fin n → Fin 2) : (∑ y, sgn (e x y) • v y) = ∑ y, sgn (x y) • v (σ y) := by
    rw [← Equiv.sum_comp σ (fun y => sgn (e x y) • v y)]
    simp only [he]
  unfold meanNorm
  congr 1
  calc (∑ x : Fin n → Fin 2, Real.sqrt ((∑ y, sgn (x y) • v (σ y)) ⬝ᵥ (∑ y, sgn (x y) • v (σ y))))
      = ∑ x : Fin n → Fin 2,
          Real.sqrt ((∑ y, sgn (e x y) • v y) ⬝ᵥ (∑ y, sgn (e x y) • v y)) := by
        simp only [hs]
    _ = _ := e.sum_comp (fun x => Real.sqrt ((∑ y, sgn (x y) • v y) ⬝ᵥ (∑ y, sgn (x y) • v y)))

private lemma small_sgn_swap : ∀ b : Fin 2, sgn (Equiv.swap 0 1 b) = -sgn b := by
  rw [Fin.forall_fin_two]
  constructor <;> simp [sgn]

theorem small_meanNorm_flip {n : ℕ} (p : Fin n → Bool) (v : Fin n → V3) :
    meanNorm n (fun j => (if p j then (-1 : ℝ) else 1) • v j) = meanNorm n v := by
  classical
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    Equiv.piCongrRight (fun j => if p j then Equiv.swap (0 : Fin 2) 1 else Equiv.refl (Fin 2))
  have hterm (x : Fin n → Fin 2) (y : Fin n) :
      sgn (e x y) • v y = sgn (x y) • ((if p y then (-1 : ℝ) else 1) • v y) := by
    cases hp : p y
    · simp [e, hp]
    · simp [e, hp, small_sgn_swap]
  have hs (x : Fin n → Fin 2) : (∑ y, sgn (e x y) • v y) =
      ∑ y, sgn (x y) • ((if p y then (-1 : ℝ) else 1) • v y) :=
    Finset.sum_congr rfl fun y _ => hterm x y
  unfold meanNorm
  congr 1
  calc (∑ x : Fin n → Fin 2, Real.sqrt
          ((∑ y, sgn (x y) • ((if p y then (-1 : ℝ) else 1) • v y)) ⬝ᵥ
            (∑ y, sgn (x y) • ((if p y then (-1 : ℝ) else 1) • v y))))
      = ∑ x : Fin n → Fin 2,
          Real.sqrt ((∑ y, sgn (e x y) • v y) ⬝ᵥ (∑ y, sgn (e x y) • v y)) := by
        simp only [hs]
    _ = _ := e.sum_comp (fun x => Real.sqrt ((∑ y, sgn (x y) • v y) ⬝ᵥ (∑ y, sgn (x y) • v y)))

/-- `EllipsoidBound n` from the case of nonnegative, nondecreasing `a`. -/
theorem small_reduce {n : ℕ}
    (H : ∀ q : ℝ, 1 / 2 ≤ q → q ≤ 1 → ∀ (a : Fin n → ℝ) (t : Fin n → Fin 2 → ℝ),
      (∀ j, a j ^ 2 + t j ⬝ᵥ t j ≤ 1) → (∀ j, 0 ≤ a j) → Monotone a →
        meanNorm n (ellVec q a t) ≤ beta n) :
    EllipsoidBound n := by
  classical
  intro q hq hq1 a t hat
  let p : Fin n → Bool := fun j => decide (a j < 0)
  let ε : Fin n → ℝ := fun j => if p j then (-1 : ℝ) else 1
  let b : Fin n → ℝ := fun j => |a j|
  let t' : Fin n → Fin 2 → ℝ := fun j => ε j • t j
  have hvec (j : Fin n) : ellVec q b t' j = ε j • ellVec q a t j := by
    funext i
    by_cases h : a j < 0
    · have hp : p j = true := by simp [p, h]
      fin_cases i <;> simp [ellVec, b, t', ε, hp, abs_of_neg h]
    · have hp : p j = false := by simp [p, h]
      fin_cases i <;> simp [ellVec, b, t', ε, hp, abs_of_nonneg (le_of_not_gt h)]
  have hdot (j : Fin n) : t' j ⬝ᵥ t' j = t j ⬝ᵥ t j := by
    by_cases h : a j < 0
    · have hp : p j = true := by simp [p, h]
      simp [t', ε, hp]
    · have hp : p j = false := by simp [p, h]
      simp [t', ε, hp]
  let σ := Tuple.sort b
  have hmono : Monotone (b ∘ σ) := Tuple.monotone_sort b
  have key := H q hq hq1 (b ∘ σ) (fun j => t' (σ j))
    (fun j => by
      have h1 := hat (σ j)
      simp only [Function.comp, hdot, b, sq_abs]
      exact h1)
    (fun j => abs_nonneg _) hmono
  have e1 : meanNorm n (ellVec q (b ∘ σ) (fun j => t' (σ j))) = meanNorm n (ellVec q b t') :=
    small_meanNorm_perm σ (ellVec q b t')
  have e2 : meanNorm n (ellVec q b t') = meanNorm n (ellVec q a t) := by
    have hv : ellVec q b t' = fun j => (if p j then (-1 : ℝ) else 1) • ellVec q a t j :=
      funext hvec
    rw [hv]
    exact small_meanNorm_flip p (ellVec q a t)
  rw [← e2, ← e1]
  exact key

/-- Pointwise tangent bounds on the tie shell: at `λ = h` on ties, at `|A| ≥ 2 − h` off ties. -/
lemma small_tie_point {S A Y h u : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hu : 0 ≤ u) (hY : 0 ≤ Y)
    (hS : S = 0 ∨ 2 ≤ |S|) (hAS : |A - S| ≤ h) :
    Real.sqrt (A ^ 2 + u * Y) ≤
      if S = 0 then (A ^ 2 + u * Y) / (2 * h) + h / 2 else |A| + u * Y / (2 * (2 - h)) := by
  have hz : 0 ≤ A ^ 2 + u * Y := add_nonneg (sq_nonneg _) (mul_nonneg hu hY)
  have hr := Real.sq_sqrt hz
  split_ifs with h0
  · have key : 2 * h * Real.sqrt (A ^ 2 + u * Y) ≤ (A ^ 2 + u * Y) + h ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (A ^ 2 + u * Y) - h)]
    have e : (A ^ 2 + u * Y) / (2 * h) + h / 2 = ((A ^ 2 + u * Y) + h ^ 2) / (2 * h) := by
      field_simp <;> ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  · have h2 : 2 ≤ |S| := hS.resolve_left h0
    have hA : 2 - h ≤ |A| := by
      have h3 := abs_sub_abs_le_abs_sub S A
      rw [abs_sub_comm] at hAS
      linarith
    have hd : 0 < 2 - h := by linarith
    have hw0 : 0 ≤ u * Y / (2 * (2 - h)) := by positivity
    have hw2 : u * Y / (2 * (2 - h)) * (2 * (2 - h)) = u * Y :=
      div_mul_cancel₀ _ (by positivity)
    have hkey : u * Y ≤ 2 * |A| * (u * Y / (2 * (2 - h))) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hw0]
    calc Real.sqrt (A ^ 2 + u * Y) ≤ Real.sqrt ((|A| + u * Y / (2 * (2 - h))) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [sq_abs A, sq_nonneg (u * Y / (2 * (2 - h)))]
      _ = |A| + u * Y / (2 * (2 - h)) := Real.sqrt_sq (by positivity)

private lemma smc_sum_sq_le {ι : Type*} [Fintype ι] (f : ι → ℝ) :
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

private noncomputable def sAvg {n : ℕ} (f : (Fin n → Fin 2) → ℝ) : ℝ :=
  (1 / 2 ^ n) * ∑ x, f x

private noncomputable def sA {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Fin 2) : ℝ :=
  ∑ j, sgn (x j) * a j

private noncomputable def sY {n : ℕ} (t : Fin n → Fin 2 → ℝ) (x : Fin n → Fin 2) : ℝ :=
  sA (fun j => t j 0) x ^ 2 + sA (fun j => t j 1) x ^ 2

private lemma sAvg_mono {n : ℕ} {f g : (Fin n → Fin 2) → ℝ} (h : ∀ x, f x ≤ g x) :
    sAvg f ≤ sAvg g := by
  unfold sAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

private lemma sAvg_add {n : ℕ} (f g : (Fin n → Fin 2) → ℝ) :
    sAvg (fun x => f x + g x) = sAvg f + sAvg g := by
  simp only [sAvg, Finset.sum_add_distrib, mul_add]

private lemma sAvg_scale {n : ℕ} (r : ℝ) (f : (Fin n → Fin 2) → ℝ) :
    sAvg (fun x => r * f x) = r * sAvg f := by
  simp only [sAvg, ← Finset.mul_sum] <;> ring

private lemma smc_coord_bound {v b d : ℝ} (h : v ^ 2 + (b ^ 2 + d ^ 2) ≤ 1) :
    |v| ≤ 1 ∧ v ^ 2 ≤ |v| := by
  have hv : |v| ^ 2 ≤ 1 := by
    rw [sq_abs]
    nlinarith only [h, sq_nonneg b, sq_nonneg d]
  have hv1 : |v| ≤ 1 := by
    simpa only [Real.sqrt_sq (abs_nonneg v), Real.sqrt_one] using Real.sqrt_le_sqrt hv
  refine ⟨hv1, ?_⟩
  simpa only [← pow_two, sq_abs, mul_one] using mul_le_mul_of_nonneg_left hv1 (abs_nonneg v)

private lemma smc_Y_le {n : ℕ} (a : Fin n → ℝ) (t : Fin n → Fin 2 → ℝ)
    (h : ∀ j, a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2) ≤ 1) :
    sAvg (sY t) ≤ (n : ℝ) - ∑ j, a j ^ 2 := by
  have hs : (∑ j, (a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2))) ≤ ∑ _j : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => h j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  have he (b : Fin n → ℝ) : sAvg (fun x => sA b x ^ 2) = ∑ j, b j ^ 2 :=
    signMean_sq b
  unfold sY
  simp only [sAvg_add, he]
  linarith

private lemma smc_jensen_region {n : ℕ} (A Y : (Fin n → Fin 2) → ℝ) {q W B : ℝ}
    (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hB : 0 ≤ B) (hN : (n : ℝ) ≤ 2 * B ^ 2)
    (hW : W ≤ n) (hs : W ≤ B ^ 2 ∨ q * n ≤ B ^ 2)
    (hA : sAvg (fun x => A x ^ 2) = W) (hY : ∀ x, 0 ≤ Y x)
    (hE : sAvg Y ≤ (n : ℝ) - W) :
    sAvg (fun x => Real.sqrt (q * A x ^ 2 + (1 - q) * Y x)) ≤ B := by
  have hq0 : 0 ≤ q := by linarith
  have hk : 0 ≤ 2 * q - 1 := by linarith
  have hv : (1 - q) * n + (2 * q - 1) * W ≤ B ^ 2 := by
    rcases hs with h | h
    · nlinarith only [mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr hq1),
        mul_le_mul_of_nonneg_left h hk]
    · nlinarith only [h, mul_le_mul_of_nonneg_left hW hk]
  calc
    _ ≤ Real.sqrt (sAvg (fun x => q * A x ^ 2 + (1 - q) * Y x)) :=
      mean_sqrt_le (fun x => q * A x ^ 2 + (1 - q) * Y x) fun x =>
        add_nonneg (mul_nonneg hq0 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hq1) (hY x))
    _ ≤ Real.sqrt (B ^ 2) := by
      apply Real.sqrt_le_sqrt
      simp only [sAvg_add, sAvg_scale, hA]
      nlinarith only [hv, mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hq1)]
    _ = B := Real.sqrt_sq hB

private lemma smc_ones (n : ℕ) (φ : ℝ → ℝ) :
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

private lemma smc_abs_endpoint {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (hℓ : (∑ j, |a j|) = (n : ℝ)) : signMean (fun z : ℝ => |z|) a ≤ beta n := by
  have habs : ConvexOn ℝ Set.univ (fun z : ℝ => |z|) := by
    have he : smooth 0 = (fun z : ℝ => |z|) := funext smooth_zero
    rw [← he]
    exact convexOn_smooth le_rfl
  have hb : signExp (fun z : ℝ => |z|) n = beta n := by
    simpa only [signMean, beta, mul_one] using (smc_ones n (fun z => |z|)).symm
  simpa [hℓ, vertexExp_zero, hb] using signMean_le_vertexExp habs a ha

private lemma smc_endpoint {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (Y : (Fin n → Fin 2) → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : ∀ j, |a j| ≤ 1) (hℓ : (∑ j, |a j|) = (n : ℝ))
    (hY : ∀ x, 0 ≤ Y x) (hE : sAvg Y ≤ 0) :
    sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * Y x)) ≤ beta n := by
  classical
  have hs : ∑ x, Y x ≤ 0 := by
    by_contra! hp
    exact (not_lt_of_ge hE) (mul_pos (by positivity : 0 < (1 : ℝ) / 2 ^ n) hp)
  have hz (x : Fin n → Fin 2) : Y x = 0 :=
    le_antisymm ((Finset.single_le_sum (fun i _ => hY i) (Finset.mem_univ x)).trans hs) (hY x)
  have hr : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq1
  calc
    _ = sAvg (fun x => Real.sqrt q * |sA a x|) := by
      simp only [hz, mul_zero, add_zero, Real.sqrt_mul hq0, Real.sqrt_sq_eq_abs]
    _ = Real.sqrt q * signMean (fun z : ℝ => |z|) a := sAvg_scale _ _
    _ ≤ Real.sqrt q * beta n :=
      mul_le_mul_of_nonneg_left (smc_abs_endpoint a ha hℓ) (Real.sqrt_nonneg _)
    _ ≤ beta n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (beta_pos hn).le

private lemma smc_smoothed_mean {n : ℕ} (A Y : (Fin n → Fin 2) → ℝ) {q u τ : ℝ}
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hqu : q * u = 1 - q) (hτ : 0 < τ) (hY : ∀ x, 0 ≤ Y x) :
    sAvg (fun x => Real.sqrt (q * A x ^ 2 + (1 - q) * Y x)) ≤
      Real.sqrt q * (sAvg (fun x => smooth τ (A x)) + (u / (2 * τ)) * sAvg Y) := by
  calc
    _ ≤ sAvg (fun x => Real.sqrt q * (smooth τ (A x) + (u / (2 * τ)) * Y x)) := by
      apply sAvg_mono
      intro x
      have hf : q * A x ^ 2 + (1 - q) * Y x = q * (A x ^ 2 + u * Y x) := by
        rw [← hqu]
        ring
      rw [hf, Real.sqrt_mul hq]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc
        _ ≤ smooth τ (A x) + u * Y x / (2 * τ) := sqrt_le_smooth hτ (mul_nonneg hu (hY x)) _
        _ = _ := by ring
    _ = _ := by simp only [sAvg_scale, sAvg_add]

private lemma smc_budget {N ℓ W E c u : ℝ} (hN : 0 < N) (hc : 0 < c) (hu : 0 ≤ u)
    (hd : 0 < N - ℓ ^ 2 / N) (hW : ℓ ^ 2 ≤ N * W) (hE : E ≤ N - W) :
    u / (2 * (c * (N - ℓ ^ 2 / N))) * E ≤ u / (2 * c) := by
  let D := N - ℓ ^ 2 / N
  have hD : 0 < D := hd
  have hs : ℓ ^ 2 / N ≤ W := (div_le_iff₀ hN).2 (by linarith only [hW])
  have he : E ≤ D := by dsimp [D]; linarith only [hE, hs]
  calc
    _ ≤ u / (2 * (c * D)) * D := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp [hc.ne', hD.ne'] <;> ring

private lemma smc_finish {B N q c : ℝ} (hB : 0 < B) (hN : B ^ 2 ≤ N)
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

private lemma smc_interior {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (Y : (Fin n → Fin 2) → ℝ)
    {q c ℓ W : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hC : SmallSmoothCertBelow n c)
    (ha : ∀ j, |a j| ≤ 1) (hℓ : (∑ j, |a j|) = ℓ) (hℓ0 : 0 ≤ ℓ)
    (hlo : beta n ^ 2 < ℓ) (hhi1 : ℓ < (n : ℝ) - 1) (hbq : beta n ^ 2 ≤ q * n)
    (hCS : ℓ ^ 2 ≤ n * W) (hY : ∀ x, 0 ≤ Y x) (hE : sAvg Y ≤ (n : ℝ) - W) :
    sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * Y x)) ≤ beta n := by
  have hhi : ℓ < n := by linarith only [hhi1]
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
  have hs : sAvg (fun x => smooth τ (sA a x)) ≤ beta n := hv.trans (hC.2 ℓ hlo hhi1)
  have he : u / (2 * τ) * sAvg Y ≤ u / (2 * c) := smc_budget hN hc hu hd hCS hE
  calc
    _ ≤ Real.sqrt q * (sAvg (fun x => smooth τ (sA a x)) + u / (2 * τ) * sAvg Y) :=
      smc_smoothed_mean (sA a) Y hq.le hu hqu hτ hY
    _ ≤ Real.sqrt q * (beta n + u / (2 * c)) :=
      mul_le_mul_of_nonneg_left (add_le_add hs he) (Real.sqrt_nonneg _)
    _ ≤ beta n := smc_finish hB (beta_sq_le n) hq hq1 hbq hC.1


private lemma small_sum_cons {n : ℕ} (f : (Fin (n + 1) → Fin 2) → ℝ) :
    ∑ x, f x = ∑ x : Fin n → Fin 2, (f (Fin.cons 0 x) + f (Fin.cons 1 x)) := by
  classical
  let e : (Fin 2 × (Fin n → Fin 2)) ≃ (Fin (n + 1) → Fin 2) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, fun j => x j.succ)
      left_inv := by
        rintro ⟨c, x⟩
        simp
      right_inv := by
        intro x
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  calc ∑ x, f x = ∑ p : Fin 2 × (Fin n → Fin 2), f (e p) := (e.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      rfl

private lemma small_sum_zero (f : (Fin 0 → Fin 2) → ℝ) :
    ∑ x, f x = f (fun i => i.elim0) := by
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

private lemma small_sgn0 : sgn 0 = 1 := by simp [sgn]
private lemma small_sgn1 : sgn 1 = -1 := by simp [sgn, show (1 : Fin 2) ≠ 0 by decide]

/-- The tie indicator of `S = Σ_j s_j`. -/
private noncomputable def smallI {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  if ∑ j, sgn (x j) = 0 then 1 else 0

/-- The sign of a real number. -/
private noncomputable def smallSg (z : ℝ) : ℝ := if 0 < z then 1 else if z < 0 then -1 else 0

set_option maxHeartbeats 4000000 in
private lemma small_id_tie8 (b : Fin 8 → ℝ) :
    ∑ x : Fin 8 → Fin 2, smallI x * (∑ j, sgn (x j) * b j) ^ 2 =
      10 * (8 * ∑ j, b j ^ 2 - (∑ j, b j) ^ 2) := by
  simp only [smallI, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
private lemma small_id_count8 : ∑ x : Fin 8 → Fin 2, smallI x = 70 := by
  simp only [smallI, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num

set_option maxHeartbeats 4000000 in
private lemma small_id_sign8 (b : Fin 8 → ℝ) :
    ∑ x : Fin 8 → Fin 2, smallSg (∑ j, sgn (x j)) * (∑ j, sgn (x j) * b j) = 70 * ∑ j, b j := by
  simp only [smallSg, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num
  ring

private lemma small_parity8 (x : Fin 8 → Fin 2) :
    (∑ j, sgn (x j)) = 0 ∨ 2 ≤ |∑ j, sgn (x j)| := by
  have hsg : ∀ b : Fin 2, sgn b = 1 - 2 * ((b : ℕ) : ℝ) := by
    rw [Fin.forall_fin_two]
    constructor <;> norm_num [sgn]
  have hS : (∑ j, sgn (x j)) = 8 - 2 * ((∑ j, ((x j : ℕ)) : ℕ) : ℝ) := by
    simp only [hsg, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum]
    simp
  rw [hS]
  generalize (∑ j, ((x j : ℕ)) : ℕ) = K
  rcases (show K ≤ 3 ∨ K = 4 ∨ 5 ≤ K by omega) with h | h | h
  · right
    have h' : (K : ℝ) ≤ 3 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · left
    rw [h]
    norm_num
  · right
    have h' : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma small_dev {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Fin 2) (ha0 : ∀ j, 0 ≤ a j)
    (ha1 : ∀ j, a j ≤ 1) :
    |sA a x - ∑ j, sgn (x j)| ≤ (n : ℝ) - ∑ j, |a j| := by
  have hsg1 (b : Fin 2) : |sgn b| = 1 := by
    unfold sgn
    split_ifs <;> simp
  have e : sA a x - ∑ j, sgn (x j) = ∑ j, sgn (x j) * (a j - 1) := by
    unfold sA
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have habs : ∀ j, |a j| = a j := fun j => abs_of_nonneg (ha0 j)
  rw [e]
  calc |∑ j, sgn (x j) * (a j - 1)| ≤ ∑ j, |sgn (x j) * (a j - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (1 - a j) := Finset.sum_congr rfl fun j _ => by
        rw [abs_mul, hsg1, one_mul, abs_of_nonpos (by linarith [ha1 j])]
        ring
    _ = (n : ℝ) - ∑ j, |a j| := by
        rw [Finset.sum_sub_distrib]
        simp [habs]

private lemma small_beta8 : beta 8 = 35 / 16 := by
  rw [beta, sum_abs_sgn 8 (by norm_num)]
  rw [show (8 - 1 : ℕ).choose ((8 - 1) / 2) = 35 by decide]
  norm_num

set_option maxHeartbeats 2000000 in
/-- The tie shell `7 ≤ ℓ < 8` for `n = 8`. -/
private lemma small_tie8 (a : Fin 8 → ℝ) (t : Fin 8 → Fin 2 → ℝ) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hlo : 7 ≤ ∑ j, |a j|) (hhi : ∑ j, |a j| < 8) (hbq : beta 8 ^ 2 ≤ q * 8)
    (hCS : (∑ j, |a j|) ^ 2 ≤ 8 * ∑ j, a j ^ 2)
    (hE : sAvg (sY t) ≤ (8 : ℝ) - ∑ j, a j ^ 2) :
    sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) ≤ beta 8 := by
  have habs : ∀ j, |a j| = a j := fun j => abs_of_nonneg (ha0 j)
  simp only [habs] at hlo hhi hCS
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = ∑ j, a j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, a j ^ 2 := ⟨_, rfl⟩
  rw [← hℓ] at hlo hhi hCS
  rw [← hW] at hCS hE
  obtain ⟨h, hh⟩ : ∃ h, h = 8 - ℓ := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hℓh : ℓ = 8 - h := by linarith
  -- `Σ (1 - a_j)² ≤ h²`
  have hG : W ≤ 8 - 2 * h + h ^ 2 := by
    have he : ∑ i, (1 - a i) = h := by
      rw [Finset.sum_sub_distrib, ← hℓ, hh]
      simp
    have hd : ∀ j, 1 - a j ≤ h := by
      intro j
      have hs : (1 - a j) ≤ ∑ i, (1 - a i) :=
        Finset.single_le_sum (f := fun i => 1 - a i) (fun i _ => by linarith [ha1 i])
          (Finset.mem_univ j)
      linarith
    have hsq : ∑ j, (1 - a j) ^ 2 ≤ ∑ j, h * (1 - a j) :=
      Finset.sum_le_sum fun j _ => by
        have h1 := hd j
        have h2 := ha1 j
        nlinarith
    have e1 : ∑ j, (1 - a j) ^ 2 = 8 - 2 * ℓ + W := by
      have hx : ∀ j, (1 - a j) ^ 2 = 1 - 2 * a j + a j ^ 2 := fun j => by ring
      simp only [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hℓ, ← hW]
      simp
    have e2 : ∑ j, h * (1 - a j) = h * h := by
      rw [← Finset.mul_sum, he]
    rw [e1, e2] at hsq
    nlinarith
  set u := (1 - q) / q with hu
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hq1) hq.le
  have hqu : q * u = 1 - q := by rw [hu]; field_simp
  let S : (Fin 8 → Fin 2) → ℝ := fun x => ∑ j, sgn (x j)
  let Bnd : (Fin 8 → Fin 2) → ℝ := fun x =>
    (1 / (2 * h)) * (smallI x * sA a x ^ 2) +
      ((u / (2 * h)) * (smallI x * sY t x) +
        ((h / 2) * smallI x +
          (smallSg (S x) * sA a x +
            ((u / (2 * (2 - h))) * sY t x + (-(u / (2 * (2 - h)))) * (smallI x * sY t x)))))
  have hY0 (x : Fin 8 → Fin 2) : 0 ≤ sY t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hI0 (x : Fin 8 → Fin 2) : 0 ≤ smallI x := by
    unfold smallI
    split_ifs <;> norm_num
  have hpt (x : Fin 8 → Fin 2) : Real.sqrt (sA a x ^ 2 + u * sY t x) ≤ Bnd x := by
    have hdev : |sA a x - S x| ≤ h := by
      have h1 := small_dev a x ha0 ha1
      simp only [habs, Nat.cast_ofNat] at h1
      rw [hh, hℓ]
      exact h1
    have hP := small_tie_point hh0 hh1 hu0 (hY0 x) (small_parity8 x) hdev
    by_cases h0 : S x = 0
    · have hI : smallI x = 1 := by
        simp only [smallI]
        rw [if_pos (show (∑ j, sgn (x j)) = 0 from h0)]
      have hs : smallSg (S x) = 0 := by simp [smallSg, h0]
      rw [if_pos h0] at hP
      simp only [Bnd, hI, hs]
      have e : (1 / (2 * h)) * (1 * sA a x ^ 2) + ((u / (2 * h)) * (1 * sY t x) + ((h / 2) * 1 +
          (0 * sA a x + ((u / (2 * (2 - h))) * sY t x + (-(u / (2 * (2 - h)))) * (1 * sY t x)))))
          = (sA a x ^ 2 + u * sY t x) / (2 * h) + h / 2 := by
        ring
      rw [e]
      exact hP
    · have hI : smallI x = 0 := by
        simp only [smallI]
        rw [if_neg (show ¬ (∑ j, sgn (x j)) = 0 from h0)]
      rw [if_neg h0] at hP
      have h2 : 2 ≤ |S x| := (small_parity8 x).resolve_left h0
      have hdv := abs_le.mp hdev
      have habsA : |sA a x| = smallSg (S x) * sA a x := by
        rcases le_or_gt 0 (S x) with hS | hS
        · have hS2 : 2 ≤ S x := by rwa [abs_of_nonneg hS] at h2
          have hpos : 0 < S x := by linarith
          have hA : 0 ≤ sA a x := by linarith [hdv.1]
          rw [abs_of_nonneg hA]
          simp [smallSg, hpos]
        · have hS2 : 2 ≤ -S x := by rwa [abs_of_neg hS] at h2
          have hnp : ¬ 0 < S x := by linarith
          have hA : sA a x ≤ 0 := by linarith [hdv.2]
          rw [abs_of_nonpos hA]
          simp [smallSg, hnp, hS]
      simp only [Bnd, hI]
      rw [habsA] at hP
      have e : (1 / (2 * h)) * (0 * sA a x ^ 2) + ((u / (2 * h)) * (0 * sY t x) + ((h / 2) * 0 +
          (smallSg (S x) * sA a x + ((u / (2 * (2 - h))) * sY t x +
            (-(u / (2 * (2 - h)))) * (0 * sY t x)))))
          = smallSg (S x) * sA a x + u * sY t x / (2 * (2 - h)) := by
        ring
      rw [e]
      exact hP
  -- the averages
  have hsq (b : Fin 8 → ℝ) : sAvg (fun x => sA b x ^ 2) = ∑ j, b j ^ 2 := signMean_sq b
  have hT : sAvg (sY t) = (∑ j, t j 0 ^ 2) + ∑ j, t j 1 ^ 2 := by
    unfold sY
    rw [sAvg_add, hsq, hsq]
  have hV : sAvg (fun x => smallI x * sA a x ^ 2) = (10 / 256) * (8 * W - ℓ ^ 2) := by
    have h1 := small_id_tie8 a
    unfold sAvg
    simp only [sA]
    rw [h1, ← hℓ, ← hW]
    ring
  have hN : sAvg (fun x : Fin 8 → Fin 2 => smallI x) = 70 / 256 := by
    unfold sAvg
    rw [small_id_count8]
    norm_num
  have hSg : sAvg (fun x => smallSg (S x) * sA a x) = (70 / 256) * ℓ := by
    have h1 := small_id_sign8 a
    unfold sAvg
    simp only [sA, S]
    rw [h1, ← hℓ]
    ring
  have hZ : sAvg (fun x => smallI x * sY t x) = (10 / 256) *
      ((8 * ∑ j, t j 0 ^ 2 - (∑ j, t j 0) ^ 2) + (8 * ∑ j, t j 1 ^ 2 - (∑ j, t j 1) ^ 2)) := by
    have h0 := small_id_tie8 (fun j => t j 0)
    have h1 := small_id_tie8 (fun j => t j 1)
    try simp only at h0 h1
    unfold sAvg
    simp only [sY, sA, mul_add, Finset.sum_add_distrib]
    rw [h0, h1]
    ring
  have hZ0 : 0 ≤ sAvg (fun x => smallI x * sY t x) := by
    unfold sAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => mul_nonneg (hI0 x) (hY0 x))
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = sAvg (fun x => smallI x * sY t x) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = sAvg (sY t) := ⟨_, rfl⟩
  have hZle : Z ≤ (5 / 16) * T := by
    rw [hZd, hZ, hTd, hT]
    linarith [sq_nonneg (∑ j, t j 0), sq_nonneg (∑ j, t j 1)]
  have hZ0' : 0 ≤ Z := hZd ▸ hZ0
  have hT8 : T ≤ 2 * h - h ^ 2 / 8 := by
    rw [hTd]
    rw [hℓh] at hCS
    linear_combination hE + (1 / 8) * hCS
  have hexp : sAvg Bnd = (1 / (2 * h)) * ((10 / 256) * (8 * W - ℓ ^ 2)) + ((u / (2 * h)) * Z +
      ((h / 2) * (70 / 256) + ((70 / 256) * ℓ + ((u / (2 * (2 - h))) * T +
        (-(u / (2 * (2 - h)))) * Z)))) := by
    simp only [Bnd, sAvg_add, sAvg_scale]
    rw [hV, hN, hSg, ← hZd, ← hTd]
  have hpart1 : (1 / (2 * h)) * ((10 / 256) * (8 * W - ℓ ^ 2)) ≤ (35 / 256) * h := by
    have hw : 8 * W - ℓ ^ 2 ≤ 7 * h ^ 2 := by
      rw [hℓh]
      linear_combination 8 * hG
    rw [one_div, inv_mul_le_iff₀ (mul_pos two_pos hh0)]
    linear_combination (10 / 256) * hw
  have hbr : Z / (2 * h) + (T - Z) / (2 * (2 - h)) ≤ 15 / 16 := by
    have hd : 0 < 2 - h := by linarith
    rw [div_add_div _ _ (mul_pos two_pos hh0).ne' (mul_pos two_pos hd).ne',
      div_le_iff₀ (mul_pos (mul_pos two_pos hh0) (mul_pos two_pos hd))]
    have h1 : Z * (1 - h) ≤ (5 / 16) * T * (1 - h) :=
      mul_le_mul_of_nonneg_right hZle (by linarith)
    have h2 : T * (5 + 3 * h) ≤ (2 * h - h ^ 2 / 8) * (5 + 3 * h) :=
      mul_le_mul_of_nonneg_right hT8 (by linarith)
    have h4 : 0 ≤ h * ((h - 1) * (h - 160 / 3)) :=
      mul_nonneg hh0.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    first
    | linear_combination 4 * h1 + (1 / 4) * h2 + (3 / 32) * h4
    | linarith [h1, h2, h4]
  have hpart2 : (u / (2 * h)) * Z + ((u / (2 * (2 - h))) * T + (-(u / (2 * (2 - h)))) * Z) ≤
      (15 / 16) * u := by
    have e : (u / (2 * h)) * Z + ((u / (2 * (2 - h))) * T + (-(u / (2 * (2 - h)))) * Z) =
        u * (Z / (2 * h) + (T - Z) / (2 * (2 - h))) := by
      ring
    rw [e]
    have hm := mul_le_mul_of_nonneg_left hbr hu0
    linarith
  have hB : sAvg Bnd ≤ beta 8 + u / (2 * (8 / 15)) := by
    rw [hexp, small_beta8]
    have e : u / (2 * (8 / 15 : ℝ)) = (15 / 16) * u := by ring
    rw [e]
    linarith [hpart1, hpart2, hℓh]
  have hb8 := small_beta8
  have hc : (beta 8 + Real.sqrt 8) / (2 * beta 8 ^ 2) ≤ 8 / 15 := by
    have hs : Real.sqrt 8 ≤ 35 / 12 := by
      have h1 := Real.sqrt_le_sqrt (show (8 : ℝ) ≤ (35 / 12) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 35 / 12)] at h1
    rw [hb8, div_le_iff₀ (by norm_num)]
    linarith
  calc sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x))
      = sAvg (fun x => Real.sqrt q * Real.sqrt (sA a x ^ 2 + u * sY t x)) := by
        congr 1
        funext x
        rw [show q * sA a x ^ 2 + (1 - q) * sY t x = q * (sA a x ^ 2 + u * sY t x) by
          rw [mul_add, ← mul_assoc, hqu], Real.sqrt_mul hq.le]
    _ = Real.sqrt q * sAvg (fun x => Real.sqrt (sA a x ^ 2 + u * sY t x)) := sAvg_scale _ _
    _ ≤ Real.sqrt q * sAvg Bnd :=
        mul_le_mul_of_nonneg_left (sAvg_mono hpt) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt q * (beta 8 + u / (2 * (8 / 15))) :=
        mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
    _ ≤ beta 8 := by
      rw [hb8] at hbq hc ⊢
      have hfin := smc_finish (B := (35 / 16 : ℝ)) (N := 8) (q := q) (c := 8 / 15)
        (by norm_num) (by norm_num) hq hq1 hbq hc
      rw [hu]
      exact hfin

private theorem small_main {n : ℕ} (hn : 0 < n) (hb : (n : ℝ) ≤ 2 * beta n ^ 2) {c : ℝ}
    (hC : SmallSmoothCertBelow n c)
    (htie : ∀ (q : ℝ) (a : Fin n → ℝ) (t : Fin n → Fin 2 → ℝ), 0 < q → q ≤ 1 →
      (∀ j, 0 ≤ a j) → (∀ j, a j ≤ 1) → (n : ℝ) - 1 ≤ ∑ j, |a j| → ∑ j, |a j| < n →
      beta n ^ 2 ≤ q * n → (∑ j, |a j|) ^ 2 ≤ n * ∑ j, a j ^ 2 →
      sAvg (sY t) ≤ (n : ℝ) - ∑ j, a j ^ 2 →
      sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) ≤ beta n) :
    EllipsoidBound n := by
  classical
  apply small_reduce
  intro q hq hq1 a t hat ha0 _hmono
  let ℓ := ∑ j, |a j|
  let W := ∑ j, a j ^ 2
  have hqpos : 0 < q := by linarith
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have ht (j : Fin n) : a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2) ≤ 1 := by
    simpa only [dotProduct, Fin.sum_univ_two, pow_two] using hat j
  have ha (j : Fin n) : |a j| ≤ 1 := (smc_coord_bound (ht j)).1
  have hW : W ≤ ℓ := Finset.sum_le_sum fun j _ => (smc_coord_bound (ht j)).2
  have hℓn : ℓ ≤ n := by
    have h : (∑ j, |a j|) ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => ha j
    simpa [ℓ] using h
  have hCS : ℓ ^ 2 ≤ n * W := by
    have h := smc_sum_sq_le (fun j => |a j|)
    simpa [ℓ, W, sq_abs] using h
  have hY (x : Fin n → Fin 2) : 0 ≤ sY t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE : sAvg (sY t) ≤ (n : ℝ) - W := smc_Y_le a t ht
  have hm : meanNorm n (ellVec q a t) =
      sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) := by
    simp only [meanNorm, sAvg, sY, sA, ellVec_sum_sq hqpos.le hq1]
  rw [hm]
  by_cases hs : ℓ ≤ beta n ^ 2 ∨ q * n ≤ beta n ^ 2
  · exact smc_jensen_region (sA a) (sY t) hq hq1 (beta_pos hn).le hb (hW.trans hℓn)
      (hs.elim (fun h => Or.inl (hW.trans h)) Or.inr) (signMean_sq a) hY hE
  by_cases he : ℓ = n
  · have hNW : (n : ℝ) ≤ W := by
      by_contra! h
      rw [he] at hCS
      nlinarith only [hCS, mul_lt_mul_of_pos_left h hN]
    exact smc_endpoint hn a (sY t) hqpos.le hq1 ha he hY (by linarith only [hE, hNW])
  have hlo : beta n ^ 2 < ℓ := lt_of_not_ge (fun h => hs (Or.inl h))
  have hbq : beta n ^ 2 < q * n := lt_of_not_ge (fun h => hs (Or.inr h))
  by_cases hl : ℓ < (n : ℝ) - 1
  · exact smc_interior hn a (sY t) hqpos hq1 hC ha rfl
      (Finset.sum_nonneg fun j _ => abs_nonneg (a j)) hlo hl hbq.le hCS hY hE
  · exact htie q a t hqpos hq1 ha0 (fun j => (le_abs_self _).trans (ha j)) (le_of_not_gt hl)
      (lt_of_le_of_ne hℓn he) hbq.le hCS hE

theorem ellipsoidBound_8 : EllipsoidBound 8 := by
  have hb : ((8 : ℕ) : ℝ) ≤ 2 * beta 8 ^ 2 := by
    rw [small_beta8]
    norm_num
  refine small_main (by norm_num) hb smallSmoothCertBelow_8 ?_
  intro q a t hq hq1 ha0 ha1 hlo hhi hbq hCS hE
  simp only [Nat.cast_ofNat] at hlo hhi hbq hCS hE
  exact small_tie8 a t hq hq1 ha0 ha1 (by linarith) hhi hbq hCS hE

/-! ## The sizes n = 4 and n = 6

Smoothing fails for these sizes. Below the tie shell (`ℓ ≤ n − 1`) the square root is bounded by
its tangent at `m²`, where `m = |s₁ + ⋯ + s_{n−1}|` leaves out the smallest coordinate; the average
is then a quadratic form, bounded on the sorted polytope by two degree-two certificates (`F1` at
`q = 1`, `F3` at `q = q_U`) and by Jensen for `q < q_U`. On the tie shell `n − 1 < ℓ < n` the
tangent bounds of `small_tie_point` are averaged with their exact constants. -/

/-- The tangent of the square root at `m²`, written with the weight `w = 1/m`. -/
private lemma small_cs_point {Z w m : ℝ} (hZ : 0 ≤ Z) (hm : 0 < m) (hw : w * m = 1) :
    Real.sqrt Z ≤ (1 / 2) * (w * Z) + (1 / 2) * m := by
  have hr := Real.sq_sqrt hZ
  have hw0 : 0 < w := by
    have e : w = 1 / m := eq_div_of_mul_eq hm.ne' hw
    rw [e]
    exact one_div_pos.mpr hm
  have e : w * Z + m - 2 * Real.sqrt Z = w * (Real.sqrt Z - m) ^ 2 := by
    linear_combination (-w) * hr + (2 * Real.sqrt Z - m) * hw
  have h0 : 0 ≤ w * (Real.sqrt Z - m) ^ 2 := mul_nonneg hw0.le (sq_nonneg _)
  linarith

/-- `m` as a function of the value of `s₁ + ⋯ + s_{n−1}`, an odd integer of absolute value at
most 5. -/
private noncomputable def smallCm (z : ℝ) : ℝ :=
  if z = 5 then 5 else if z = -5 then 5 else if z = 3 then 3 else if z = -3 then 3 else 1

/-- The weight `1/m`. -/
private noncomputable def smallCw (z : ℝ) : ℝ :=
  if z = 5 then 1 / 5 else if z = -5 then 1 / 5 else if z = 3 then 1 / 3 else
    if z = -3 then 1 / 3 else 1

private lemma smallCm_pos (z : ℝ) : 0 < smallCm z := by
  unfold smallCm
  split_ifs <;> norm_num

private lemma smallCw_mul (z : ℝ) : smallCw z * smallCm z = 1 := by
  unfold smallCw smallCm
  split_ifs <;> norm_num

/-- Jensen with the second moment bound given directly. -/
private lemma smc_jensen_direct {n : ℕ} (A Y : (Fin n → Fin 2) → ℝ) {q W B : ℝ}
    (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hB : 0 ≤ B)
    (hv : (1 - q) * n + (2 * q - 1) * W ≤ B ^ 2)
    (hA : sAvg (fun x => A x ^ 2) = W) (hY : ∀ x, 0 ≤ Y x)
    (hE : sAvg Y ≤ (n : ℝ) - W) :
    sAvg (fun x => Real.sqrt (q * A x ^ 2 + (1 - q) * Y x)) ≤ B := by
  have hq0 : 0 ≤ q := by linarith
  calc
    _ ≤ Real.sqrt (sAvg (fun x => q * A x ^ 2 + (1 - q) * Y x)) :=
      mean_sqrt_le (fun x => q * A x ^ 2 + (1 - q) * Y x) fun x =>
        add_nonneg (mul_nonneg hq0 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hq1) (hY x))
    _ ≤ Real.sqrt (B ^ 2) := by
      apply Real.sqrt_le_sqrt
      simp only [sAvg_add, sAvg_scale, hA]
      nlinarith only [hv, mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hq1)]
    _ = B := Real.sqrt_sq hB

/-- The quadratic form is affine in `q`: `F1` at `q = 1` and `F3` at `q = q_U` give `q ≥ q_U`;
`F1` and `H ≤ β` give every `q`. -/
private lemma small_cs_combine {q qU P H Pt β : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqU1 : qU < 1)
    (F1 : P ≤ β) (F3 : qU * P + (1 - qU) * H ≤ β) (hPt : Pt ≤ H) (hcase : qU ≤ q ∨ H ≤ β) :
    q * P + (1 - q) * Pt ≤ β := by
  have h1 : (1 - q) * Pt ≤ (1 - q) * H := mul_le_mul_of_nonneg_left hPt (sub_nonneg.mpr hq1)
  rcases hcase with hc | hc
  · have h2 : (q - qU) * P ≤ (q - qU) * β := mul_le_mul_of_nonneg_left F1 (sub_nonneg.mpr hc)
    have h3 : (1 - q) * (qU * P + (1 - qU) * H) ≤ (1 - q) * β :=
      mul_le_mul_of_nonneg_left F3 (sub_nonneg.mpr hq1)
    have h4 : (1 - qU) * (q * P + (1 - q) * H) ≤ (1 - qU) * β := by
      linear_combination h2 + h3
    have h5 : q * P + (1 - q) * H ≤ β := le_of_mul_le_mul_left h4 (sub_pos.mpr hqU1)
    linarith
  · have h2 : q * P ≤ q * β := mul_le_mul_of_nonneg_left F1 hq0
    have h3 : (1 - q) * H ≤ (1 - q) * β := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq1)
    linear_combination h1 + h2 + h3

set_option maxHeartbeats 1000000 in
/-- The arithmetic of the tie shell `h = n − ℓ ∈ (0, 1]`: with `r = 1/(2h)`, `s = 1/(2(2 − h))`,
`G' = n − 2h + h² − W ≥ 0` and `L = αr + (1 − α)s`, the averaged tangent bounds equal
`β + G'(uL − αr) + u(α + (1 − 2α)h/2 − g) + g u` minus two nonnegative terms; `G'` is at most
`(n − 1)h²/n`, and `hfin` is the resulting inequality at that endpoint, cleared of denominators. -/
private lemma small_tie_arith {N α cV pN β g h W ℓ T Z u : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hℓ : ℓ = N - h) (hN : 1 ≤ N)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (hcV : cV * N = α) (hpN : pN = cV * (N - 1))
    (hβ : β = pN * N) (hg : 1 ≤ 2 * g)
    (hG : W ≤ N - 2 * h + h ^ 2) (hCS : ℓ ^ 2 ≤ N * W) (hT : T ≤ N - W)
    (hZ : Z ≤ α * T) (hu : 0 ≤ u)
    (hfin : 0 ≤ N * (2 - h) * u * (2 * g - 2 * α - (1 - 2 * α) * h) -
      (N - 1) * (u * (α * h * (2 - h) + (1 - α) * h ^ 2) - α * h * (2 - h))) :
    (1 / (2 * h)) * (cV * (N * W - ℓ ^ 2)) + ((u / (2 * h)) * Z + ((h / 2) * pN + (pN * ℓ +
      ((u / (2 * (2 - h))) * T + (-(u / (2 * (2 - h)))) * Z)))) ≤ β + g * u := by
  subst hℓ
  have hd : 0 < 2 - h := by linarith only [hh1]
  obtain ⟨r, hrd⟩ : ∃ r, r = 1 / (2 * h) := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = 1 / (2 * (2 - h)) := ⟨_, rfl⟩
  have hr : 2 * h * r = 1 := by
    rw [hrd]
    exact mul_one_div_cancel (mul_pos two_pos hh0).ne'
  have hs : 2 * (2 - h) * s = 1 := by
    rw [hsd]
    exact mul_one_div_cancel (mul_pos two_pos hd).ne'
  have hr0 : 0 < r := by
    rw [hrd]
    exact one_div_pos.mpr (mul_pos two_pos hh0)
  have hs0 : 0 < s := by
    rw [hsd]
    exact one_div_pos.mpr (mul_pos two_pos hd)
  have e : (1 / (2 * h)) * (cV * (N * W - (N - h) ^ 2)) + ((u / (2 * h)) * Z + ((h / 2) * pN +
      (pN * (N - h) + ((u / (2 * (2 - h))) * T + (-(u / (2 * (2 - h)))) * Z)))) =
      r * (cV * (N * W - (N - h) ^ 2)) + (u * r * Z + ((h / 2) * pN + (pN * (N - h) +
        (u * s * T - u * s * Z)))) := by
    rw [hrd, hsd]
    ring
  rw [e]
  have hrs : s ≤ r := by
    have h1 : r - s = 4 * (r * s) * (1 - h) := by linear_combination s * hr - r * hs
    have h2 : 0 ≤ 4 * (r * s) * (1 - h) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hr0.le hs0.le)) (sub_nonneg.mpr hh1)
    linarith only [h1, h2]
  have hL0 : 0 ≤ α * r + (1 - α) * s :=
    add_nonneg (mul_nonneg hα0 hr0.le) (mul_nonneg (by linarith only [hα]) hs0.le)
  have k1 : 0 ≤ u * (r - s) * (α * T - Z) :=
    mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hrs)) (sub_nonneg.mpr hZ)
  have k2 : 0 ≤ u * (α * r + (1 - α) * s) * (N - W - T) :=
    mul_nonneg (mul_nonneg hu hL0) (sub_nonneg.mpr hT)
  have key : (r * (cV * (N * W - (N - h) ^ 2)) + (u * r * Z + ((h / 2) * pN + (pN * (N - h) +
      (u * s * T - u * s * Z))))) - (β + g * u) =
      (N - 2 * h + h ^ 2 - W) * (u * (α * r + (1 - α) * s) - α * r) +
        u * (α + (1 - 2 * α) * h / 2 - g) - u * (r - s) * (α * T - Z) -
        u * (α * r + (1 - α) * s) * (N - W - T) := by
    linear_combination (pN * h / 2 + u * α * (2 - h) / 2) * hr + (u * (1 - α) * h / 2) * hs -
      (r * h ^ 2) * hpN - (r * (N - 2 * h + h ^ 2 - W)) * hcV - hβ
  have hGp : 0 ≤ N - 2 * h + h ^ 2 - W := sub_nonneg.mpr hG
  have hlast : (N - 2 * h + h ^ 2 - W) * (u * (α * r + (1 - α) * s) - α * r) +
      u * (α + (1 - 2 * α) * h / 2 - g) ≤ 0 := by
    rcases le_total (u * (α * r + (1 - α) * s)) (α * r) with hcase | hcase
    · have h1 : (N - 2 * h + h ^ 2 - W) * (u * (α * r + (1 - α) * s) - α * r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hGp (sub_nonpos.mpr hcase)
      have h2 : α + (1 - 2 * α) * h / 2 - g ≤ 0 := by
        have hp : 0 ≤ (1 - 2 * α) * (1 - h) :=
          mul_nonneg (by linarith only [hα]) (sub_nonneg.mpr hh1)
        linear_combination (1 / 2) * hp + (1 / 2) * hg
      have h3 : u * (α + (1 - 2 * α) * h / 2 - g) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu h2
      linarith only [h1, h3]
    · have hV : 0 ≤ N * W - (N - h) ^ 2 := sub_nonneg.mpr hCS
      have h3 : N * (N - 2 * h + h ^ 2 - W) ≤ (N - 1) * h ^ 2 := by
        linear_combination hV
      have h4 : N * (N - 2 * h + h ^ 2 - W) * (u * (α * r + (1 - α) * s) - α * r) ≤
          (N - 1) * h ^ 2 * (u * (α * r + (1 - α) * s) - α * r) :=
        mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hcase)
      have h5 : 2 * (2 - h) * ((N - 1) * h ^ 2 * (u * (α * r + (1 - α) * s) - α * r) +
          N * (u * (α + (1 - 2 * α) * h / 2 - g))) =
          -(N * (2 - h) * u * (2 * g - 2 * α - (1 - 2 * α) * h) -
            (N - 1) * (u * (α * h * (2 - h) + (1 - α) * h ^ 2) - α * h * (2 - h))) := by
        linear_combination ((N - 1) * (u - 1) * α * h * (2 - h)) * hr +
          ((N - 1) * u * (1 - α) * h ^ 2) * hs
      have h6 : (N - 1) * h ^ 2 * (u * (α * r + (1 - α) * s) - α * r) +
          N * (u * (α + (1 - 2 * α) * h / 2 - g)) ≤ 0 := by
        by_contra hpos
        have hpos' := lt_of_not_ge hpos
        have h7 := mul_pos (mul_pos two_pos hd) hpos'
        linarith only [h5, h7, hfin]
      have h8 : N * ((N - 2 * h + h ^ 2 - W) * (u * (α * r + (1 - α) * s) - α * r) +
          u * (α + (1 - 2 * α) * h / 2 - g)) ≤ 0 := by
        linear_combination h4 + h6
      by_contra hpos
      have hpos' := lt_of_not_ge hpos
      have h9 := mul_pos (by linarith only [hN] : (0 : ℝ) < N) hpos'
      linarith only [h8, h9]
  linarith only [key, hlast, k1, k2]

/-- The reduction for `n = 4, 6`: Jensen for `q n ≤ β²`, the endpoint `ℓ = n`, and two slots, the
region `ℓ ≤ n − 1` (with `a` nonnegative and nondecreasing) and the tie shell. -/
private theorem small_main_cs {n : ℕ} (hn : 0 < n) (hb : (n : ℝ) ≤ 2 * beta n ^ 2)
    (hcs : ∀ (q : ℝ) (a : Fin n → ℝ) (t : Fin n → Fin 2 → ℝ), 1 / 2 ≤ q → q ≤ 1 →
      (∀ j, a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2) ≤ 1) → (∀ j, 0 ≤ a j) → Monotone a →
      ∑ j, |a j| ≤ (n : ℝ) - 1 →
      sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) ≤ beta n)
    (htie : ∀ (q : ℝ) (a : Fin n → ℝ) (t : Fin n → Fin 2 → ℝ), 0 < q → q ≤ 1 →
      (∀ j, 0 ≤ a j) → (∀ j, a j ≤ 1) → (n : ℝ) - 1 ≤ ∑ j, |a j| → ∑ j, |a j| < n →
      beta n ^ 2 ≤ q * n → (∑ j, |a j|) ^ 2 ≤ n * ∑ j, a j ^ 2 →
      sAvg (sY t) ≤ (n : ℝ) - ∑ j, a j ^ 2 →
      sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) ≤ beta n) :
    EllipsoidBound n := by
  classical
  apply small_reduce
  intro q hq hq1 a t hat ha0 hmono
  let ℓ := ∑ j, |a j|
  let W := ∑ j, a j ^ 2
  have hqpos : 0 < q := by linarith
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have ht (j : Fin n) : a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2) ≤ 1 := by
    simpa only [dotProduct, Fin.sum_univ_two, pow_two] using hat j
  have ha (j : Fin n) : |a j| ≤ 1 := (smc_coord_bound (ht j)).1
  have hW : W ≤ ℓ := Finset.sum_le_sum fun j _ => (smc_coord_bound (ht j)).2
  have hℓn : ℓ ≤ n := by
    have h : (∑ j, |a j|) ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => ha j
    simpa [ℓ] using h
  have hCS : ℓ ^ 2 ≤ n * W := by
    have h := smc_sum_sq_le (fun j => |a j|)
    simpa [ℓ, W, sq_abs] using h
  have hY (x : Fin n → Fin 2) : 0 ≤ sY t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE : sAvg (sY t) ≤ (n : ℝ) - W := smc_Y_le a t ht
  have hm : meanNorm n (ellVec q a t) =
      sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) := by
    simp only [meanNorm, sAvg, sY, sA, ellVec_sum_sq hqpos.le hq1]
  rw [hm]
  by_cases hs : q * n ≤ beta n ^ 2
  · exact smc_jensen_region (sA a) (sY t) hq hq1 (beta_pos hn).le hb (hW.trans hℓn)
      (Or.inr hs) (signMean_sq a) hY hE
  by_cases he : ℓ = n
  · have hNW : (n : ℝ) ≤ W := by
      by_contra! h
      rw [he] at hCS
      nlinarith only [hCS, mul_lt_mul_of_pos_left h hN]
    exact smc_endpoint hn a (sY t) hqpos.le hq1 ha he hY (by linarith only [hE, hNW])
  have hbq : beta n ^ 2 < q * n := lt_of_not_ge hs
  by_cases hl : ℓ ≤ (n : ℝ) - 1
  · exact hcs q a t hq hq1 ht ha0 hmono hl
  · exact htie q a t hqpos hq1 ha0 (fun j => (le_abs_self _).trans (ha j)) (lt_of_not_ge hl).le
      (lt_of_le_of_ne hℓn he) hbq.le hCS hE

/-! ### n = 4 -/

private lemma small_beta4 : beta 4 = 3 / 2 := by
  rw [beta, sum_abs_sgn 4 (by norm_num)]
  rw [show (4 - 1 : ℕ).choose ((4 - 1) / 2) = 3 by decide]
  norm_num

private lemma small_parity4 (x : Fin 4 → Fin 2) :
    (∑ j, sgn (x j)) = 0 ∨ 2 ≤ |∑ j, sgn (x j)| := by
  have hsg : ∀ b : Fin 2, sgn b = 1 - 2 * ((b : ℕ) : ℝ) := by
    rw [Fin.forall_fin_two]
    constructor <;> norm_num [sgn]
  have hS : (∑ j, sgn (x j)) = 4 - 2 * ((∑ j, ((x j : ℕ)) : ℕ) : ℝ) := by
    simp only [hsg, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum]
    simp
  rw [hS]
  generalize (∑ j, ((x j : ℕ)) : ℕ) = K
  rcases (show K ≤ 1 ∨ K = 2 ∨ 3 ≤ K by omega) with h | h | h
  · right
    have h' : (K : ℝ) ≤ 1 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · left
    rw [h]
    norm_num
  · right
    have h' : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

set_option maxHeartbeats 4000000 in
private lemma small_id_tie4 (b : Fin 4 → ℝ) :
    ∑ x : Fin 4 → Fin 2, smallI x * (∑ j, sgn (x j) * b j) ^ 2 =
      2 * (4 * ∑ j, b j ^ 2 - (∑ j, b j) ^ 2) := by
  simp only [smallI, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
private lemma small_id_count4 : ∑ x : Fin 4 → Fin 2, smallI x = 6 := by
  simp only [smallI, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num

set_option maxHeartbeats 4000000 in
private lemma small_id_sign4 (b : Fin 4 → ℝ) :
    ∑ x : Fin 4 → Fin 2, smallSg (∑ j, sgn (x j)) * (∑ j, sgn (x j) * b j) = 6 * ∑ j, b j := by
  simp only [smallSg, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num
  ring

/-- The weight `1/m` at a sign vector of length 4, `m = |s₁ + s₂ + s₃|` (index 0 left out). -/
private noncomputable def smallCw4 (x : Fin 4 → Fin 2) : ℝ :=
  smallCw (∑ j : Fin 3, sgn (x j.succ))

/-- The weight `m` at a sign vector of length 4. -/
private noncomputable def smallCm4 (x : Fin 4 → Fin 2) : ℝ :=
  smallCm (∑ j : Fin 3, sgn (x j.succ))

/-- The quadratic form `E[(Σ_j s_j b_j)²/m] = Σ b_j² − (Σ_{j≥1} b_j)²/6 − b₀²/6` for `n = 4`. -/
private noncomputable def smallQ4 (b : Fin 4 → ℝ) : ℝ :=
  (∑ j, b j ^ 2) - (1 / 6) * (∑ j : Fin 3, b j.succ) ^ 2 -
    (1 / 6) * ((∑ j, b j) - ∑ j : Fin 3, b j.succ) ^ 2

set_option maxHeartbeats 4000000 in
private lemma small_id_cs4 (b : Fin 4 → ℝ) :
    ∑ x : Fin 4 → Fin 2, smallCw4 x * (∑ j, sgn (x j) * b j) ^ 2 = 16 * smallQ4 b := by
  simp only [smallCw4, smallCw, smallQ4, small_sum_cons, small_sum_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
private lemma small_id_cm4 : ∑ x : Fin 4 → Fin 2, smallCm4 x = 24 := by
  simp only [smallCm4, smallCm, small_sum_cons, small_sum_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num

/-- The quadratic form of `smallQ4` in coordinates. -/
private noncomputable def smallP4 (b0 b1 b2 b3 : ℝ) : ℝ :=
  (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (1 / 6) * (b1 + b2 + b3) ^ 2 - (1 / 6) * b0 ^ 2

/-- The bound on the transverse form: `κ(n − W) − γ(1 − a₀²)` with `κ = 1`, `γ = 1/6`. -/
private noncomputable def smallH4 (a0 a1 a2 a3 : ℝ) : ℝ :=
  (4 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) - (1 / 6) * (1 - a0 ^ 2)

private lemma smallQ4_eq (b : Fin 4 → ℝ) : smallQ4 b = smallP4 (b 0) (b 1) (b 2) (b 3) := by
  have hT : (∑ j : Fin 3, b j.succ) = (∑ j, b j) - b 0 := by
    have h := Fin.sum_univ_succ b
    exact eq_sub_of_add_eq' h.symm
  unfold smallQ4 smallP4
  rw [hT]
  simp only [Fin.sum_univ_four]
  ring

/-- `F1`: the axial form is at most `β₄` on the sorted polytope with `ℓ ≤ 3`. -/
private lemma small_F1_4 {a0 a1 a2 a3 : ℝ} (h0 : 0 ≤ a0) (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a2 ≤ a3) (h4 : a3 ≤ 1) (h5 : a0 + a1 + a2 + a3 ≤ 3) :
    smallP4 a0 a1 a2 a3 ≤ 3 / 2 := by
  have g0 : 0 ≤ a0 := h0
  have g1 : 0 ≤ a1 - a0 := sub_nonneg.mpr h1
  have g2 : 0 ≤ a2 - a1 := sub_nonneg.mpr h2
  have g3 : 0 ≤ a3 - a2 := sub_nonneg.mpr h3
  have g4 : 0 ≤ 1 - a3 := sub_nonneg.mpr h4
  have g5 : 0 ≤ 3 - (a0 + a1 + a2 + a3) := sub_nonneg.mpr h5
  unfold smallP4
  linear_combination (1 / 3) * g3 + (2 / 3) * g4 + (1 / 6) * g5 + (1 / 6) * (mul_nonneg g0 g1) + (1 / 3) * (mul_nonneg g0 g2) + (1 / 6) * (mul_nonneg g0 g3) + (2 / 3) * (mul_nonneg g0 g5) + (5 / 6) * (mul_nonneg g1 g2) + (4 / 3) * (mul_nonneg g1 g3) + (11 / 6) * (mul_nonneg g1 g4) + (5 / 6) * (mul_nonneg g2 g3) + (5 / 3) * (mul_nonneg g2 g4) + (7 / 6) * (mul_nonneg g3 g4) + (1 / 3) * (mul_nonneg g4 g4)

/-- `F3`: the form at `q_U = 3/4` is at most `β₄` on the same polytope. -/
private lemma small_F3_4 {a0 a1 a2 a3 : ℝ} (h0 : 0 ≤ a0) (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a2 ≤ a3) (h4 : a3 ≤ 1) (h5 : a0 + a1 + a2 + a3 ≤ 3) :
    (3 / 4) * smallP4 a0 a1 a2 a3 + (1 - 3 / 4) * smallH4 a0 a1 a2 a3 ≤ 3 / 2 := by
  have g0 : 0 ≤ a0 := h0
  have g1 : 0 ≤ a1 - a0 := sub_nonneg.mpr h1
  have g2 : 0 ≤ a2 - a1 := sub_nonneg.mpr h2
  have g3 : 0 ≤ a3 - a2 := sub_nonneg.mpr h3
  have g4 : 0 ≤ 1 - a3 := sub_nonneg.mpr h4
  have g5 : 0 ≤ 3 - (a0 + a1 + a2 + a3) := sub_nonneg.mpr h5
  unfold smallP4 smallH4
  linear_combination (1 / 6) * g1 + (1 / 12) * g3 + (3 / 8) * g4 + (1 / 24) * g5 + (5 / 24) * (mul_nonneg g0 g1) + (3 / 8) * (mul_nonneg g0 g2) + (7 / 24) * (mul_nonneg g0 g3) + (5 / 24) * (mul_nonneg g0 g5) + (3 / 8) * (mul_nonneg g1 g2) + (1 / 2) * (mul_nonneg g1 g3) + (5 / 12) * (mul_nonneg g1 g4) + (3 / 8) * (mul_nonneg g2 g3) + (13 / 24) * (mul_nonneg g2 g4) + (5 / 12) * (mul_nonneg g3 g4) + (1 / 24) * (mul_nonneg g4 g4)

/-- The quadratic bound below the tie shell for `n = 4`. -/
private lemma small_cs4_arith {q a0 a1 a2 a3 x0 x1 x2 x3 y0 y1 y2 y3 : ℝ}
    (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (h0 : 0 ≤ a0) (h1 : a0 ≤ a1) (h2 : a1 ≤ a2) (h3 : a2 ≤ a3)
    (h4 : a3 ≤ 1) (h5 : a0 + a1 + a2 + a3 ≤ 3)
    (t0 : a0 ^ 2 + (x0 ^ 2 + y0 ^ 2) ≤ 1) (t1 : a1 ^ 2 + (x1 ^ 2 + y1 ^ 2) ≤ 1)
    (t2 : a2 ^ 2 + (x2 ^ 2 + y2 ^ 2) ≤ 1) (t3 : a3 ^ 2 + (x3 ^ 2 + y3 ^ 2) ≤ 1)
    (hc : 3 / 4 ≤ q ∨ 5 / 2 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) :
    q * smallP4 a0 a1 a2 a3 + (1 - q) * (smallP4 x0 x1 x2 x3 + smallP4 y0 y1 y2 y3) ≤ 3 / 2 := by
  have F1 := small_F1_4 h0 h1 h2 h3 h4 h5
  have F3 := small_F3_4 h0 h1 h2 h3 h4 h5
  have hPt : smallP4 x0 x1 x2 x3 + smallP4 y0 y1 y2 y3 ≤ smallH4 a0 a1 a2 a3 := by
    unfold smallP4 smallH4
    nlinarith [t0, t1, t2, t3, sq_nonneg (x1 + x2 + x3), sq_nonneg (y1 + y2 + y3)]
  refine small_cs_combine (qU := 3 / 4) (by linarith) hq1 (by norm_num) F1 F3 hPt ?_
  rcases hc with h | h
  · exact Or.inl h
  · right
    unfold smallH4
    nlinarith [t0, sq_nonneg x0, sq_nonneg y0]

set_option maxHeartbeats 1000000 in
/-- Below the tie shell, `ℓ ≤ 3`, for `n = 4`. -/
private lemma small_cs4 (a : Fin 4 → ℝ) (t : Fin 4 → Fin 2 → ℝ) {q : ℝ} (hq : 1 / 2 ≤ q)
    (hq1 : q ≤ 1) (ht : ∀ j, a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2) ≤ 1) (ha0 : ∀ j, 0 ≤ a j)
    (hmono : Monotone a) (hℓ : ∑ j, a j ≤ 3) :
    sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) ≤ beta 4 := by
  have hY0 (x : Fin 4 → Fin 2) : 0 ≤ sY t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb4 := small_beta4
  have hq0 : 0 ≤ q := by linarith
  by_cases hc : 3 / 4 ≤ q ∨ 5 / 2 ≤ ∑ j, a j ^ 2
  · let Bnd : (Fin 4 → Fin 2) → ℝ := fun x =>
      (q / 2) * (smallCw4 x * sA a x ^ 2) +
        (((1 - q) / 2) * (smallCw4 x * sY t x) + (1 / 2) * smallCm4 x)
    have hpt (x : Fin 4 → Fin 2) :
        Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x) ≤ Bnd x := by
      have h1 := small_cs_point (Z := q * sA a x ^ 2 + (1 - q) * sY t x)
        (add_nonneg (mul_nonneg hq0 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hq1) (hY0 x)))
        (smallCm_pos (∑ j : Fin 3, sgn (x j.succ))) (smallCw_mul (∑ j : Fin 3, sgn (x j.succ)))
      have e : Bnd x = (1 / 2) * (smallCw (∑ j : Fin 3, sgn (x j.succ)) *
          (q * sA a x ^ 2 + (1 - q) * sY t x)) +
          (1 / 2) * smallCm (∑ j : Fin 3, sgn (x j.succ)) := by
        simp only [Bnd, smallCw4, smallCm4]
        ring
      rw [e]
      exact h1
    have hWA : sAvg (fun x => smallCw4 x * sA a x ^ 2) = smallQ4 a := by
      have h1 := small_id_cs4 a
      unfold sAvg
      simp only [sA]
      rw [h1]
      ring
    have hWY : sAvg (fun x => smallCw4 x * sY t x) =
        smallQ4 (fun j => t j 0) + smallQ4 (fun j => t j 1) := by
      have h0 := small_id_cs4 (fun j => t j 0)
      have h1 := small_id_cs4 (fun j => t j 1)
      unfold sAvg
      simp only [sY, sA, mul_add, Finset.sum_add_distrib]
      rw [h0, h1]
      ring
    have hM : sAvg (fun x : Fin 4 → Fin 2 => smallCm4 x) = 3 / 2 := by
      unfold sAvg
      rw [small_id_cm4]
      norm_num
    have hexp : sAvg Bnd = (q / 2) * smallQ4 a +
        (((1 - q) / 2) * (smallQ4 (fun j => t j 0) + smallQ4 (fun j => t j 1)) +
          (1 / 2) * (3 / 2)) := by
      simp only [Bnd, sAvg_add, sAvg_scale]
      rw [hWA, hWY, hM]
    have hℓ' : a 0 + a 1 + a 2 + a 3 ≤ 3 := by
      simpa only [Fin.sum_univ_four] using hℓ
    have hc' : 3 / 4 ≤ q ∨ 5 / 2 ≤ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
      simpa only [Fin.sum_univ_four] using hc
    have ha3 : a 3 ≤ 1 := (le_abs_self _).trans (smc_coord_bound (ht 3)).1
    have key := small_cs4_arith hq hq1 (ha0 0) (hmono (by decide : (0 : Fin 4) ≤ 1))
      (hmono (by decide : (1 : Fin 4) ≤ 2)) (hmono (by decide : (2 : Fin 4) ≤ 3)) ha3 hℓ'
      (ht 0) (ht 1) (ht 2) (ht 3) hc'
    have key' : q * smallQ4 a + (1 - q) * (smallQ4 (fun j => t j 0) + smallQ4 (fun j => t j 1)) ≤
        3 / 2 := by
      rw [smallQ4_eq a, smallQ4_eq (fun j => t j 0), smallQ4_eq (fun j => t j 1)]
      exact key
    calc sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x))
        ≤ sAvg Bnd := sAvg_mono hpt
      _ ≤ beta 4 := by
        rw [hexp, hb4]
        linarith
  · have hc1 : q < 3 / 4 := lt_of_not_ge fun h => hc (Or.inl h)
    have hc2 : ∑ j, a j ^ 2 < 5 / 2 := lt_of_not_ge fun h => hc (Or.inr h)
    have hE : sAvg (sY t) ≤ ((4 : ℕ) : ℝ) - ∑ j, a j ^ 2 := smc_Y_le a t ht
    have hv : (1 - q) * ((4 : ℕ) : ℝ) + (2 * q - 1) * ∑ j, a j ^ 2 ≤ beta 4 ^ 2 := by
      rw [hb4]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hc2.le (by linarith : (0 : ℝ) ≤ 2 * q - 1)]
    exact smc_jensen_direct (sA a) (sY t) hq hq1 (by rw [hb4]; norm_num) hv (signMean_sq a)
      hY0 hE

set_option maxHeartbeats 2000000 in
/-- The tie shell `3 ≤ ℓ < 4` for `n = 4`. -/
private lemma small_tie4 (a : Fin 4 → ℝ) (t : Fin 4 → Fin 2 → ℝ) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hlo : 3 ≤ ∑ j, |a j|) (hhi : ∑ j, |a j| < 4) (hbq : beta 4 ^ 2 ≤ q * 4)
    (hCS : (∑ j, |a j|) ^ 2 ≤ 4 * ∑ j, a j ^ 2)
    (hE : sAvg (sY t) ≤ (4 : ℝ) - ∑ j, a j ^ 2) :
    sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) ≤ beta 4 := by
  have habs : ∀ j, |a j| = a j := fun j => abs_of_nonneg (ha0 j)
  simp only [habs] at hlo hhi hCS
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = ∑ j, a j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, a j ^ 2 := ⟨_, rfl⟩
  rw [← hℓ] at hlo hhi hCS
  rw [← hW] at hCS hE
  obtain ⟨h, hh⟩ : ∃ h, h = 4 - ℓ := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hℓh : ℓ = 4 - h := by linarith
  -- `Σ (1 - a_j)² ≤ h²`
  have hG : W ≤ 4 - 2 * h + h ^ 2 := by
    have he : ∑ i, (1 - a i) = h := by
      rw [Finset.sum_sub_distrib, ← hℓ, hh]
      simp
    have hd : ∀ j, 1 - a j ≤ h := by
      intro j
      have hs : (1 - a j) ≤ ∑ i, (1 - a i) :=
        Finset.single_le_sum (f := fun i => 1 - a i) (fun i _ => by linarith [ha1 i])
          (Finset.mem_univ j)
      linarith
    have hsq : ∑ j, (1 - a j) ^ 2 ≤ ∑ j, h * (1 - a j) :=
      Finset.sum_le_sum fun j _ => by
        have h1 := hd j
        have h2 := ha1 j
        nlinarith
    have e1 : ∑ j, (1 - a j) ^ 2 = 4 - 2 * ℓ + W := by
      have hx : ∀ j, (1 - a j) ^ 2 = 1 - 2 * a j + a j ^ 2 := fun j => by ring
      simp only [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hℓ, ← hW]
      simp
    have e2 : ∑ j, h * (1 - a j) = h * h := by
      rw [← Finset.mul_sum, he]
    rw [e1, e2] at hsq
    nlinarith
  set u := (1 - q) / q with hu
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hq1) hq.le
  have hqu : q * u = 1 - q := by rw [hu]; field_simp
  let S : (Fin 4 → Fin 2) → ℝ := fun x => ∑ j, sgn (x j)
  let Bnd : (Fin 4 → Fin 2) → ℝ := fun x =>
    (1 / (2 * h)) * (smallI x * sA a x ^ 2) +
      ((u / (2 * h)) * (smallI x * sY t x) +
        ((h / 2) * smallI x +
          (smallSg (S x) * sA a x +
            ((u / (2 * (2 - h))) * sY t x + (-(u / (2 * (2 - h)))) * (smallI x * sY t x)))))
  have hY0 (x : Fin 4 → Fin 2) : 0 ≤ sY t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpt (x : Fin 4 → Fin 2) : Real.sqrt (sA a x ^ 2 + u * sY t x) ≤ Bnd x := by
    have hdev : |sA a x - S x| ≤ h := by
      have h1 := small_dev a x ha0 ha1
      simp only [habs, Nat.cast_ofNat] at h1
      rw [hh, hℓ]
      exact h1
    have hP := small_tie_point hh0 hh1 hu0 (hY0 x) (small_parity4 x) hdev
    by_cases h0 : S x = 0
    · have hI : smallI x = 1 := by
        simp only [smallI]
        rw [if_pos (show (∑ j, sgn (x j)) = 0 from h0)]
      have hs : smallSg (S x) = 0 := by simp [smallSg, h0]
      rw [if_pos h0] at hP
      simp only [Bnd, hI, hs]
      have e : (1 / (2 * h)) * (1 * sA a x ^ 2) + ((u / (2 * h)) * (1 * sY t x) + ((h / 2) * 1 +
          (0 * sA a x + ((u / (2 * (2 - h))) * sY t x + (-(u / (2 * (2 - h)))) * (1 * sY t x)))))
          = (sA a x ^ 2 + u * sY t x) / (2 * h) + h / 2 := by
        ring
      rw [e]
      exact hP
    · have hI : smallI x = 0 := by
        simp only [smallI]
        rw [if_neg (show ¬ (∑ j, sgn (x j)) = 0 from h0)]
      rw [if_neg h0] at hP
      have h2 : 2 ≤ |S x| := (small_parity4 x).resolve_left h0
      have hdv := abs_le.mp hdev
      have habsA : |sA a x| = smallSg (S x) * sA a x := by
        rcases le_or_gt 0 (S x) with hS | hS
        · have hS2 : 2 ≤ S x := by rwa [abs_of_nonneg hS] at h2
          have hpos : 0 < S x := by linarith
          have hA : 0 ≤ sA a x := by linarith [hdv.1]
          rw [abs_of_nonneg hA]
          simp [smallSg, hpos]
        · have hS2 : 2 ≤ -S x := by rwa [abs_of_neg hS] at h2
          have hnp : ¬ 0 < S x := by linarith
          have hA : sA a x ≤ 0 := by linarith [hdv.2]
          rw [abs_of_nonpos hA]
          simp [smallSg, hnp, hS]
      simp only [Bnd, hI]
      rw [habsA] at hP
      have e : (1 / (2 * h)) * (0 * sA a x ^ 2) + ((u / (2 * h)) * (0 * sY t x) + ((h / 2) * 0 +
          (smallSg (S x) * sA a x + ((u / (2 * (2 - h))) * sY t x +
            (-(u / (2 * (2 - h)))) * (0 * sY t x)))))
          = smallSg (S x) * sA a x + u * sY t x / (2 * (2 - h)) := by
        ring
      rw [e]
      exact hP
  -- the averages
  have hsq (b : Fin 4 → ℝ) : sAvg (fun x => sA b x ^ 2) = ∑ j, b j ^ 2 := signMean_sq b
  have hT : sAvg (sY t) = (∑ j, t j 0 ^ 2) + ∑ j, t j 1 ^ 2 := by
    unfold sY
    rw [sAvg_add, hsq, hsq]
  have hV : sAvg (fun x => smallI x * sA a x ^ 2) = (2 / 16) * (4 * W - ℓ ^ 2) := by
    have h1 := small_id_tie4 a
    unfold sAvg
    simp only [sA]
    rw [h1, ← hℓ, ← hW]
    ring
  have hN : sAvg (fun x : Fin 4 → Fin 2 => smallI x) = 6 / 16 := by
    unfold sAvg
    rw [small_id_count4]
    norm_num
  have hSg : sAvg (fun x => smallSg (S x) * sA a x) = (6 / 16) * ℓ := by
    have h1 := small_id_sign4 a
    unfold sAvg
    simp only [sA, S]
    rw [h1, ← hℓ]
    ring
  have hZ : sAvg (fun x => smallI x * sY t x) = (2 / 16) *
      ((4 * ∑ j, t j 0 ^ 2 - (∑ j, t j 0) ^ 2) + (4 * ∑ j, t j 1 ^ 2 - (∑ j, t j 1) ^ 2)) := by
    have h0 := small_id_tie4 (fun j => t j 0)
    have h1 := small_id_tie4 (fun j => t j 1)
    unfold sAvg
    simp only [sY, sA, mul_add, Finset.sum_add_distrib]
    rw [h0, h1]
    ring
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = sAvg (fun x => smallI x * sY t x) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = sAvg (sY t) := ⟨_, rfl⟩
  have hZle : Z ≤ (1 / 2) * T := by
    rw [hZd, hZ, hTd, hT]
    linarith [sq_nonneg (∑ j, t j 0), sq_nonneg (∑ j, t j 1)]
  have hT' : T ≤ 4 - W := by
    rw [hTd]
    exact hE
  have hexp : sAvg Bnd = (1 / (2 * h)) * ((2 / 16) * (4 * W - ℓ ^ 2)) + ((u / (2 * h)) * Z +
      ((h / 2) * (6 / 16) + ((6 / 16) * ℓ + ((u / (2 * (2 - h))) * T +
        (-(u / (2 * (2 - h)))) * Z)))) := by
    simp only [Bnd, sAvg_add, sAvg_scale]
    rw [hV, hN, hSg, ← hZd, ← hTd]
  have hu1 : u ≤ 7 / 9 := by
    by_contra hc
    have hc' : 7 / 9 < u := lt_of_not_ge hc
    have h1 := mul_lt_mul_of_pos_left hc' hq
    rw [small_beta4] at hbq
    nlinarith [hqu, h1, hbq]
  have hfin : 0 ≤ (4 : ℝ) * (2 - h) * u * (2 * (71 / 112) - 2 * (1 / 2) - (1 - 2 * (1 / 2)) * h) -
      (4 - 1) * (u * ((1 / 2) * h * (2 - h) + (1 - (1 / 2)) * h ^ 2) - (1 / 2) * h * (2 - h)) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hh0.le) (by linarith : (0 : ℝ) ≤ 2 - h),
      mul_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hh1)) (by linarith : (0 : ℝ) ≤ 5 / 3 + 3 / 2 * h)]
  have hA := small_tie_arith (N := 4) (α := 1 / 2) (cV := 2 / 16) (pN := 6 / 16) (β := 3 / 2)
    (g := 71 / 112) hh0 hh1 hℓh (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hG hCS hT' hZle hu0 hfin
  have hB : sAvg Bnd ≤ beta 4 + u / (2 * (56 / 71)) := by
    rw [hexp, small_beta4]
    have e : u / (2 * (56 / 71 : ℝ)) = (71 / 112) * u := by ring
    rw [e]
    exact hA
  have hb4 := small_beta4
  have hc : (beta 4 + Real.sqrt 4) / (2 * beta 4 ^ 2) ≤ 56 / 71 := by
    have hs : Real.sqrt 4 ≤ 2 := by
      have h1 := Real.sqrt_le_sqrt (show (4 : ℝ) ≤ (2) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h1
    rw [hb4, div_le_iff₀ (by norm_num)]
    linarith
  calc sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x))
      = sAvg (fun x => Real.sqrt q * Real.sqrt (sA a x ^ 2 + u * sY t x)) := by
        congr 1
        funext x
        rw [show q * sA a x ^ 2 + (1 - q) * sY t x = q * (sA a x ^ 2 + u * sY t x) by
          rw [mul_add, ← mul_assoc, hqu], Real.sqrt_mul hq.le]
    _ = Real.sqrt q * sAvg (fun x => Real.sqrt (sA a x ^ 2 + u * sY t x)) := sAvg_scale _ _
    _ ≤ Real.sqrt q * sAvg Bnd :=
        mul_le_mul_of_nonneg_left (sAvg_mono hpt) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt q * (beta 4 + u / (2 * (56 / 71))) :=
        mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
    _ ≤ beta 4 := by
      rw [hb4] at hbq hc ⊢
      have hfin2 := smc_finish (B := (3 / 2 : ℝ)) (N := 4) (q := q) (c := 56 / 71)
        (by norm_num) (by norm_num) hq hq1 hbq hc
      rw [hu]
      exact hfin2

/-- **The vector inequality for `n = 4`.** -/
theorem ellipsoidBound_4 : EllipsoidBound 4 := by
  have hb : ((4 : ℕ) : ℝ) ≤ 2 * beta 4 ^ 2 := by
    rw [small_beta4]
    norm_num
  refine small_main_cs (by norm_num) hb ?_ ?_
  · intro q a t hq hq1 ht ha0 hmono hl
    have habs : ∀ j, |a j| = a j := fun j => abs_of_nonneg (ha0 j)
    simp only [habs, Nat.cast_ofNat] at hl
    exact small_cs4 a t hq hq1 ht ha0 hmono (by linarith)
  · intro q a t hq hq1 ha0 ha1 hlo hhi hbq hCS hE
    simp only [Nat.cast_ofNat] at hlo hhi hbq hCS hE
    exact small_tie4 a t hq hq1 ha0 ha1 (by linarith) hhi hbq hCS hE

/-! ### n = 6 -/

private lemma small_beta6 : beta 6 = 15 / 8 := by
  rw [beta, sum_abs_sgn 6 (by norm_num)]
  rw [show (6 - 1 : ℕ).choose ((6 - 1) / 2) = 10 by decide]
  norm_num

private lemma small_parity6 (x : Fin 6 → Fin 2) :
    (∑ j, sgn (x j)) = 0 ∨ 2 ≤ |∑ j, sgn (x j)| := by
  have hsg : ∀ b : Fin 2, sgn b = 1 - 2 * ((b : ℕ) : ℝ) := by
    rw [Fin.forall_fin_two]
    constructor <;> norm_num [sgn]
  have hS : (∑ j, sgn (x j)) = 6 - 2 * ((∑ j, ((x j : ℕ)) : ℕ) : ℝ) := by
    simp only [hsg, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.cast_sum]
    simp
  rw [hS]
  generalize (∑ j, ((x j : ℕ)) : ℕ) = K
  rcases (show K ≤ 2 ∨ K = 3 ∨ 4 ≤ K by omega) with h | h | h
  · right
    have h' : (K : ℝ) ≤ 2 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · left
    rw [h]
    norm_num
  · right
    have h' : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

set_option maxHeartbeats 4000000 in
private lemma small_id_tie6 (b : Fin 6 → ℝ) :
    ∑ x : Fin 6 → Fin 2, smallI x * (∑ j, sgn (x j) * b j) ^ 2 =
      4 * (6 * ∑ j, b j ^ 2 - (∑ j, b j) ^ 2) := by
  simp only [smallI, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
private lemma small_id_count6 : ∑ x : Fin 6 → Fin 2, smallI x = 20 := by
  simp only [smallI, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num

set_option maxHeartbeats 4000000 in
private lemma small_id_sign6 (b : Fin 6 → ℝ) :
    ∑ x : Fin 6 → Fin 2, smallSg (∑ j, sgn (x j)) * (∑ j, sgn (x j) * b j) = 20 * ∑ j, b j := by
  simp only [smallSg, small_sum_cons, small_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num
  ring

/-- The weight `1/m` at a sign vector of length 6, `m = |s₁ + ⋯ + s₅|` (index 0 left out). -/
private noncomputable def smallCw6 (x : Fin 6 → Fin 2) : ℝ :=
  smallCw (∑ j : Fin 5, sgn (x j.succ))

/-- The weight `m` at a sign vector of length 6. -/
private noncomputable def smallCm6 (x : Fin 6 → Fin 2) : ℝ :=
  smallCm (∑ j : Fin 5, sgn (x j.succ))

/-- The quadratic form `E[(Σ_j s_j b_j)²/m] = (5/6) Σ b_j² − (11/120)(Σ_{j≥1} b_j)² − (11/120) b₀²`
for `n = 6`. -/
private noncomputable def smallQ6 (b : Fin 6 → ℝ) : ℝ :=
  (5 / 6) * (∑ j, b j ^ 2) - (11 / 120) * (∑ j : Fin 5, b j.succ) ^ 2 -
    (11 / 120) * ((∑ j, b j) - ∑ j : Fin 5, b j.succ) ^ 2

set_option maxHeartbeats 8000000 in
private lemma small_id_cs6 (b : Fin 6 → ℝ) :
    ∑ x : Fin 6 → Fin 2, smallCw6 x * (∑ j, sgn (x j) * b j) ^ 2 = 64 * smallQ6 b := by
  simp only [smallCw6, smallCw, smallQ6, small_sum_cons, small_sum_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
private lemma small_id_cm6 : ∑ x : Fin 6 → Fin 2, smallCm6 x = 120 := by
  simp only [smallCm6, smallCm, small_sum_cons, small_sum_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ, small_sgn0, small_sgn1]
  norm_num

/-- The quadratic form of `smallQ6` in coordinates. -/
private noncomputable def smallP6 (b0 b1 b2 b3 b4 b5 : ℝ) : ℝ :=
  (5 / 6) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2) -
    (11 / 120) * (b1 + b2 + b3 + b4 + b5) ^ 2 - (11 / 120) * b0 ^ 2

/-- The bound on the transverse form: `κ(n − W) − γ(1 − a₀²)` with `κ = 5/6`, `γ = 11/120`. -/
private noncomputable def smallH6 (a0 a1 a2 a3 a4 a5 : ℝ) : ℝ :=
  (5 / 6) * (6 - (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2)) -
    (11 / 120) * (1 - a0 ^ 2)

private lemma smallQ6_eq (b : Fin 6 → ℝ) :
    smallQ6 b = smallP6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) := by
  have hT : (∑ j : Fin 5, b j.succ) = (∑ j, b j) - b 0 := by
    have h := Fin.sum_univ_succ b
    exact eq_sub_of_add_eq' h.symm
  unfold smallQ6 smallP6
  rw [hT]
  simp only [Fin.sum_univ_six]
  ring

/-- `F1`: the axial form is at most `β₆` on the sorted polytope with `ℓ ≤ 5`. -/
private lemma small_F1_6 {a0 a1 a2 a3 a4 a5 : ℝ} (h0 : 0 ≤ a0) (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a2 ≤ a3) (h4 : a3 ≤ a4) (h5 : a4 ≤ a5) (h6 : a5 ≤ 1)
    (h7 : a0 + a1 + a2 + a3 + a4 + a5 ≤ 5) :
    smallP6 a0 a1 a2 a3 a4 a5 ≤ 15 / 8 := by
  have g0 : 0 ≤ a0 := h0
  have g1 : 0 ≤ a1 - a0 := sub_nonneg.mpr h1
  have g2 : 0 ≤ a2 - a1 := sub_nonneg.mpr h2
  have g3 : 0 ≤ a3 - a2 := sub_nonneg.mpr h3
  have g4 : 0 ≤ a4 - a3 := sub_nonneg.mpr h4
  have g5 : 0 ≤ a5 - a4 := sub_nonneg.mpr h5
  have g6 : 0 ≤ 1 - a5 := sub_nonneg.mpr h6
  have g7 : 0 ≤ 5 - (a0 + a1 + a2 + a3 + a4 + a5) := sub_nonneg.mpr h7
  unfold smallP6
  linear_combination (1 / 40) * g3 + (1 / 30) * g4 + (1 / 24) * g5 + (1 / 20) * g6 + (1 / 120) * g7 + (1 / 120) * (mul_nonneg g0 g1) + (1 / 60) * (mul_nonneg g0 g2) + (11 / 15) * (mul_nonneg g0 g7) + (89 / 120) * (mul_nonneg g1 g2) + (35 / 24) * (mul_nonneg g1 g3) + (263 / 120) * (mul_nonneg g1 g4) + (117 / 40) * (mul_nonneg g1 g5) + (439 / 120) * (mul_nonneg g1 g6) + (9 / 10) * (mul_nonneg g2 g3) + (109 / 60) * (mul_nonneg g2 g4) + (41 / 15) * (mul_nonneg g2 g5) + (73 / 20) * (mul_nonneg g2 g6) + (19 / 120) * (mul_nonneg g3 g3) + (17 / 12) * (mul_nonneg g3 g4) + (151 / 60) * (mul_nonneg g3 g5) + (217 / 60) * (mul_nonneg g3 g6) + (31 / 60) * (mul_nonneg g4 g4) + (139 / 60) * (mul_nonneg g4 g5) + (18 / 5) * (mul_nonneg g4 g6) + (127 / 120) * (mul_nonneg g5 g5) + (43 / 12) * (mul_nonneg g5 g6) + (107 / 60) * (mul_nonneg g6 g6)

/-- `F3`: the form at `q_U = 27/32` is at most `β₆` on the same polytope. -/
private lemma small_F3_6 {a0 a1 a2 a3 a4 a5 : ℝ} (h0 : 0 ≤ a0) (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a2 ≤ a3) (h4 : a3 ≤ a4) (h5 : a4 ≤ a5) (h6 : a5 ≤ 1)
    (h7 : a0 + a1 + a2 + a3 + a4 + a5 ≤ 5) :
    (27 / 32) * smallP6 a0 a1 a2 a3 a4 a5 + (1 - 27 / 32) * smallH6 a0 a1 a2 a3 a4 a5 ≤
      15 / 8 := by
  have g0 : 0 ≤ a0 := h0
  have g1 : 0 ≤ a1 - a0 := sub_nonneg.mpr h1
  have g2 : 0 ≤ a2 - a1 := sub_nonneg.mpr h2
  have g3 : 0 ≤ a3 - a2 := sub_nonneg.mpr h3
  have g4 : 0 ≤ a4 - a3 := sub_nonneg.mpr h4
  have g5 : 0 ≤ a5 - a4 := sub_nonneg.mpr h5
  have g6 : 0 ≤ 1 - a5 := sub_nonneg.mpr h6
  have g7 : 0 ≤ 5 - (a0 + a1 + a2 + a3 + a4 + a5) := sub_nonneg.mpr h7
  unfold smallP6 smallH6
  linear_combination (17 / 96) * g1 + (43 / 3840) * g2 + (551 / 3840) * g4 + (53 / 120) * g5 + (571 / 960) * g6 + (41 / 960) * g7 + (211 / 960) * (mul_nonneg g0 g1) + (1633 / 3840) * (mul_nonneg g0 g2) + (457 / 960) * (mul_nonneg g0 g3) + (1429 / 3840) * (mul_nonneg g0 g4) + (109 / 960) * (mul_nonneg g0 g5) + (557 / 1920) * (mul_nonneg g0 g7) + (1903 / 3840) * (mul_nonneg g1 g2) + (803 / 960) * (mul_nonneg g1 g3) + (1309 / 1280) * (mul_nonneg g1 g4) + (253 / 240) * (mul_nonneg g1 g5) + (2363 / 1920) * (mul_nonneg g1 g6) + (1903 / 3840) * (mul_nonneg g2 g3) + (803 / 960) * (mul_nonneg g2 g4) + (1309 / 1280) * (mul_nonneg g2 g5) + (1733 / 1280) * (mul_nonneg g2 g6) + (1903 / 3840) * (mul_nonneg g3 g4) + (803 / 960) * (mul_nonneg g3 g5) + (2539 / 1920) * (mul_nonneg g3 g6) + (1903 / 3840) * (mul_nonneg g4 g5) + (4363 / 3840) * (mul_nonneg g4 g6) + (509 / 640) * (mul_nonneg g5 g6) + (1151 / 3840) * (mul_nonneg g6 g6)

/-- The quadratic bound below the tie shell for `n = 6`. -/
private lemma small_cs6_arith {q a0 a1 a2 a3 a4 a5 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℝ}
    (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (h0 : 0 ≤ a0) (h1 : a0 ≤ a1) (h2 : a1 ≤ a2) (h3 : a2 ≤ a3)
    (h4 : a3 ≤ a4) (h5 : a4 ≤ a5) (h6 : a5 ≤ 1) (h7 : a0 + a1 + a2 + a3 + a4 + a5 ≤ 5)
    (t0 : a0 ^ 2 + (x0 ^ 2 + y0 ^ 2) ≤ 1) (t1 : a1 ^ 2 + (x1 ^ 2 + y1 ^ 2) ≤ 1)
    (t2 : a2 ^ 2 + (x2 ^ 2 + y2 ^ 2) ≤ 1) (t3 : a3 ^ 2 + (x3 ^ 2 + y3 ^ 2) ≤ 1)
    (t4 : a4 ^ 2 + (x4 ^ 2 + y4 ^ 2) ≤ 1) (t5 : a5 ^ 2 + (x5 ^ 2 + y5 ^ 2) ≤ 1)
    (hc : 27 / 32 ≤ q ∨ 15 / 4 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) :
    q * smallP6 a0 a1 a2 a3 a4 a5 +
      (1 - q) * (smallP6 x0 x1 x2 x3 x4 x5 + smallP6 y0 y1 y2 y3 y4 y5) ≤ 15 / 8 := by
  have F1 := small_F1_6 h0 h1 h2 h3 h4 h5 h6 h7
  have F3 := small_F3_6 h0 h1 h2 h3 h4 h5 h6 h7
  have hPt : smallP6 x0 x1 x2 x3 x4 x5 + smallP6 y0 y1 y2 y3 y4 y5 ≤
      smallH6 a0 a1 a2 a3 a4 a5 := by
    unfold smallP6 smallH6
    nlinarith [t0, t1, t2, t3, t4, t5, sq_nonneg (x1 + x2 + x3 + x4 + x5),
      sq_nonneg (y1 + y2 + y3 + y4 + y5)]
  refine small_cs_combine (qU := 27 / 32) (by linarith) hq1 (by norm_num) F1 F3 hPt ?_
  rcases hc with h | h
  · exact Or.inl h
  · right
    unfold smallH6
    nlinarith [t0, sq_nonneg x0, sq_nonneg y0]

set_option maxHeartbeats 1000000 in
/-- Below the tie shell, `ℓ ≤ 5`, for `n = 6`. -/
private lemma small_cs6 (a : Fin 6 → ℝ) (t : Fin 6 → Fin 2 → ℝ) {q : ℝ} (hq : 1 / 2 ≤ q)
    (hq1 : q ≤ 1) (ht : ∀ j, a j ^ 2 + (t j 0 ^ 2 + t j 1 ^ 2) ≤ 1) (ha0 : ∀ j, 0 ≤ a j)
    (hmono : Monotone a) (hℓ : ∑ j, a j ≤ 5) :
    sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) ≤ beta 6 := by
  have hY0 (x : Fin 6 → Fin 2) : 0 ≤ sY t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb6 := small_beta6
  have hq0 : 0 ≤ q := by linarith
  by_cases hc : 27 / 32 ≤ q ∨ 15 / 4 ≤ ∑ j, a j ^ 2
  · let Bnd : (Fin 6 → Fin 2) → ℝ := fun x =>
      (q / 2) * (smallCw6 x * sA a x ^ 2) +
        (((1 - q) / 2) * (smallCw6 x * sY t x) + (1 / 2) * smallCm6 x)
    have hpt (x : Fin 6 → Fin 2) :
        Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x) ≤ Bnd x := by
      have h1 := small_cs_point (Z := q * sA a x ^ 2 + (1 - q) * sY t x)
        (add_nonneg (mul_nonneg hq0 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hq1) (hY0 x)))
        (smallCm_pos (∑ j : Fin 5, sgn (x j.succ))) (smallCw_mul (∑ j : Fin 5, sgn (x j.succ)))
      have e : Bnd x = (1 / 2) * (smallCw (∑ j : Fin 5, sgn (x j.succ)) *
          (q * sA a x ^ 2 + (1 - q) * sY t x)) +
          (1 / 2) * smallCm (∑ j : Fin 5, sgn (x j.succ)) := by
        simp only [Bnd, smallCw6, smallCm6]
        ring
      rw [e]
      exact h1
    have hWA : sAvg (fun x => smallCw6 x * sA a x ^ 2) = smallQ6 a := by
      have h1 := small_id_cs6 a
      unfold sAvg
      simp only [sA]
      rw [h1]
      ring
    have hWY : sAvg (fun x => smallCw6 x * sY t x) =
        smallQ6 (fun j => t j 0) + smallQ6 (fun j => t j 1) := by
      have h0 := small_id_cs6 (fun j => t j 0)
      have h1 := small_id_cs6 (fun j => t j 1)
      unfold sAvg
      simp only [sY, sA, mul_add, Finset.sum_add_distrib]
      rw [h0, h1]
      ring
    have hM : sAvg (fun x : Fin 6 → Fin 2 => smallCm6 x) = 15 / 8 := by
      unfold sAvg
      rw [small_id_cm6]
      norm_num
    have hexp : sAvg Bnd = (q / 2) * smallQ6 a +
        (((1 - q) / 2) * (smallQ6 (fun j => t j 0) + smallQ6 (fun j => t j 1)) +
          (1 / 2) * (15 / 8)) := by
      simp only [Bnd, sAvg_add, sAvg_scale]
      rw [hWA, hWY, hM]
    have hℓ' : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 ≤ 5 := by
      simpa only [Fin.sum_univ_six] using hℓ
    have hc' : 27 / 32 ≤ q ∨
        15 / 4 ≤ a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2 + a 5 ^ 2 := by
      simpa only [Fin.sum_univ_six] using hc
    have ha5 : a 5 ≤ 1 := (le_abs_self _).trans (smc_coord_bound (ht 5)).1
    have key := small_cs6_arith hq hq1 (ha0 0) (hmono (by decide : (0 : Fin 6) ≤ 1))
      (hmono (by decide : (1 : Fin 6) ≤ 2)) (hmono (by decide : (2 : Fin 6) ≤ 3))
      (hmono (by decide : (3 : Fin 6) ≤ 4)) (hmono (by decide : (4 : Fin 6) ≤ 5)) ha5 hℓ'
      (ht 0) (ht 1) (ht 2) (ht 3) (ht 4) (ht 5) hc'
    have key' : q * smallQ6 a + (1 - q) * (smallQ6 (fun j => t j 0) + smallQ6 (fun j => t j 1)) ≤
        15 / 8 := by
      rw [smallQ6_eq a, smallQ6_eq (fun j => t j 0), smallQ6_eq (fun j => t j 1)]
      exact key
    calc sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x))
        ≤ sAvg Bnd := sAvg_mono hpt
      _ ≤ beta 6 := by
        rw [hexp, hb6]
        linarith
  · have hc1 : q < 27 / 32 := lt_of_not_ge fun h => hc (Or.inl h)
    have hc2 : ∑ j, a j ^ 2 < 15 / 4 := lt_of_not_ge fun h => hc (Or.inr h)
    have hE : sAvg (sY t) ≤ ((6 : ℕ) : ℝ) - ∑ j, a j ^ 2 := smc_Y_le a t ht
    have hv : (1 - q) * ((6 : ℕ) : ℝ) + (2 * q - 1) * ∑ j, a j ^ 2 ≤ beta 6 ^ 2 := by
      rw [hb6]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hc2.le (by linarith : (0 : ℝ) ≤ 2 * q - 1)]
    exact smc_jensen_direct (sA a) (sY t) hq hq1 (by rw [hb6]; norm_num) hv (signMean_sq a)
      hY0 hE

set_option maxHeartbeats 2000000 in
/-- The tie shell `5 ≤ ℓ < 6` for `n = 6`. -/
private lemma small_tie6 (a : Fin 6 → ℝ) (t : Fin 6 → Fin 2 → ℝ) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hlo : 5 ≤ ∑ j, |a j|) (hhi : ∑ j, |a j| < 6) (hbq : beta 6 ^ 2 ≤ q * 6)
    (hCS : (∑ j, |a j|) ^ 2 ≤ 6 * ∑ j, a j ^ 2)
    (hE : sAvg (sY t) ≤ (6 : ℝ) - ∑ j, a j ^ 2) :
    sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x)) ≤ beta 6 := by
  have habs : ∀ j, |a j| = a j := fun j => abs_of_nonneg (ha0 j)
  simp only [habs] at hlo hhi hCS
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = ∑ j, a j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, a j ^ 2 := ⟨_, rfl⟩
  rw [← hℓ] at hlo hhi hCS
  rw [← hW] at hCS hE
  obtain ⟨h, hh⟩ : ∃ h, h = 6 - ℓ := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hℓh : ℓ = 6 - h := by linarith
  -- `Σ (1 - a_j)² ≤ h²`
  have hG : W ≤ 6 - 2 * h + h ^ 2 := by
    have he : ∑ i, (1 - a i) = h := by
      rw [Finset.sum_sub_distrib, ← hℓ, hh]
      simp
    have hd : ∀ j, 1 - a j ≤ h := by
      intro j
      have hs : (1 - a j) ≤ ∑ i, (1 - a i) :=
        Finset.single_le_sum (f := fun i => 1 - a i) (fun i _ => by linarith [ha1 i])
          (Finset.mem_univ j)
      linarith
    have hsq : ∑ j, (1 - a j) ^ 2 ≤ ∑ j, h * (1 - a j) :=
      Finset.sum_le_sum fun j _ => by
        have h1 := hd j
        have h2 := ha1 j
        nlinarith
    have e1 : ∑ j, (1 - a j) ^ 2 = 6 - 2 * ℓ + W := by
      have hx : ∀ j, (1 - a j) ^ 2 = 1 - 2 * a j + a j ^ 2 := fun j => by ring
      simp only [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hℓ, ← hW]
      simp
    have e2 : ∑ j, h * (1 - a j) = h * h := by
      rw [← Finset.mul_sum, he]
    rw [e1, e2] at hsq
    nlinarith
  set u := (1 - q) / q with hu
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hq1) hq.le
  have hqu : q * u = 1 - q := by rw [hu]; field_simp
  let S : (Fin 6 → Fin 2) → ℝ := fun x => ∑ j, sgn (x j)
  let Bnd : (Fin 6 → Fin 2) → ℝ := fun x =>
    (1 / (2 * h)) * (smallI x * sA a x ^ 2) +
      ((u / (2 * h)) * (smallI x * sY t x) +
        ((h / 2) * smallI x +
          (smallSg (S x) * sA a x +
            ((u / (2 * (2 - h))) * sY t x + (-(u / (2 * (2 - h)))) * (smallI x * sY t x)))))
  have hY0 (x : Fin 6 → Fin 2) : 0 ≤ sY t x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpt (x : Fin 6 → Fin 2) : Real.sqrt (sA a x ^ 2 + u * sY t x) ≤ Bnd x := by
    have hdev : |sA a x - S x| ≤ h := by
      have h1 := small_dev a x ha0 ha1
      simp only [habs, Nat.cast_ofNat] at h1
      rw [hh, hℓ]
      exact h1
    have hP := small_tie_point hh0 hh1 hu0 (hY0 x) (small_parity6 x) hdev
    by_cases h0 : S x = 0
    · have hI : smallI x = 1 := by
        simp only [smallI]
        rw [if_pos (show (∑ j, sgn (x j)) = 0 from h0)]
      have hs : smallSg (S x) = 0 := by simp [smallSg, h0]
      rw [if_pos h0] at hP
      simp only [Bnd, hI, hs]
      have e : (1 / (2 * h)) * (1 * sA a x ^ 2) + ((u / (2 * h)) * (1 * sY t x) + ((h / 2) * 1 +
          (0 * sA a x + ((u / (2 * (2 - h))) * sY t x + (-(u / (2 * (2 - h)))) * (1 * sY t x)))))
          = (sA a x ^ 2 + u * sY t x) / (2 * h) + h / 2 := by
        ring
      rw [e]
      exact hP
    · have hI : smallI x = 0 := by
        simp only [smallI]
        rw [if_neg (show ¬ (∑ j, sgn (x j)) = 0 from h0)]
      rw [if_neg h0] at hP
      have h2 : 2 ≤ |S x| := (small_parity6 x).resolve_left h0
      have hdv := abs_le.mp hdev
      have habsA : |sA a x| = smallSg (S x) * sA a x := by
        rcases le_or_gt 0 (S x) with hS | hS
        · have hS2 : 2 ≤ S x := by rwa [abs_of_nonneg hS] at h2
          have hpos : 0 < S x := by linarith
          have hA : 0 ≤ sA a x := by linarith [hdv.1]
          rw [abs_of_nonneg hA]
          simp [smallSg, hpos]
        · have hS2 : 2 ≤ -S x := by rwa [abs_of_neg hS] at h2
          have hnp : ¬ 0 < S x := by linarith
          have hA : sA a x ≤ 0 := by linarith [hdv.2]
          rw [abs_of_nonpos hA]
          simp [smallSg, hnp, hS]
      simp only [Bnd, hI]
      rw [habsA] at hP
      have e : (1 / (2 * h)) * (0 * sA a x ^ 2) + ((u / (2 * h)) * (0 * sY t x) + ((h / 2) * 0 +
          (smallSg (S x) * sA a x + ((u / (2 * (2 - h))) * sY t x +
            (-(u / (2 * (2 - h)))) * (0 * sY t x)))))
          = smallSg (S x) * sA a x + u * sY t x / (2 * (2 - h)) := by
        ring
      rw [e]
      exact hP
  -- the averages
  have hsq (b : Fin 6 → ℝ) : sAvg (fun x => sA b x ^ 2) = ∑ j, b j ^ 2 := signMean_sq b
  have hT : sAvg (sY t) = (∑ j, t j 0 ^ 2) + ∑ j, t j 1 ^ 2 := by
    unfold sY
    rw [sAvg_add, hsq, hsq]
  have hV : sAvg (fun x => smallI x * sA a x ^ 2) = (4 / 64) * (6 * W - ℓ ^ 2) := by
    have h1 := small_id_tie6 a
    unfold sAvg
    simp only [sA]
    rw [h1, ← hℓ, ← hW]
    ring
  have hN : sAvg (fun x : Fin 6 → Fin 2 => smallI x) = 20 / 64 := by
    unfold sAvg
    rw [small_id_count6]
    norm_num
  have hSg : sAvg (fun x => smallSg (S x) * sA a x) = (20 / 64) * ℓ := by
    have h1 := small_id_sign6 a
    unfold sAvg
    simp only [sA, S]
    rw [h1, ← hℓ]
    ring
  have hZ : sAvg (fun x => smallI x * sY t x) = (4 / 64) *
      ((6 * ∑ j, t j 0 ^ 2 - (∑ j, t j 0) ^ 2) + (6 * ∑ j, t j 1 ^ 2 - (∑ j, t j 1) ^ 2)) := by
    have h0 := small_id_tie6 (fun j => t j 0)
    have h1 := small_id_tie6 (fun j => t j 1)
    unfold sAvg
    simp only [sY, sA, mul_add, Finset.sum_add_distrib]
    rw [h0, h1]
    ring
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = sAvg (fun x => smallI x * sY t x) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = sAvg (sY t) := ⟨_, rfl⟩
  have hZle : Z ≤ (3 / 8) * T := by
    rw [hZd, hZ, hTd, hT]
    linarith [sq_nonneg (∑ j, t j 0), sq_nonneg (∑ j, t j 1)]
  have hT' : T ≤ 6 - W := by
    rw [hTd]
    exact hE
  have hexp : sAvg Bnd = (1 / (2 * h)) * ((4 / 64) * (6 * W - ℓ ^ 2)) + ((u / (2 * h)) * Z +
      ((h / 2) * (20 / 64) + ((20 / 64) * ℓ + ((u / (2 * (2 - h))) * T +
        (-(u / (2 * (2 - h)))) * Z)))) := by
    simp only [Bnd, sAvg_add, sAvg_scale]
    rw [hV, hN, hSg, ← hZd, ← hTd]
  have hu1 : u ≤ 53 / 75 := by
    by_contra hc
    have hc' : 53 / 75 < u := lt_of_not_ge hc
    have h1 := mul_lt_mul_of_pos_left hc' hq
    rw [small_beta6] at hbq
    nlinarith [hqu, h1, hbq]
  have hfin : 0 ≤ (6 : ℝ) * (2 - h) * u * (2 * (3539 / 5088) - 2 * (3 / 8) - (1 - 2 * (3 / 8)) * h) -
      (6 - 1) * (u * ((3 / 8) * h * (2 - h) + (1 - (3 / 8)) * h ^ 2) - (3 / 8) * h * (2 - h)) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hh0.le) (by linarith : (0 : ℝ) ≤ 2 - h),
      mul_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hh1)) (by linarith : (0 : ℝ) ≤ 3262 + 1019 * h)]
  have hA := small_tie_arith (N := 6) (α := 3 / 8) (cV := 4 / 64) (pN := 20 / 64) (β := 15 / 8)
    (g := 3539 / 5088) hh0 hh1 hℓh (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hG hCS hT' hZle hu0 hfin
  have hB : sAvg Bnd ≤ beta 6 + u / (2 * (2544 / 3539)) := by
    rw [hexp, small_beta6]
    have e : u / (2 * (2544 / 3539 : ℝ)) = (3539 / 5088) * u := by ring
    rw [e]
    exact hA
  have hb6 := small_beta6
  have hc : (beta 6 + Real.sqrt 6) / (2 * beta 6 ^ 2) ≤ 2544 / 3539 := by
    have hs : Real.sqrt 6 ≤ 49 / 20 := by
      have h1 := Real.sqrt_le_sqrt (show (6 : ℝ) ≤ (49 / 20) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 20)] at h1
    rw [hb6, div_le_iff₀ (by norm_num)]
    linarith
  calc sAvg (fun x => Real.sqrt (q * sA a x ^ 2 + (1 - q) * sY t x))
      = sAvg (fun x => Real.sqrt q * Real.sqrt (sA a x ^ 2 + u * sY t x)) := by
        congr 1
        funext x
        rw [show q * sA a x ^ 2 + (1 - q) * sY t x = q * (sA a x ^ 2 + u * sY t x) by
          rw [mul_add, ← mul_assoc, hqu], Real.sqrt_mul hq.le]
    _ = Real.sqrt q * sAvg (fun x => Real.sqrt (sA a x ^ 2 + u * sY t x)) := sAvg_scale _ _
    _ ≤ Real.sqrt q * sAvg Bnd :=
        mul_le_mul_of_nonneg_left (sAvg_mono hpt) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt q * (beta 6 + u / (2 * (2544 / 3539))) :=
        mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
    _ ≤ beta 6 := by
      rw [hb6] at hbq hc ⊢
      have hfin2 := smc_finish (B := (15 / 8 : ℝ)) (N := 6) (q := q) (c := 2544 / 3539)
        (by norm_num) (by norm_num) hq hq1 hbq hc
      rw [hu]
      exact hfin2

/-- **The vector inequality for `n = 6`.** -/
theorem ellipsoidBound_6 : EllipsoidBound 6 := by
  have hb : ((6 : ℕ) : ℝ) ≤ 2 * beta 6 ^ 2 := by
    rw [small_beta6]
    norm_num
  refine small_main_cs (by norm_num) hb ?_ ?_
  · intro q a t hq hq1 ht ha0 hmono hl
    have habs : ∀ j, |a j| = a j := fun j => abs_of_nonneg (ha0 j)
    simp only [habs, Nat.cast_ofNat] at hl
    exact small_cs6 a t hq hq1 ht ha0 hmono (by linarith)
  · intro q a t hq hq1 ha0 ha1 hlo hhi hbq hCS hE
    simp only [Nat.cast_ofNat] at hlo hhi hbq hCS hE
    exact small_tie6 a t hq hq1 ha0 ha1 (by linarith) hhi hbq hCS hE

end QuantumRAC
