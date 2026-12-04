import QuantumRACSharing.Cert
import QuantumRACSharing.CertQ

/-!
# Soundness of the rational endpoint checks (layer L3)

`certOK n c = true` (a kernel computation over `ℚ`) implies `SmoothCert n c`.
-/

namespace QuantumRAC


open scoped BigOperators

lemma rowFrom_eq (k : ℕ) : ∀ (r j : ℕ), j + r ≤ k + 1 →
    rowFrom k r j (k.choose j) = (List.range r).map (fun i => k.choose (j + i)) := by
  intro r
  induction r with
  | zero =>
    intro j _
    simp [rowFrom]
  | succ r ih =>
    intro j hj
    have hc : k.choose j * (k - j) / (j + 1) = k.choose (j + 1) := by
      rw [← Nat.choose_succ_right_eq]
      first
      | exact Nat.mul_div_cancel _ (Nat.succ_pos j)
      | simp
    have hr : List.range (r + 1) = 0 :: (List.range r).map Nat.succ :=
      List.range_succ_eq_map
    rw [rowFrom, hc, ih (j + 1) (by omega), hr]
    simp [List.map_map, Function.comp_def, Nat.succ_eq_add_one, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]

lemma binomRow_getD {k j : ℕ} (hj : j ≤ k) : (binomRow k).getD j 0 = k.choose j := by
  have he : binomRow k = (List.range (k + 1)).map (fun i => k.choose i) := by
    simpa [binomRow] using rowFrom_eq k (k + 1) 0 (by omega)
  have hi : j < ((List.range (k + 1)).map (fun i => k.choose i)).length := by
    simpa using Nat.lt_succ_of_le hj
  rw [he]
  calc
    _ = ((List.range (k + 1)).map (fun i => k.choose i))[j] := by
      first
      | apply List.getD_eq_getElem <;> assumption
      | rw [List.getD, List.getElem?_eq_getElem hi] <;> rfl
    _ = _ := by simp

lemma betaQ_cast {n : ℕ} (hn : 0 < n) : ((betaQ n : ℚ) : ℝ) = beta n := by
  have hj : (n - 1) / 2 ≤ n - 1 := Nat.div_le_self _ _
  rw [betaQ, binomRow_getD hj, beta, sum_abs_sgn n hn]
  push_cast <;> ring

lemma smoothQ_cast (t z : ℚ) : ((smoothQ t z : ℚ) : ℝ) = smooth t z := by
  unfold smoothQ smooth
  first
  | push_cast <;> rfl
  | simp [Rat.cast_max, Rat.cast_abs]

private lemma cert_cast_range_sum (r : ℕ) (f : ℕ → ℚ) :
    (((List.range r).map f).sum : ℝ) = ∑ j ∈ Finset.range r, (f j : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, Rat.cast_add, ih,
      Finset.sum_range_succ] <;> simp

lemma cellSum_cast (k : ℕ) (t w : ℚ) :
    ((cellSum k t w : ℚ) : ℝ) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * smooth t (2 * j - k + w) := by
  rw [cellSum, cert_cast_range_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [binomRow_getD hj', Rat.cast_mul, smoothQ_cast] <;> push_cast <;> rfl

private lemma cert_signExp_neg (k : ℕ) (f : ℝ → ℝ) :
    signExp (fun z => f (-z)) k = signExp f k := by
  induction k generalizing f with
  | zero => simp [signExp]
  | succ k ih =>
    change (signExp (fun z => f (-(z + 1))) k + signExp (fun z => f (-(z - 1))) k) / 2 =
      (signExp (fun z => f (z + 1)) k + signExp (fun z => f (z - 1)) k) / 2
    have hp : (fun z : ℝ => f (-(z + 1))) = (fun z => f (-z - 1)) := by
      funext z
      exact congrArg f (by ring)
    have hm : (fun z : ℝ => f (-(z - 1))) = (fun z => f (-z + 1)) := by
      funext z
      exact congrArg f (by ring)
    rw [hp, hm, ih (fun z => f (z - 1)), ih (fun z => f (z + 1))] <;> ring

/-- `E f_t(S_k + w s) = 2⁻ᵏ Σ_j C(k, j) f_t(2j − k + w)` (the two shifts agree by symmetry). -/
lemma vertexExp_smooth (t : ℝ) (k : ℕ) (w : ℝ) :
    vertexExp (smooth t) k w =
      (1 / 2 ^ k) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * smooth t (2 * j - k + w) := by
  have hf : (fun z : ℝ => smooth t (z - w)) = (fun z => smooth t (-z + w)) := by
    funext z
    calc
      smooth t (z - w) = smooth t (-(z - w)) := (smooth_neg t _).symm
      _ = _ := congrArg (smooth t) (by ring)
  have he : signExp (fun z => smooth t (z - w)) k = signExp (fun z => smooth t (z + w)) k := by
    rw [hf]
    exact cert_signExp_neg k (fun z => smooth t (z + w))
  calc
    vertexExp (smooth t) k w = signExp (fun z => smooth t (z + w)) k := by
      rw [vertexExp, he] <;> ring
    _ = _ := signExp_eq_sum (fun z => smooth t (z + w)) k

/-- On a cell the vertex value with the tangent smoothing level is convex in `ℓ`. -/
lemma cell_convexOn (n k : ℕ) (hn : 0 < n) {c m l r : ℝ} (hc : 0 ≤ c)
    (hT : ∀ ℓ ∈ Set.Icc l r, 0 ≤ c * (n + (m ^ 2 - 2 * m * ℓ) / n)) :
    ConvexOn ℝ (Set.Icc l r) (fun ℓ => (1 / 2 ^ k) * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * smooth (c * (n + (m ^ 2 - 2 * m * ℓ) / n)) (2 * j - k + (ℓ - k))) := by
  let T (u : ℝ) := c * (n + (m ^ 2 - 2 * m * u) / n)
  let A (j : ℕ) (u : ℝ) := 2 * j - k + (u - k)
  let F (u : ℝ) (j : ℕ) := (k.choose j : ℝ) * smooth (T u) (A j u)
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  change (1 / (2 : ℝ) ^ k) * (∑ j ∈ Finset.range (k + 1), F (a * x + b * y) j) ≤
    a * ((1 / 2 ^ k) * ∑ j ∈ Finset.range (k + 1), F x j) +
    b * ((1 / 2 ^ k) * ∑ j ∈ Finset.range (k + 1), F y j)
  have hb' : b = 1 - a := by linarith only [hab]
  have ha' : a ≤ 1 := by linarith only [hab, hb]
  have ht : T (a * x + b * y) = a * T x + (1 - a) * T y := by
    rw [hb']
    dsimp only [T]
    ring
  have hz (j : ℕ) : A j (a * x + b * y) = a * A j x + (1 - a) * A j y := by
    rw [hb']
    dsimp only [A]
    ring
  have hF (j : ℕ) : F (a * x + b * y) j ≤ a * F x j + b * F y j := by
    have hs := smooth_convex (t := T x) (t' := T y) (z := A j x) (z' := A j y)
      (θ := a) (hT x hx) (hT y hy) ha ha'
    rw [← ht, ← hz j] at hs
    calc
      F (a * x + b * y) j ≤ (k.choose j : ℝ) *
          (a * smooth (T x) (A j x) + (1 - a) * smooth (T y) (A j y)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = a * F x j + b * F y j := by
        rw [hb']
        dsimp only [F]
        ring
  calc
    _ ≤ (1 / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (k + 1), (a * F x j + b * F y j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hF j) (by positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

private lemma cert_lower_bound {n : ℕ} (hn : 0 < n) {B c : ℚ} (hB : (B : ℝ) = beta n)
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

private lemma cert_tangent_bounds {N c m x : ℝ} (hN : 0 < N) (hc : 0 ≤ c)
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

private lemma certQ_endpoint {k : ℕ} {t w B : ℚ} (h : cellSum k t w ≤ 2 ^ k * B) :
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

private lemma cert_interval_bound {f : ℝ → ℝ} {l r x B : ℝ}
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

theorem smoothCert_of_certOK {n : ℕ} (hn : 0 < n) {c : ℚ} (h : certOK n c = true) :
    SmoothCert n (c : ℝ) := by
  classical
  let B := betaQ n
  let D := B ^ 2
  have checks : 0 ≤ 2 * D * c - B ∧ (n : ℚ) ≤ (2 * D * c - B) ^ 2 ∧
      ∀ k : ℕ, k < n → cellOK n c D B k = true := by
    simpa only [certOK, D, B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, and_assoc] using h
  have hB : (B : ℝ) = beta n := betaQ_cast hn
  have hD : (D : ℝ) = beta n ^ 2 := by
    change ((B ^ 2 : ℚ) : ℝ) = _
    rw [Rat.cast_pow, hB]
  have hbound := cert_lower_bound hn hB (c := c) checks.1 checks.2.1
  have hβ := beta_pos hn
  have hc : 0 ≤ (c : ℝ) :=
    (show 0 ≤ (beta n + Real.sqrt n) / (2 * beta n ^ 2) by positivity).trans hbound
  refine ⟨hbound, ?_⟩
  intro x hBx hxn
  let k := ⌊x⌋₊
  have hx0 : 0 ≤ x := (sq_nonneg (beta n)).trans hBx.le
  have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hxk : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hkn : k < n := by exact_mod_cast (lt_of_le_of_lt hkx hxn)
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
      using checks.2.2 k hkn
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
    have he := certQ_endpoint hu
    unfold tangentQ at he
    push_cast at he
    simpa only [G, T, hB] using he
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hT (u : ℝ) (hu : u ∈ Set.Icc (l : ℝ) (r : ℝ)) : 0 ≤ T u := by
    have ht := cert_tangent_bounds (m := (m : ℝ)) hn' hc (hl0.trans hu.1) (hu.2.trans hrn)
    exact ht.1.trans ht.2
  have hconv : ConvexOn ℝ (Set.Icc (l : ℝ) (r : ℝ)) G :=
    cell_convexOn n k hn (c := (c : ℝ)) (m := (m : ℝ)) hc hT
  let s := (c : ℝ) * (n - x ^ 2 / n)
  have hs : 0 ≤ s ∧ s ≤ T x := cert_tangent_bounds (m := (m : ℝ)) hn' hc hx0 hxn.le
  change vertexExp (smooth s) k (x - k) ≤ beta n
  calc
    vertexExp (smooth s) k (x - k) ≤ G x := by
      rw [vertexExp_smooth]
      dsimp only [G]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (smooth_mono hs.1 hs.2 _) (by positivity)
    _ ≤ beta n := cert_interval_bound hconv hlx hxr (hend l hends.1) (hend r hends.2)


end QuantumRAC
