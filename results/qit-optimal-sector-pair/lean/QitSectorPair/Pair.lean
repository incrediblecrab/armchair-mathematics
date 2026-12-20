import QitSectorPair.Defs

/-!
# Two-target sector selection, arXiv:2612.18264, Section VIII-B: Theorems C and D

* Theorem C (`thmC_67`, `thmC_100`): at (d, k) = (67, 3) and (100, 3), in the paper's simplex programme Eq. (38)
  over all partitions of 5, the optimum value is attained by a mixture of (3,2) and (2,2,1), and every probability
  vector with positive weight outside {(3,2), (2,2,1)}, or supported on {column (1⁵), balanced (2,2,1)}, falls
  strictly short. `not_factsC_66` shows only that no certificate of this form exists at d = 66; it does not identify
  the optimum there. Uniqueness of the weight on the pair is not formalized.
* Theorem D (`thmD1`, `thmD2`): for k = 1 (every d ≥ 3) and k = 2 (every d ≥ 4), the hypotheses of the paper's
  Theorem 11(2) for the column and the balanced sector hold: the interior condition of Eq. (78) and Σ_β q^β_λ/t_β ≤ 1
  for every partition λ. That the pair is then optimal is the paper's Theorem 11(2), not formalized here.

The paper's Theorem 8 (F_opt(d, k, 2) = max FsG, Eq. (38); equivalently Eq. (39)) is used as given and is not proved
here. Formalized by Claude Opus 5.5.
-/

namespace QIT

/-! ### Theorem C (generic in d): N = k + 2 = 5, the optimum is the pair (3,2) + (2,2,1), off the column–balanced segment

Simplex formulation, Eq. (38): `F(μ) = (√(Σ_λ μ_λ q_λ^(2)) + √(Σ_λ μ_λ q_λ^(1,1)))²` over probability vectors μ on the
partitions of 5 (for `d ≥ 5` all seven have at most `d` rows). Given a candidate dual `t = (t₁, t₂)` and value `F`,
`FactsC d t₁ t₂ F` collects finitely many rational facts; the kernel decides them for concrete data, and the theorems
below derive the real-number statements from them. The stationary weight θ on (2,2,1) and the ratio `r = √X*/√Y*`
are computed in the file from the q-coordinates, not supplied. -/

/-- Partitions of 5 with at most `d ≥ 5` rows are exactly `parts5`. -/
theorem parts5_spec_d (d : ℕ) (hd : 5 ≤ d) : ∀ l, IsPartH d 5 l ↔ l ∈ parts5 := by
  intro l
  constructor
  · intro h
    obtain ⟨_, hp, hpos, hs⟩ := h
    exact (parts5_spec.1 l).1 ⟨by have := length_le_sum l hpos; omega, hp, hpos, hs⟩
  · intro h
    obtain ⟨_, hp, hpos, hs⟩ := (parts5_spec.1 l).2 h
    exact ⟨by have := length_le_sum l hpos; omega, hp, hpos, hs⟩

/-- Row sum of the reciprocal programme (39). -/
def rowG (d : ℕ) (t1 t2 : ℚ) (l : List ℕ) : ℚ := qH2 d l / t1 + qH11 d l / t2

/-- Stationary weight on (2,2,1) along the segment from (3,2) (point 1) to (2,2,1) (point 2), δ = point2 − point1:
`θ = (δy² x₁ − δx² y₁)/(δx δy (δx − δy))`. -/
def thetaG (d : ℕ) : ℚ :=
  let x1 := qH2 d [3, 2]; let y1 := qH11 d [3, 2]
  let dx := qH2 d [2, 2, 1] - x1; let dy := qH11 d [2, 2, 1] - y1
  (dy * dy * x1 - dx * dx * y1) / (dx * dy * (dx - dy))

def XstarG (d : ℕ) : ℚ := thetaG d * qH2 d [2, 2, 1] + (1 - thetaG d) * qH2 d [3, 2]
def YstarG (d : ℕ) : ℚ := thetaG d * qH11 d [2, 2, 1] + (1 - thetaG d) * qH11 d [3, 2]
/-- `r = −δx/δy`, the ratio `√X*/√Y*` at the stationary point. -/
def rG (d : ℕ) : ℚ := (qH2 d [3, 2] - qH2 d [2, 2, 1]) / (qH11 d [2, 2, 1] - qH11 d [3, 2])

/-- The finitely many rational facts behind Theorem C at `(d, t₁, t₂, F)`. -/
abbrev FactsC (d : ℕ) (t1 t2 F : ℚ) : Prop :=
  5 ≤ d ∧ 0 < t1 ∧ 0 < t2 ∧ t1 + t2 = F ∧
  (∀ l ∈ parts5, 0 ≤ qH2 d l ∧ 0 ≤ qH11 d l ∧ rowG d t1 t2 l ≤ 1) ∧
  rowG d t1 t2 [3, 2] = 1 ∧ rowG d t1 t2 [2, 2, 1] = 1 ∧
  (∀ l ∈ parts5, l ≠ [3, 2] → l ≠ [2, 2, 1] → rowG d t1 t2 l < 1) ∧
  0 ≤ thetaG d ∧ thetaG d ≤ 1 ∧ XstarG d = rG d * rG d * YstarG d ∧ 0 ≤ rG d ∧
  (rG d + 1) * (rG d + 1) * YstarG d = F ∧ 0 ≤ YstarG d ∧
  t2 * t2 * qH2 d [2, 2, 1] ≠ t1 * t1 * qH11 d [2, 2, 1]

theorem sum_nonneg_mul : ∀ (L : List (List ℕ)) (μ a : List ℕ → ℝ), (∀ l ∈ L, 0 ≤ μ l) → (∀ l ∈ L, 0 ≤ a l) →
    0 ≤ (L.map fun l => μ l * a l).sum
  | [], _, _, _, _ => by simp
  | l :: L, μ, a, hμ, ha => by
      simp only [List.map_cons, List.sum_cons]
      have h1 := mul_nonneg (hμ l (by simp)) (ha l (by simp))
      have h2 := sum_nonneg_mul L μ a (fun x hx => hμ x (by simp [hx])) (fun x hx => ha x (by simp [hx]))
      linarith

theorem sum_mul_le : ∀ (L : List (List ℕ)) (μ R : List ℕ → ℝ), (∀ l ∈ L, 0 ≤ μ l) → (∀ l ∈ L, R l ≤ 1) →
    (L.map fun l => μ l * R l).sum ≤ (L.map μ).sum
  | [], _, _, _, _ => by simp
  | l :: L, μ, R, hμ, hR => by
      simp only [List.map_cons, List.sum_cons]
      have h1 : μ l * R l ≤ μ l := mul_le_of_le_one_right (hμ l (by simp)) (hR l (by simp))
      have h2 := sum_mul_le L μ R (fun x hx => hμ x (by simp [hx])) (fun x hx => hR x (by simp [hx]))
      linarith

theorem sum_mul_lt : ∀ (L : List (List ℕ)) (μ R : List ℕ → ℝ), (∀ l ∈ L, 0 ≤ μ l) → (∀ l ∈ L, R l ≤ 1) →
    ∀ l0 ∈ L, 0 < μ l0 → R l0 < 1 → (L.map fun l => μ l * R l).sum < (L.map μ).sum
  | [], _, _, _, _, _, h0, _, _ => by simp at h0
  | l :: L, μ, R, hμ, hR, l0, h0, hp, hr => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 h0 with h | h0'
      · rw [h] at hp hr
        have h1 : μ l * R l < μ l := mul_lt_of_lt_one_right hp hr
        have h2 := sum_mul_le L μ R (fun x hx => hμ x (by simp [hx])) (fun x hx => hR x (by simp [hx]))
        linarith
      · have h1 : μ l * R l ≤ μ l := mul_le_of_le_one_right (hμ l (by simp)) (hR l (by simp))
        have h2 := sum_mul_lt L μ R (fun x hx => hμ x (by simp [hx])) (fun x hx => hR x (by simp [hx])) l0 h0' hp hr
        linarith

theorem sum_lin : ∀ (L : List (List ℕ)) (μ a b : List ℕ → ℝ) (t1 t2 : ℝ),
    (L.map fun l => μ l * a l).sum / t1 + (L.map fun l => μ l * b l).sum / t2 =
      (L.map fun l => μ l * (a l / t1 + b l / t2)).sum
  | [], _, _, _, _, _ => by simp
  | l :: L, μ, a, b, t1, t2 => by
      simp only [List.map_cons, List.sum_cons]
      rw [← sum_lin L μ a b t1 t2]
      ring

/-- Cauchy–Schwarz in the form used by the reciprocal certificate. -/
theorem cs_id (u v t1 t2 : ℝ) (h1 : t1 ≠ 0) (h2 : t2 ≠ 0) :
    (u + v) ^ 2 = (t1 + t2) * (u ^ 2 / t1 + v ^ 2 / t2) - (t2 * u - t1 * v) ^ 2 / (t1 * t2) := by
  field_simp
  ring

noncomputable def XsG (d : ℕ) (μ : List ℕ → ℝ) : ℝ := (parts5.map fun l => μ l * (qH2 d l : ℝ)).sum
noncomputable def YsG (d : ℕ) (μ : List ℕ → ℝ) : ℝ := (parts5.map fun l => μ l * (qH11 d l : ℝ)).sum
/-- `F(μ)` in the simplex formulation (38). -/
noncomputable def FsG (d : ℕ) (μ : List ℕ → ℝ) : ℝ := (Real.sqrt (XsG d μ) + Real.sqrt (YsG d μ)) ^ 2

theorem rowG_real (d : ℕ) (t1 t2 : ℚ) (l : List ℕ) (h : rowG d t1 t2 l ≤ 1) :
    (qH2 d l : ℝ) / (t1 : ℝ) + (qH11 d l : ℝ) / (t2 : ℝ) ≤ 1 := by
  have h' : ((rowG d t1 t2 l : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast h
  simp only [rowG, Rat.cast_add, Rat.cast_div, Rat.cast_one] at h'
  exact h'

theorem rowG_real_lt (d : ℕ) (t1 t2 : ℚ) (l : List ℕ) (h : rowG d t1 t2 l < 1) :
    (qH2 d l : ℝ) / (t1 : ℝ) + (qH11 d l : ℝ) / (t2 : ℝ) < 1 := by
  have h' : ((rowG d t1 t2 l : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by exact_mod_cast h
  simp only [rowG, Rat.cast_add, Rat.cast_div, Rat.cast_one] at h'
  exact h'

theorem FsG_decomp (d : ℕ) (t1 t2 F : ℚ) (hf : FactsC d t1 t2 F) (μ : List ℕ → ℝ) (hμ : ∀ l ∈ parts5, 0 ≤ μ l) :
    0 ≤ XsG d μ ∧ 0 ≤ YsG d μ ∧
    FsG d μ = ((t1 : ℝ) + t2) * (XsG d μ / t1 + YsG d μ / t2) -
      ((t2 : ℝ) * Real.sqrt (XsG d μ) - t1 * Real.sqrt (YsG d μ)) ^ 2 / ((t1 : ℝ) * t2) := by
  obtain ⟨_, ht1, ht2, _, hrows, _⟩ := id hf
  have ht1' : (0 : ℝ) < t1 := by exact_mod_cast ht1
  have ht2' : (0 : ℝ) < t2 := by exact_mod_cast ht2
  have hX : 0 ≤ XsG d μ := by
    unfold XsG; exact sum_nonneg_mul parts5 μ _ hμ (fun l hl => by exact_mod_cast (hrows l hl).1)
  have hY : 0 ≤ YsG d μ := by
    unfold YsG; exact sum_nonneg_mul parts5 μ _ hμ (fun l hl => by exact_mod_cast (hrows l hl).2.1)
  refine ⟨hX, hY, ?_⟩
  have hid := cs_id (Real.sqrt (XsG d μ)) (Real.sqrt (YsG d μ)) t1 t2 ht1'.ne' ht2'.ne'
  rw [Real.sq_sqrt hX, Real.sq_sqrt hY] at hid
  unfold FsG
  exact hid

/-- **Theorem C (ii), generic.** Every probability vector μ on the partitions of 5 has `F(μ) ≤ F`. -/
theorem thmCG_upper (d : ℕ) (t1 t2 F : ℚ) (hf : FactsC d t1 t2 F) (μ : List ℕ → ℝ)
    (hμ : ∀ l ∈ parts5, 0 ≤ μ l) (hsum : (parts5.map μ).sum = 1) : FsG d μ ≤ (F : ℝ) := by
  obtain ⟨_, ht1, ht2, htF, hrows, _⟩ := id hf
  have ht1' : (0 : ℝ) < t1 := by exact_mod_cast ht1
  have ht2' : (0 : ℝ) < t2 := by exact_mod_cast ht2
  obtain ⟨_, _, hF⟩ := FsG_decomp d t1 t2 F hf μ hμ
  have hRS : XsG d μ / t1 + YsG d μ / t2 ≤ 1 := by
    unfold XsG YsG
    rw [sum_lin]
    exact le_trans (sum_mul_le parts5 μ _ hμ (fun l hl => rowG_real d t1 t2 l (hrows l hl).2.2)) hsum.le
  have hFr : ((F : ℚ) : ℝ) = (t1 : ℝ) + t2 := by rw [← htF, Rat.cast_add]
  rw [hF, hFr]
  have hsq : 0 ≤ ((t2 : ℝ) * Real.sqrt (XsG d μ) - t1 * Real.sqrt (YsG d μ)) ^ 2 / ((t1 : ℝ) * t2) :=
    div_nonneg (sq_nonneg _) (mul_pos ht1' ht2').le
  have hm := mul_le_mul_of_nonneg_left hRS (by linarith : (0 : ℝ) ≤ t1 + t2)
  linarith

/-- The mixture `μ* = θ·(2,2,1) + (1 − θ)·(3,2)`. -/
noncomputable def muG (d : ℕ) (l : List ℕ) : ℝ :=
  if l = [2, 2, 1] then (thetaG d : ℝ) else if l = [3, 2] then 1 - (thetaG d : ℝ) else 0

theorem muG_vals (d : ℕ) : muG d [5] = 0 ∧ muG d [4, 1] = 0 ∧ muG d [3, 2] = 1 - (thetaG d : ℝ) ∧
    muG d [3, 1, 1] = 0 ∧ muG d [2, 2, 1] = (thetaG d : ℝ) ∧ muG d [2, 1, 1, 1] = 0 ∧
    muG d [1, 1, 1, 1, 1] = 0 := by
  unfold muG
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- **Theorem C (i), generic.** `μ*` is a probability vector with `F(μ*) = F`. -/
theorem thmCG_attained (d : ℕ) (t1 t2 F : ℚ) (hf : FactsC d t1 t2 F) :
    (∀ l ∈ parts5, 0 ≤ muG d l) ∧ (parts5.map (muG d)).sum = 1 ∧ FsG d (muG d) = (F : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, _, hθ0, hθ1, hXr, hr, hF, hY, _⟩ := id hf
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := muG_vals d
  have hθ0' : (0 : ℝ) ≤ thetaG d := by exact_mod_cast hθ0
  have hθ1' : (thetaG d : ℝ) ≤ 1 := by exact_mod_cast hθ1
  refine ⟨?_, ?_, ?_⟩
  · intro l _
    unfold muG
    split_ifs
    · exact hθ0'
    · linarith
    · exact le_refl 0
  · simp only [parts5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m1, m2, m3, m4, m5, m6, m7]
    ring
  · have hXs : XsG d (muG d) = ((rG d * rG d * YstarG d : ℚ) : ℝ) := by
      rw [← hXr]
      unfold XsG XstarG
      simp only [parts5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m1, m2, m3, m4, m5, m6, m7]
      push_cast
      ring
    have hYs : YsG d (muG d) = (YstarG d : ℝ) := by
      unfold YsG YstarG
      simp only [parts5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, m1, m2, m3, m4, m5, m6, m7]
      push_cast
      ring
    have hr' : (0 : ℝ) ≤ rG d := by exact_mod_cast hr
    have hY' : (0 : ℝ) ≤ YstarG d := by exact_mod_cast hY
    unfold FsG
    rw [hXs, hYs]
    push_cast
    rw [Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hr']
    have hsq := Real.sq_sqrt hY'
    rw [← hF]
    push_cast
    have e : ((rG d : ℝ) * Real.sqrt (YstarG d : ℝ) + Real.sqrt (YstarG d : ℝ)) ^ 2 =
        ((rG d : ℝ) + 1) * ((rG d : ℝ) + 1) * (Real.sqrt (YstarG d : ℝ)) ^ 2 := by ring
    rw [e, hsq]

/-- **Theorem C (iii), generic.** Every probability vector supported on {column (1⁵), balanced (2,2,1)} has `F(μ) < F`. -/
theorem thmCG_colbal_strict (d : ℕ) (t1 t2 F : ℚ) (hf : FactsC d t1 t2 F) (μ : List ℕ → ℝ)
    (hμ : ∀ l ∈ parts5, 0 ≤ μ l) (hsum : (parts5.map μ).sum = 1)
    (hsupp : ∀ l ∈ parts5, l ≠ [1, 1, 1, 1, 1] → l ≠ [2, 2, 1] → μ l = 0) : FsG d μ < (F : ℝ) := by
  obtain ⟨_, ht1, ht2, htF, hrows, _, _, hother, _, _, _, _, _, _, hbal⟩ := id hf
  have ht1' : (0 : ℝ) < t1 := by exact_mod_cast ht1
  have ht2' : (0 : ℝ) < t2 := by exact_mod_cast ht2
  obtain ⟨hX0, hY0, hF⟩ := FsG_decomp d t1 t2 F hf μ hμ
  have z1 := hsupp [5] (by decide) (by decide) (by decide)
  have z2 := hsupp [4, 1] (by decide) (by decide) (by decide)
  have z3 := hsupp [3, 2] (by decide) (by decide) (by decide)
  have z4 := hsupp [3, 1, 1] (by decide) (by decide) (by decide)
  have z6 := hsupp [2, 1, 1, 1] (by decide) (by decide) (by decide)
  have hb0 := hμ [2, 2, 1] (by decide)
  have hc0 := hμ [1, 1, 1, 1, 1] (by decide)
  have hX : XsG d μ = μ [2, 2, 1] * (qH2 d [2, 2, 1] : ℝ) + μ [1, 1, 1, 1, 1] * (qH2 d [1, 1, 1, 1, 1] : ℝ) := by
    unfold XsG
    simp only [parts5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z1, z2, z3, z4, z6]
    ring
  have hY : YsG d μ = μ [2, 2, 1] * (qH11 d [2, 2, 1] : ℝ) + μ [1, 1, 1, 1, 1] * (qH11 d [1, 1, 1, 1, 1] : ℝ) := by
    unfold YsG
    simp only [parts5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z1, z2, z3, z4, z6]
    ring
  have hs : μ [2, 2, 1] + μ [1, 1, 1, 1, 1] = 1 := by
    rw [← hsum]
    simp only [parts5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z1, z2, z3, z4, z6]
    ring
  have hRb := rowG_real d t1 t2 [2, 2, 1] (hrows [2, 2, 1] (by decide)).2.2
  have hRc := rowG_real_lt d t1 t2 [1, 1, 1, 1, 1] (hother [1, 1, 1, 1, 1] (by decide) (by decide) (by decide))
  have hRS : XsG d μ / t1 + YsG d μ / t2 =
      μ [2, 2, 1] * ((qH2 d [2, 2, 1] : ℝ) / t1 + (qH11 d [2, 2, 1] : ℝ) / t2) +
      μ [1, 1, 1, 1, 1] * ((qH2 d [1, 1, 1, 1, 1] : ℝ) / t1 + (qH11 d [1, 1, 1, 1, 1] : ℝ) / t2) := by
    rw [hX, hY]
    ring
  have hFr : ((F : ℚ) : ℝ) = (t1 : ℝ) + t2 := by rw [← htF, Rat.cast_add]
  have htt : (0 : ℝ) < t1 + t2 := by linarith
  have hpos : (0 : ℝ) < (t1 : ℝ) * t2 := mul_pos ht1' ht2'
  rw [hF, hFr]
  by_cases hc : μ [1, 1, 1, 1, 1] = 0
  · have hb1 : μ [2, 2, 1] = 1 := by linarith
    have hX' : XsG d μ = (qH2 d [2, 2, 1] : ℝ) := by rw [hX, hc, hb1]; ring
    have hY' : YsG d μ = (qH11 d [2, 2, 1] : ℝ) := by rw [hY, hc, hb1]; ring
    have hne : (t2 : ℝ) * t2 * (qH2 d [2, 2, 1] : ℝ) ≠ (t1 : ℝ) * t1 * (qH11 d [2, 2, 1] : ℝ) := by
      exact_mod_cast hbal
    have hS : (t2 : ℝ) * Real.sqrt (XsG d μ) - t1 * Real.sqrt (YsG d μ) ≠ 0 := by
      intro h
      apply hne
      have e : (t2 : ℝ) * Real.sqrt (XsG d μ) = t1 * Real.sqrt (YsG d μ) := by linarith
      have hXX : Real.sqrt (XsG d μ) * Real.sqrt (XsG d μ) = (qH2 d [2, 2, 1] : ℝ) := by
        rw [Real.mul_self_sqrt hX0, hX']
      have hYY : Real.sqrt (YsG d μ) * Real.sqrt (YsG d μ) = (qH11 d [2, 2, 1] : ℝ) := by
        rw [Real.mul_self_sqrt hY0, hY']
      calc (t2 : ℝ) * t2 * (qH2 d [2, 2, 1] : ℝ)
          = ((t2 : ℝ) * Real.sqrt (XsG d μ)) * ((t2 : ℝ) * Real.sqrt (XsG d μ)) := by rw [← hXX]; ring
        _ = ((t1 : ℝ) * Real.sqrt (YsG d μ)) * ((t1 : ℝ) * Real.sqrt (YsG d μ)) := by rw [e]
        _ = (t1 : ℝ) * t1 * (qH11 d [2, 2, 1] : ℝ) := by rw [← hYY]; ring
    have hS2 : 0 < ((t2 : ℝ) * Real.sqrt (XsG d μ) - t1 * Real.sqrt (YsG d μ)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hS))
    have hq : 0 < ((t2 : ℝ) * Real.sqrt (XsG d μ) - t1 * Real.sqrt (YsG d μ)) ^ 2 / ((t1 : ℝ) * t2) :=
      div_pos hS2 hpos
    have hle : XsG d μ / t1 + YsG d μ / t2 ≤ 1 := by
      rw [hRS, hc, hb1]; linarith
    have hm := mul_le_mul_of_nonneg_left hle htt.le
    linarith
  · have hcpos : 0 < μ [1, 1, 1, 1, 1] := lt_of_le_of_ne hc0 (Ne.symm hc)
    have h1 : μ [1, 1, 1, 1, 1] * ((qH2 d [1, 1, 1, 1, 1] : ℝ) / t1 + (qH11 d [1, 1, 1, 1, 1] : ℝ) / t2)
        < μ [1, 1, 1, 1, 1] := mul_lt_of_lt_one_right hcpos hRc
    have h2 : μ [2, 2, 1] * ((qH2 d [2, 2, 1] : ℝ) / t1 + (qH11 d [2, 2, 1] : ℝ) / t2) ≤ μ [2, 2, 1] :=
      mul_le_of_le_one_right hb0 hRb
    have hlt : XsG d μ / t1 + YsG d μ / t2 < 1 := by rw [hRS]; linarith
    have hm := mul_lt_mul_of_pos_left hlt htt
    have hq : 0 ≤ ((t2 : ℝ) * Real.sqrt (XsG d μ) - t1 * Real.sqrt (YsG d μ)) ^ 2 / ((t1 : ℝ) * t2) :=
      div_nonneg (sq_nonneg _) hpos.le
    linarith
/-- **Theorem C (iv), generic.** Every probability vector with positive weight on a partition outside
{(3,2), (2,2,1)} has `F(μ) < F`; so every optimal μ is supported on {(3,2), (2,2,1)} (the column has weight 0). -/
theorem thmCG_off (d : ℕ) (t1 t2 F : ℚ) (hf : FactsC d t1 t2 F) (μ : List ℕ → ℝ)
    (hμ : ∀ l ∈ parts5, 0 ≤ μ l) (hsum : (parts5.map μ).sum = 1) (l0 : List ℕ) (hl0 : l0 ∈ parts5)
    (h1 : l0 ≠ [3, 2]) (h2 : l0 ≠ [2, 2, 1]) (hpos : 0 < μ l0) : FsG d μ < (F : ℝ) := by
  obtain ⟨_, ht1, ht2, htF, hrows, _, _, hother, _⟩ := id hf
  have ht1' : (0 : ℝ) < t1 := by exact_mod_cast ht1
  have ht2' : (0 : ℝ) < t2 := by exact_mod_cast ht2
  obtain ⟨_, _, hF⟩ := FsG_decomp d t1 t2 F hf μ hμ
  have hRS : XsG d μ / t1 + YsG d μ / t2 < 1 := by
    unfold XsG YsG
    rw [sum_lin]
    exact lt_of_lt_of_le (sum_mul_lt parts5 μ _ hμ (fun l hl => rowG_real d t1 t2 l (hrows l hl).2.2) l0 hl0 hpos
      (rowG_real_lt d t1 t2 l0 (hother l0 hl0 h1 h2))) hsum.le
  have hFr : ((F : ℚ) : ℝ) = (t1 : ℝ) + t2 := by rw [← htF, Rat.cast_add]
  have htt : (0 : ℝ) < t1 + t2 := by linarith
  rw [hF, hFr]
  have hq : 0 ≤ ((t2 : ℝ) * Real.sqrt (XsG d μ) - t1 * Real.sqrt (YsG d μ)) ^ 2 / ((t1 : ℝ) * t2) :=
    div_nonneg (sq_nonneg _) (mul_pos ht1' ht2').le
  have hm := mul_lt_mul_of_pos_left hRS htt
  linarith

/-- The conclusion of Theorem C at `(d, F)`:
(i) the mixture θ·(2,2,1) + (1 − θ)·(3,2) is a probability vector attaining `F`;
(ii) `F` is the maximum of the simplex formulation (38);
(iii) no probability vector supported on {column, balanced} reaches `F`;
(iv) no probability vector with positive weight outside {(3,2), (2,2,1)} reaches `F`. -/
def ConclC (d : ℕ) (F : ℚ) : Prop :=
  ((∀ l ∈ parts5, 0 ≤ muG d l) ∧ (parts5.map (muG d)).sum = 1 ∧ FsG d (muG d) = (F : ℝ)) ∧
  (∀ μ : List ℕ → ℝ, (∀ l ∈ parts5, 0 ≤ μ l) → (parts5.map μ).sum = 1 → FsG d μ ≤ (F : ℝ)) ∧
  (∀ μ : List ℕ → ℝ, (∀ l ∈ parts5, 0 ≤ μ l) → (parts5.map μ).sum = 1 →
    (∀ l ∈ parts5, l ≠ [1, 1, 1, 1, 1] → l ≠ [2, 2, 1] → μ l = 0) → FsG d μ < (F : ℝ)) ∧
  (∀ μ : List ℕ → ℝ, (∀ l ∈ parts5, 0 ≤ μ l) → (parts5.map μ).sum = 1 →
    ∀ l0 ∈ parts5, l0 ≠ [3, 2] → l0 ≠ [2, 2, 1] → 0 < μ l0 → FsG d μ < (F : ℝ))

/-- **Theorem C, generic:** the rational facts imply the conclusion. -/
theorem thmCG (d : ℕ) (t1 t2 F : ℚ) (hf : FactsC d t1 t2 F) : ConclC d F :=
  ⟨thmCG_attained d t1 t2 F hf, fun μ hμ hs => thmCG_upper d t1 t2 F hf μ hμ hs,
    fun μ hμ hs hsupp => thmCG_colbal_strict d t1 t2 F hf μ hμ hs hsupp,
    fun μ hμ hs l0 hl0 h1 h2 hp => thmCG_off d t1 t2 F hf μ hμ hs l0 hl0 h1 h2 hp⟩
/-! Instances. Data supplied by the orchestrating Claude Opus 5.5 agents (exact computations on Actions);
the kernel re-checks every fact in `FactsC`, and θ, r are recomputed from the q-coordinates. -/

theorem factsC_100 : FactsC 100 (140289 / 1485550000000) (412533 / 3873350000000)
    (11562267963 / 57540550925000000) := by decide +kernel

theorem factsC_67 : FactsC 67 (508844 / 1114739862599) (246939 / 451848586183)
    (25070227553 / 24995811939057377) := by decide +kernel

/-- Sanity: the recomputed weight at d = 100 equals the transcribed θ; the largest other rows are at (3,1,1). -/
theorem thetaC_sanity : thetaG 100 = 28693861409689 / 34489804152778 ∧
    rowG 100 (140289 / 1485550000000) (412533 / 3873350000000) [3, 1, 1] = 104052087500 / 104122916667 ∧
    rowG 67 (508844 / 1114739862599) (246939 / 451848586183) [3, 1, 1] = 2148493757 / 2151755892 := by
  decide +kernel

/-- **Theorem C at (d, k) = (100, 3).** -/
theorem thmC_100 : ConclC 100 (11562267963 / 57540550925000000) := thmCG 100 _ _ _ factsC_100

/-- **Theorem C at (d, k) = (67, 3).** -/
theorem thmC_67 : ConclC 67 (25070227553 / 24995811939057377) := thmCG 67 _ _ _ factsC_67


/-- Boundary at d = 66: the stationary weight of the (3,2)–(2,2,1) segment exceeds 1, so no data `(t₁, t₂, F)`
satisfy `FactsC 66` (the certificate of Theorem C cannot exist at d = 66). -/
theorem theta66_gt_one : 1 < thetaG 66 := by decide +kernel

theorem not_factsC_66 (t1 t2 F : ℚ) : ¬ FactsC 66 t1 t2 F := by
  intro hf
  obtain ⟨_, _, _, _, _, _, _, _, _, hθ1, _⟩ := hf
  linarith [theta66_gt_one]
/-! ### Theorem D: k = 1 and k = 2 for every d (column + balanced pair, Eq. (78) certificate, hook-content coordinates)

For symbolic `d` the coordinates of a fixed partition are rational functions of `d`. The combinatorial part of the
definitions (which α occur, and the content/hook data of each diagram) does not depend on `d` and is evaluated by the
kernel; the `d`-dependence is then handled by `field_simp`/`ring`, and the sign conditions by `nlinarith`/`positivity`. -/

/-- The α's counted in `s_{λ,(2)}` (d-independent). -/
def alphas2 (l : List ℕ) : List (List ℕ) :=
  ((pairsLE l.length).filter fun p =>
    fits l.length l p.1 p.2 && antiB l.length (sub2 l.length l p.1 p.2) && horiz l.length l (sub2 l.length l p.1 p.2)).map
    fun p => sub2 l.length l p.1 p.2

/-- The α's counted in `s_{λ,(1,1)}` (d-independent). -/
def alphas11 (l : List ℕ) : List (List ℕ) :=
  ((pairsLE l.length).filter fun p =>
    fits l.length l p.1 p.2 && antiB l.length (sub2 l.length l p.1 p.2) && vert l.length l (sub2 l.length l p.1 p.2)).map
    fun p => sub2 l.length l p.1 p.2

theorem sum_ite_eq_filter (L : List (ℕ × ℕ)) (c : ℕ × ℕ → Bool) (f : ℕ × ℕ → ℚ) :
    (L.map fun p => if c p then f p else 0).sum = ((L.filter c).map f).sum := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases h : c p = true
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

theorem s2H_eq (d : ℕ) (l : List ℕ) : s2H d l = ((alphas2 l).map (hookDim d)).sum := by
  unfold s2H alphas2
  rw [sum_ite_eq_filter, List.map_map]
  rfl

theorem s11H_eq (d : ℕ) (l : List ℕ) : s11H d l = ((alphas11 l).map (hookDim d)).sum := by
  unfold s11H alphas11
  rw [sum_ite_eq_filter, List.map_map]
  rfl

/-- (content, hook) of every box of λ, row by row (d-independent). -/
def hookData (l : List ℕ) : List (ℚ × ℚ) :=
  (List.range l.length).flatMap fun (i : ℕ) => (List.range (ent l i)).map fun (j : ℕ) =>
    (((j : ℚ) - (i : ℚ)), ((ent l i : ℚ) - (j : ℚ) + (colLen l j : ℚ) - (i : ℚ) - 1))

theorem prod_flat (L : List ℕ) (M : ℕ → ℕ) (G : ℕ → ℕ → ℚ × ℚ) (F : ℚ × ℚ → ℚ) :
    (L.map fun i => ((List.range (M i)).map fun j => F (G i j)).prod).prod =
      ((L.flatMap fun i => (List.range (M i)).map fun j => G i j).map F).prod := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    show _ = ((((List.range (M i)).map fun j => G i j) ++
      L.flatMap fun i => (List.range (M i)).map fun j => G i j).map F).prod
    rw [List.map_append, List.prod_append, List.map_map]
    rfl

theorem hookDim_eq (d : ℕ) (l : List ℕ) :
    hookDim d l = ((hookData l).map fun ch => ((d : ℚ) + ch.1) / ch.2).prod := by
  unfold hookDim hookData
  rw [← prod_flat]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  apply List.map_congr_left
  intro j _
  dsimp only
  ring

/-! Closed forms. Each lemma: the kernel evaluates the α-lists and the content/hook data; `field_simp`/`ring` does the rest. -/

theorem cf_3 (d : ℕ) (hd : 3 ≤ d) :
    qH2 d [3] = 3 / ((d : ℚ) ^ 3 * ((d : ℚ) + 2)) ∧ qH11 d [3] = 0 := by
  have hD : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have hp1 : (d : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have hp2 : (d : ℚ) + 2 ≠ 0 := ne_of_gt (by linarith)
  have a2 : alphas2 [3] = [[1]] := by decide +kernel
  have a11 : alphas11 [3] = [] := by decide +kernel
  have hl : hookData [3] = [(0, 3), (1, 2), (2, 1)] := by decide +kernel
  have h1 : hookData [1] = [(0, 1)] := by decide +kernel
  simp only [qH2, qH11, s2H_eq, s11H_eq, a2, a11, hookDim_eq, hl, h1, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, m2, m11, Dim, ← sub_eq_add_neg, add_zero, div_one, mul_one]
  refine ⟨?_, by simp⟩
  first | (field_simp; ring) | field_simp

theorem cf_21 (d : ℕ) (hd : 3 ≤ d) :
    qH2 d [2, 1] = 3 / (2 * (d : ℚ) ^ 3 * ((d : ℚ) - 1)) ∧
    qH11 d [2, 1] = 3 / (2 * (d : ℚ) ^ 3 * ((d : ℚ) + 1)) := by
  have hD : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (d : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h1a : (-1 : ℚ) + d ≠ 0 := by intro h; apply h1; linarith
  have h1b : (d : ℚ) + -1 ≠ 0 := by intro h; apply h1; linarith
  have hp1 : (d : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have a2 : alphas2 [2, 1] = [[1, 0]] := by decide +kernel
  have a11 : alphas11 [2, 1] = [[1, 0]] := by decide +kernel
  have hl : hookData [2, 1] = [(0, 3), (1, 1), (-1, 1)] := by decide +kernel
  have h10 : hookData [1, 0] = [(0, 1)] := by decide +kernel
  simp only [qH2, qH11, s2H_eq, s11H_eq, a2, a11, hookDim_eq, hl, h10, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, m2, m11, Dim, ← sub_eq_add_neg, add_zero, div_one, mul_one]
  refine ⟨?_, ?_⟩
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

theorem cf_111 (d : ℕ) (hd : 3 ≤ d) :
    qH2 d [1, 1, 1] = 0 ∧ qH11 d [1, 1, 1] = 3 / ((d : ℚ) ^ 3 * ((d : ℚ) - 2)) := by
  have hD : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (d : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h1a : (-1 : ℚ) + d ≠ 0 := by intro h; apply h1; linarith
  have h1b : (d : ℚ) + -1 ≠ 0 := by intro h; apply h1; linarith
  have h2 : (d : ℚ) - 2 ≠ 0 := ne_of_gt (by linarith)
  have h2a : (-2 : ℚ) + d ≠ 0 := by intro h; apply h2; linarith
  have h2b : (d : ℚ) + -2 ≠ 0 := by intro h; apply h2; linarith
  have a2 : alphas2 [1, 1, 1] = [] := by decide +kernel
  have a11 : alphas11 [1, 1, 1] = [[1, 0, 0]] := by decide +kernel
  have hl : hookData [1, 1, 1] = [(0, 3), (-1, 2), (-2, 1)] := by decide +kernel
  have h100 : hookData [1, 0, 0] = [(0, 1)] := by decide +kernel
  simp only [qH2, qH11, s2H_eq, s11H_eq, a2, a11, hookDim_eq, hl, h100, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, m2, m11, Dim, ← sub_eq_add_neg, add_zero, div_one, mul_one]
  refine ⟨by simp, ?_⟩
  first | (field_simp; ring) | field_simp

theorem cf_4 (d : ℕ) (hd : 4 ≤ d) :
    qH2 d [4] = 6 * ((d : ℚ) + 1) / ((d : ℚ) ^ 3 * ((d : ℚ) + 2) * ((d : ℚ) + 3)) ∧ qH11 d [4] = 0 := by
  have hD : (4 : ℚ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have hp1 : (d : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have hp2 : (d : ℚ) + 2 ≠ 0 := ne_of_gt (by linarith)
  have hp3 : (d : ℚ) + 3 ≠ 0 := ne_of_gt (by linarith)
  have a2 : alphas2 [4] = [[2]] := by decide +kernel
  have a11 : alphas11 [4] = [] := by decide +kernel
  have hl : hookData [4] = [(0, 4), (1, 3), (2, 2), (3, 1)] := by decide +kernel
  have h2 : hookData [2] = [(0, 2), (1, 1)] := by decide +kernel
  simp only [qH2, qH11, s2H_eq, s11H_eq, a2, a11, hookDim_eq, hl, h2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, m2, m11, Dim, ← sub_eq_add_neg, add_zero, div_one, mul_one]
  refine ⟨?_, by simp⟩
  first | (field_simp; ring) | field_simp

theorem cf_31 (d : ℕ) (hd : 4 ≤ d) :
    qH2 d [3, 1] = 4 / ((d : ℚ) ^ 2 * ((d : ℚ) - 1) * ((d : ℚ) + 2)) ∧
    qH11 d [3, 1] = 2 / ((d : ℚ) ^ 3 * ((d : ℚ) + 2)) := by
  have hD : (4 : ℚ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (d : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h1a : (-1 : ℚ) + d ≠ 0 := by intro h; apply h1; linarith
  have h1b : (d : ℚ) + -1 ≠ 0 := by intro h; apply h1; linarith
  have hp1 : (d : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have hp2 : (d : ℚ) + 2 ≠ 0 := ne_of_gt (by linarith)
  have a2 : alphas2 [3, 1] = [[1, 1], [2, 0]] := by decide +kernel
  have a11 : alphas11 [3, 1] = [[2, 0]] := by decide +kernel
  have hl : hookData [3, 1] = [(0, 4), (1, 2), (2, 1), (-1, 1)] := by decide +kernel
  have h11 : hookData [1, 1] = [(0, 2), (-1, 1)] := by decide +kernel
  have h20 : hookData [2, 0] = [(0, 2), (1, 1)] := by decide +kernel
  simp only [qH2, qH11, s2H_eq, s11H_eq, a2, a11, hookDim_eq, hl, h11, h20, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, m2, m11, Dim, ← sub_eq_add_neg, add_zero, div_one, mul_one]
  refine ⟨?_, ?_⟩
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

theorem cf_22 (d : ℕ) (hd : 4 ≤ d) :
    qH2 d [2, 2] = 3 * ((d : ℚ) + 1) / ((d : ℚ) ^ 4 * ((d : ℚ) - 1)) ∧
    qH11 d [2, 2] = 3 * ((d : ℚ) - 1) / ((d : ℚ) ^ 4 * ((d : ℚ) + 1)) := by
  have hD : (4 : ℚ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (d : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h1a : (-1 : ℚ) + d ≠ 0 := by intro h; apply h1; linarith
  have h1b : (d : ℚ) + -1 ≠ 0 := by intro h; apply h1; linarith
  have hp1 : (d : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have a2 : alphas2 [2, 2] = [[2, 0]] := by decide +kernel
  have a11 : alphas11 [2, 2] = [[1, 1]] := by decide +kernel
  have hl : hookData [2, 2] = [(0, 3), (1, 2), (-1, 2), (0, 1)] := by decide +kernel
  have h11 : hookData [1, 1] = [(0, 2), (-1, 1)] := by decide +kernel
  have h20 : hookData [2, 0] = [(0, 2), (1, 1)] := by decide +kernel
  simp only [qH2, qH11, s2H_eq, s11H_eq, a2, a11, hookDim_eq, hl, h11, h20, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, m2, m11, Dim, ← sub_eq_add_neg, add_zero, div_one, mul_one]
  refine ⟨?_, ?_⟩
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

theorem cf_211 (d : ℕ) (hd : 4 ≤ d) :
    qH2 d [2, 1, 1] = 2 / ((d : ℚ) ^ 3 * ((d : ℚ) - 2)) ∧
    qH11 d [2, 1, 1] = 4 / ((d : ℚ) ^ 2 * ((d : ℚ) + 1) * ((d : ℚ) - 2)) := by
  have hD : (4 : ℚ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (d : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h1a : (-1 : ℚ) + d ≠ 0 := by intro h; apply h1; linarith
  have h1b : (d : ℚ) + -1 ≠ 0 := by intro h; apply h1; linarith
  have h2 : (d : ℚ) - 2 ≠ 0 := ne_of_gt (by linarith)
  have h2a : (-2 : ℚ) + d ≠ 0 := by intro h; apply h2; linarith
  have h2b : (d : ℚ) + -2 ≠ 0 := by intro h; apply h2; linarith
  have hp1 : (d : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have a2 : alphas2 [2, 1, 1] = [[1, 1, 0]] := by decide +kernel
  have a11 : alphas11 [2, 1, 1] = [[1, 1, 0], [2, 0, 0]] := by decide +kernel
  have hl : hookData [2, 1, 1] = [(0, 4), (1, 1), (-1, 2), (-2, 1)] := by decide +kernel
  have h110 : hookData [1, 1, 0] = [(0, 2), (-1, 1)] := by decide +kernel
  have h200 : hookData [2, 0, 0] = [(0, 2), (1, 1)] := by decide +kernel
  simp only [qH2, qH11, s2H_eq, s11H_eq, a2, a11, hookDim_eq, hl, h110, h200, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, m2, m11, Dim, ← sub_eq_add_neg, add_zero, div_one, mul_one]
  refine ⟨?_, ?_⟩
  · first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

theorem cf_1111 (d : ℕ) (hd : 4 ≤ d) :
    qH2 d [1, 1, 1, 1] = 0 ∧
    qH11 d [1, 1, 1, 1] = 6 * ((d : ℚ) - 1) / ((d : ℚ) ^ 3 * ((d : ℚ) - 2) * ((d : ℚ) - 3)) := by
  have hD : (4 : ℚ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt (by linarith)
  have h1 : (d : ℚ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h1a : (-1 : ℚ) + d ≠ 0 := by intro h; apply h1; linarith
  have h1b : (d : ℚ) + -1 ≠ 0 := by intro h; apply h1; linarith
  have h2 : (d : ℚ) - 2 ≠ 0 := ne_of_gt (by linarith)
  have h2a : (-2 : ℚ) + d ≠ 0 := by intro h; apply h2; linarith
  have h2b : (d : ℚ) + -2 ≠ 0 := by intro h; apply h2; linarith
  have h3 : (d : ℚ) - 3 ≠ 0 := ne_of_gt (by linarith)
  have h3a : (-3 : ℚ) + d ≠ 0 := by intro h; apply h3; linarith
  have h3b : (d : ℚ) + -3 ≠ 0 := by intro h; apply h3; linarith
  have a2 : alphas2 [1, 1, 1, 1] = [] := by decide +kernel
  have a11 : alphas11 [1, 1, 1, 1] = [[1, 1, 0, 0]] := by decide +kernel
  have hl : hookData [1, 1, 1, 1] = [(0, 4), (-1, 3), (-2, 2), (-3, 1)] := by decide +kernel
  have h1100 : hookData [1, 1, 0, 0] = [(0, 2), (-1, 1)] := by decide +kernel
  simp only [qH2, qH11, s2H_eq, s11H_eq, a2, a11, hookDim_eq, hl, h1100, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, m2, m11, Dim, ← sub_eq_add_neg, add_zero, div_one, mul_one]
  refine ⟨by simp, ?_⟩
  first | (field_simp; ring) | field_simp

/-! The certificate quantities, for `N = k + 2` and partitions written as positive parts. -/

/-- The column `(1^N)`. -/
def colH (N : ℕ) : List ℕ := List.replicate N 1
/-- The balanced two-column sector `(2^{⌊N/2⌋}, 1^{N mod 2})`. -/
def balH (N : ℕ) : List ℕ := List.replicate (N / 2) 2 ++ List.replicate (N % 2) 1
/-- `a = q_bal^(2)`. -/
def aP (d N : ℕ) : ℚ := qH2 d (balH N)
/-- `b₀ = q_col^(1,1)`. -/
def b0P (d N : ℕ) : ℚ := qH11 d (colH N)
/-- `Δ = b₀ − q_bal^(1,1)`. -/
def DeltaP (d N : ℕ) : ℚ := b0P d N - qH11 d (balH N)
/-- Eq. (78): `t^(2) = a b₀/Δ`. -/
def t1P (d N : ℕ) : ℚ := aP d N * b0P d N / DeltaP d N
/-- Eq. (78): `t^(1,1) = b₀`. -/
def t2P (d N : ℕ) : ℚ := b0P d N

def parts3 : List (List ℕ) := [[3], [2, 1], [1, 1, 1]]
def parts4 : List (List ℕ) := [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]

theorem genP_333 : ∀ l ∈ genP 3 3 3, l ∈ parts3 := by decide +kernel
theorem genP_444 : ∀ l ∈ genP 4 4 4, l ∈ parts4 := by decide +kernel

theorem mem_genP_of_isPartH {d N : ℕ} {l : List ℕ} (h : IsPartH d N l) : l ∈ genP N N N := by
  obtain ⟨_, hp, hpos, hs⟩ := h
  have hlen : l.length ≤ N := by have := length_le_sum l hpos; omega
  exact mem_genP l N N N hlen hp hpos (fun x hx => by rw [← hs]; exact le_sum_of_mem' l x hx) hs

/-- **Theorem D, k = 1.** For every `d ≥ 3`, with col = (1,1,1) and bal = (2,1): `a > 0`, `b₀ > 0`, `Δ > 0`,
`a b₀ ≤ Δ(a + Δ)`, and every partition λ of 3 with at most `d` rows satisfies `q_λ^(2)/t₁ + q_λ^(1,1)/t₂ ≤ 1`
for `t = (a b₀/Δ, b₀)` (Eq. (78)); so the column + balanced pair is optimal for every `d` at `k = 1`. -/
theorem thmD1 (d : ℕ) (hd : 3 ≤ d) :
    0 < aP d 3 ∧ 0 < b0P d 3 ∧ 0 < DeltaP d 3 ∧ aP d 3 * b0P d 3 ≤ DeltaP d 3 * (aP d 3 + DeltaP d 3) ∧
    ∀ l : List ℕ, IsPartH d 3 l → qH2 d l / t1P d 3 + qH11 d l / t2P d 3 ≤ 1 := by
  have hbal : balH 3 = [2, 1] := by decide
  have hcol : colH 3 = [1, 1, 1] := by decide
  have hD : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℚ) < d := by linarith
  have hD1 : (0 : ℚ) < (d : ℚ) - 1 := by linarith
  have hD2 : (0 : ℚ) < (d : ℚ) - 2 := by linarith
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt hdpos
  have h1 : (d : ℚ) - 1 ≠ 0 := ne_of_gt hD1
  have h2 : (d : ℚ) - 2 ≠ 0 := ne_of_gt hD2
  have hp1 : (d : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have hp2 : (d : ℚ) + 2 ≠ 0 := ne_of_gt (by linarith)
  have hp4 : (d : ℚ) + 4 ≠ 0 := ne_of_gt (by linarith)
  obtain ⟨e3a, e3b⟩ := cf_3 d hd
  obtain ⟨e21a, e21b⟩ := cf_21 d hd
  obtain ⟨e111a, e111b⟩ := cf_111 d hd
  have ha : aP d 3 = 3 / (2 * (d : ℚ) ^ 3 * ((d : ℚ) - 1)) := by unfold aP; rw [hbal, e21a]
  have hb : b0P d 3 = 3 / ((d : ℚ) ^ 3 * ((d : ℚ) - 2)) := by unfold b0P; rw [hcol, e111b]
  have hDel : DeltaP d 3 = 3 * ((d : ℚ) + 4) / (2 * (d : ℚ) ^ 3 * ((d : ℚ) - 2) * ((d : ℚ) + 1)) := by
    unfold DeltaP; rw [hb, hbal, e21b]; first | (field_simp; ring) | field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (pow_pos hdpos 3)) hD1)
  · rw [hb]; exact div_pos (by norm_num) (mul_pos (pow_pos hdpos 3) hD2)
  · rw [hDel]
    exact div_pos (by positivity) (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hdpos 3)) hD2) (by positivity))
  · have key : DeltaP d 3 * (aP d 3 + DeltaP d 3) - aP d 3 * b0P d 3 =
        9 * (5 * (d : ℚ) ^ 2 + 4 * (d : ℚ) - 10) /
          (2 * (d : ℚ) ^ 6 * ((d : ℚ) - 2) ^ 2 * ((d : ℚ) + 1) ^ 2 * ((d : ℚ) - 1)) := by
      rw [ha, hb, hDel]; first | (field_simp; ring) | field_simp
    have hn : (0 : ℚ) < 5 * (d : ℚ) ^ 2 + 4 * (d : ℚ) - 10 := by nlinarith
    have hpos : (0 : ℚ) < 9 * (5 * (d : ℚ) ^ 2 + 4 * (d : ℚ) - 10) /
        (2 * (d : ℚ) ^ 6 * ((d : ℚ) - 2) ^ 2 * ((d : ℚ) + 1) ^ 2 * ((d : ℚ) - 1)) :=
      div_pos (mul_pos (by norm_num) hn)
        (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hdpos 6)) (pow_pos hD2 2))
          (pow_pos (by positivity) 2)) hD1)
    linarith
  · intro l hl
    have hmem := genP_333 l (mem_genP_of_isPartH hl)
    simp only [parts3, List.mem_cons, List.not_mem_nil, or_false] at hmem
    unfold t1P t2P
    rw [div_div_eq_mul_div]
    rcases hmem with rfl | rfl | rfl
    · have key : 1 - (qH2 d [3] * DeltaP d 3 / (aP d 3 * b0P d 3) + qH11 d [3] / b0P d 3) =
          6 / (((d : ℚ) + 1) * ((d : ℚ) + 2)) := by
        rw [e3a, e3b, ha, hb, hDel]; first | (field_simp; ring) | field_simp
      have : (0 : ℚ) ≤ 6 / (((d : ℚ) + 1) * ((d : ℚ) + 2)) := by positivity
      linarith
    · have key : qH2 d [2, 1] * DeltaP d 3 / (aP d 3 * b0P d 3) + qH11 d [2, 1] / b0P d 3 = 1 := by
        rw [e21a, e21b, ha, hb, hDel]; first | (field_simp; ring) | field_simp
      linarith
    · have key : qH2 d [1, 1, 1] * DeltaP d 3 / (aP d 3 * b0P d 3) + qH11 d [1, 1, 1] / b0P d 3 = 1 := by
        rw [e111a, e111b, ha, hb, hDel]; first | (field_simp; ring) | field_simp
      linarith

/-- **Theorem D, k = 2.** For every `d ≥ 4`, with col = (1,1,1,1) and bal = (2,2): the same certificate holds,
so the column + balanced pair is optimal for every `d` at `k = 2`. -/
theorem thmD2 (d : ℕ) (hd : 4 ≤ d) :
    0 < aP d 4 ∧ 0 < b0P d 4 ∧ 0 < DeltaP d 4 ∧ aP d 4 * b0P d 4 ≤ DeltaP d 4 * (aP d 4 + DeltaP d 4) ∧
    ∀ l : List ℕ, IsPartH d 4 l → qH2 d l / t1P d 4 + qH11 d l / t2P d 4 ≤ 1 := by
  have hbal : balH 4 = [2, 2] := by decide
  have hcol : colH 4 = [1, 1, 1, 1] := by decide
  have hD : (4 : ℚ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℚ) < d := by linarith
  have hD1 : (0 : ℚ) < (d : ℚ) - 1 := by linarith
  have hD2 : (0 : ℚ) < (d : ℚ) - 2 := by linarith
  have hD3 : (0 : ℚ) < (d : ℚ) - 3 := by linarith
  have hy : (0 : ℚ) ≤ (d : ℚ) - 4 := by linarith
  have h0 : (d : ℚ) ≠ 0 := ne_of_gt hdpos
  have h1 : (d : ℚ) - 1 ≠ 0 := ne_of_gt hD1
  have h2 : (d : ℚ) - 2 ≠ 0 := ne_of_gt hD2
  have h3 : (d : ℚ) - 3 ≠ 0 := ne_of_gt hD3
  have hp1 : (d : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have hp2 : (d : ℚ) + 2 ≠ 0 := ne_of_gt (by linarith)
  have hp3 : (d : ℚ) + 3 ≠ 0 := ne_of_gt (by linarith)
  have hE : (0 : ℚ) < (d : ℚ) ^ 2 + 7 * (d : ℚ) - 6 := by nlinarith
  have hEne : (d : ℚ) ^ 2 + 7 * (d : ℚ) - 6 ≠ 0 := ne_of_gt hE
  obtain ⟨e4a, e4b⟩ := cf_4 d hd
  obtain ⟨e31a, e31b⟩ := cf_31 d hd
  obtain ⟨e22a, e22b⟩ := cf_22 d hd
  obtain ⟨e211a, e211b⟩ := cf_211 d hd
  obtain ⟨e1111a, e1111b⟩ := cf_1111 d hd
  have ha : aP d 4 = 3 * ((d : ℚ) + 1) / ((d : ℚ) ^ 4 * ((d : ℚ) - 1)) := by unfold aP; rw [hbal, e22a]
  have hb : b0P d 4 = 6 * ((d : ℚ) - 1) / ((d : ℚ) ^ 3 * ((d : ℚ) - 2) * ((d : ℚ) - 3)) := by
    unfold b0P; rw [hcol, e1111b]
  have hDel : DeltaP d 4 = 3 * ((d : ℚ) - 1) * ((d : ℚ) ^ 2 + 7 * (d : ℚ) - 6) /
      ((d : ℚ) ^ 4 * ((d : ℚ) - 2) * ((d : ℚ) - 3) * ((d : ℚ) + 1)) := by
    unfold DeltaP; rw [hb, hbal, e22b]; first | (field_simp; ring) | field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact div_pos (by positivity) (mul_pos (pow_pos hdpos 4) hD1)
  · rw [hb]; exact div_pos (mul_pos (by norm_num) hD1) (mul_pos (mul_pos (pow_pos hdpos 3) hD2) hD3)
  · rw [hDel]
    exact div_pos (mul_pos (mul_pos (by norm_num) hD1) hE)
      (mul_pos (mul_pos (mul_pos (pow_pos hdpos 4) hD2) hD3) (by positivity))
  · have key : DeltaP d 4 * (aP d 4 + DeltaP d 4) - aP d 4 * b0P d 4 =
        36 * (5 * (d : ℚ) ^ 4 - 2 * (d : ℚ) ^ 3 - 37 * (d : ℚ) ^ 2 + 72 * (d : ℚ) - 42) /
          ((d : ℚ) ^ 7 * ((d : ℚ) - 2) ^ 2 * ((d : ℚ) - 3) ^ 2 * ((d : ℚ) + 1) ^ 2) := by
      rw [ha, hb, hDel]; first | (field_simp; ring) | field_simp
    have hn : (0 : ℚ) < 5 * (d : ℚ) ^ 4 - 2 * (d : ℚ) ^ 3 - 37 * (d : ℚ) ^ 2 + 72 * (d : ℚ) - 42 := by
      nlinarith [pow_nonneg hy 4, pow_nonneg hy 3, pow_nonneg hy 2, hy]
    have hpos : (0 : ℚ) < 36 * (5 * (d : ℚ) ^ 4 - 2 * (d : ℚ) ^ 3 - 37 * (d : ℚ) ^ 2 + 72 * (d : ℚ) - 42) /
        ((d : ℚ) ^ 7 * ((d : ℚ) - 2) ^ 2 * ((d : ℚ) - 3) ^ 2 * ((d : ℚ) + 1) ^ 2) :=
      div_pos (mul_pos (by norm_num) hn)
        (mul_pos (mul_pos (mul_pos (pow_pos hdpos 7) (pow_pos hD2 2)) (pow_pos hD3 2)) (pow_pos (by positivity) 2))
    linarith
  · intro l hl
    have hmem := genP_444 l (mem_genP_of_isPartH hl)
    simp only [parts4, List.mem_cons, List.not_mem_nil, or_false] at hmem
    unfold t1P t2P
    rw [div_div_eq_mul_div]
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · have key : 1 - (qH2 d [4] * DeltaP d 4 / (aP d 4 * b0P d 4) + qH11 d [4] / b0P d 4) =
          24 * (d : ℚ) / (((d : ℚ) + 1) * ((d : ℚ) + 2) * ((d : ℚ) + 3)) := by
        rw [e4a, e4b, ha, hb, hDel]; first | (field_simp; ring) | field_simp
      have : (0 : ℚ) ≤ 24 * (d : ℚ) / (((d : ℚ) + 1) * ((d : ℚ) + 2) * ((d : ℚ) + 3)) := by positivity
      linarith
    · have key : 1 - (qH2 d [3, 1] * DeltaP d 4 / (aP d 4 * b0P d 4) + qH11 d [3, 1] / b0P d 4) =
          (32 * (d : ℚ) ^ 2 - 28 * (d : ℚ) - 12) /
            (3 * ((d : ℚ) + 2) * ((d : ℚ) + 1) ^ 2 * ((d : ℚ) - 1)) := by
        rw [e31a, e31b, ha, hb, hDel]; first | (field_simp; ring) | field_simp
      have hn : (0 : ℚ) ≤ 32 * (d : ℚ) ^ 2 - 28 * (d : ℚ) - 12 := by nlinarith [pow_nonneg hy 2, hy]
      have : (0 : ℚ) ≤ (32 * (d : ℚ) ^ 2 - 28 * (d : ℚ) - 12) /
          (3 * ((d : ℚ) + 2) * ((d : ℚ) + 1) ^ 2 * ((d : ℚ) - 1)) :=
        div_nonneg hn (mul_pos (by positivity) hD1).le
      linarith
    · have key : qH2 d [2, 2] * DeltaP d 4 / (aP d 4 * b0P d 4) + qH11 d [2, 2] / b0P d 4 = 1 := by
        rw [e22a, e22b, ha, hb, hDel]; first | (field_simp; ring) | field_simp
      linarith
    · have key : 1 - (qH2 d [2, 1, 1] * DeltaP d 4 / (aP d 4 * b0P d 4) + qH11 d [2, 1, 1] / b0P d 4) =
          4 * (2 * (d : ℚ) - 1) * ((d : ℚ) - 3) /
            (3 * ((d : ℚ) - 2) * ((d : ℚ) + 1) ^ 2 * ((d : ℚ) - 1)) := by
        rw [e211a, e211b, ha, hb, hDel]; first | (field_simp; ring) | field_simp
      have : (0 : ℚ) ≤ 4 * (2 * (d : ℚ) - 1) * ((d : ℚ) - 3) /
          (3 * ((d : ℚ) - 2) * ((d : ℚ) + 1) ^ 2 * ((d : ℚ) - 1)) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hD3.le)
          (mul_pos (mul_pos (mul_pos (by norm_num) hD2) (by positivity)) hD1).le
      linarith
    · have key : qH2 d [1, 1, 1, 1] * DeltaP d 4 / (aP d 4 * b0P d 4) + qH11 d [1, 1, 1, 1] / b0P d 4 = 1 := by
        rw [e1111a, e1111b, ha, hb, hDel]; first | (field_simp; ring) | field_simp
      linarith

#print axioms weylDim_sanity
#print axioms q_sanity_642
#print axioms hook_eq_weyl
#print axioms parts5_spec
#print axioms factsC_100
#print axioms factsC_67
#print axioms thetaC_sanity
#print axioms thmC_100
#print axioms thmC_67
#print axioms not_factsC_66
#print axioms thmD1
#print axioms thmD2

end QIT
