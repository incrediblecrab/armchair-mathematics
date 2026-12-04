import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


-- from e01/library/l00
open Classical in
theorem feedback_coeff_zero {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (s : Finset ι) (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  classical
  by_contra hn
  have hm : s ∈ Finset.univ.filter (fun u : Finset ι => fourierCoeff f u ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  exact (not_le_of_gt h) (Finset.le_sup (f := Finset.card) hm)

-- from e01/library/l01
open Classical in
theorem feedback_diagonal_expansion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (z : ℝ) :
    average (fun x => f x * ∏ i, (sign (x i) * z + 1)) =
      ∑ s : Finset ι, fourierCoeff f s * z ^ s.card := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by
    ext s
    simp
  have he (x : Cube ι) :
      ∏ i, (sign (x i) * z + 1) = ∑ s : Finset ι, character s x * z ^ s.card := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  simp only [he, fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

-- from e01/library/l02
open Classical in
theorem feedback_truncated_response {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (d : ℕ) (hd : fourierDegree f ≤ d) (p : ℝ) :
    (∑ x : Cube ι, f x * ∏ i, (if x i then p else 1 - p)) =
      ∑ s ∈ (Finset.univ : Finset (Finset ι)).filter (fun s => s.card ≤ d),
        fourierCoeff f s * (1 - 2 * p) ^ s.card := by
  classical
  have hk (x : Cube ι) (i : ι) :
      sign (x i) * (1 - 2 * p) + 1 = 2 * (if x i then p else 1 - p) := by
    cases h : x i <;> simp [sign, h] <;> ring
  have hu (x : Cube ι) :
      f x * (∏ i, (sign (x i) * (1 - 2 * p) + 1)) =
        (2 : ℝ) ^ Fintype.card ι * (f x * ∏ i, (if x i then p else 1 - p)) := by
    simp only [hk x, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_fun]
  calc
    _ = average (fun x => f x * ∏ i, (sign (x i) * (1 - 2 * p) + 1)) := by
      unfold average
      simp_rw [hu]
      rw [← Finset.mul_sum, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ = ∑ s : Finset ι, fourierCoeff f s * (1 - 2 * p) ^ s.card :=
      feedback_diagonal_expansion f _
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases h : s.card ≤ d
      · simp [h]
      · have hz := feedback_coeff_zero f s (lt_of_le_of_lt hd (lt_of_not_ge h))
        simp [h, hz]

-- from e01/library/l03
noncomputable section

def orbitForm (i j d : ℕ) (w z : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1 - a),
    (i.choose a : ℝ) * (j.choose b : ℝ) * w a b * z a b

def quarterOrbitBound (m k d num den : ℕ) : Prop :=
  ∀ z : ℕ → ℕ → ℝ,
    (∀ i : Fin (m + 1), ∀ j : Fin (k + 1),
      0 ≤ orbitForm i j d (fun _ _ => 1) z ∧
        orbitForm i j d (fun _ _ => 1) z ≤ 1) →
    orbitForm m k d (fun a b => 4 ^ (d - (a + b))) z = 4 ^ (d - 1) →
    (den : ℝ) * orbitForm m k d
      (fun a b => ((a : ℝ) - (b : ℝ)) * 4 ^ (d - (a + b))) z ≤
      (num : ℝ) * 4 ^ (d - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem quarterOrbitBounds :
    (∀ k ≤ 10, quarterOrbitBound (10 - k) k 3 293 170) ∧
    (∀ k ≤ 9, quarterOrbitBound (9 - k) k 4 845 464) := by
  constructor <;> intro k hk <;> interval_cases k <;> intro z h e
  all_goals
    norm_num [Fin.forall_fin_succ] at h
    norm_num [orbitForm, Finset.sum_range_succ, Nat.choose] at h e ⊢
    linarith (config := { splitHypotheses := true })

end

noncomputable section
open Classical

-- The weighted number of top monomials of the six-input cubic after composition.
def ctGateW (w : Fin 6 → ℝ) : ℝ :=
  w 0*w 1*w 2 + w 0*w 1*w 3 + w 0*w 2*w 4 + w 0*w 4*w 5 +
  w 0*w 3*w 5 + w 1*w 2*w 5 + w 1*w 4*w 5 + w 1*w 3*w 4 +
  w 2*w 3*w 4 + w 2*w 3*w 5

private theorem ctGate_shift (u : Fin 6 → ℝ) (hu : ∀ j, 0 ≤ u j) (i : Fin 6) :
    0 ≤ (1 + (u i + 1)) * ctGateW (Function.update (fun j => u j + 1) i 0) -
      ctGateW (fun j => u j + 1) := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  fin_cases i <;> norm_num [ctGateW, Function.update] <;> ring_nf <;> positivity

theorem ctGate_odds (w : Fin 6 → ℝ) (i : Fin 6) (hw : ∀ j, 1 ≤ w j) :
    ctGateW w ≤ (1 + w i) * ctGateW (Function.update w i 0) := by
  simpa only [sub_add_cancel] using sub_nonneg.mp
    (ctGate_shift (fun j => w j - 1) (fun j => sub_nonneg.mpr (hw j)) i)

theorem ctGate_affine (w : Fin 6 → ℝ) (i : Fin 6) (z : ℝ) :
    ctGateW (Function.update w i (z*w i)) =
      z * ctGateW w + (1-z) * ctGateW (Function.update w i 0) := by
  fin_cases i <;> norm_num [ctGateW, Function.update] <;> ring

-- Upgrading a minimum-weight child contracts the relative increment by 1/2.
theorem ctGate_step (w : Fin 6 → ℝ) (i : Fin 6) (hw : ∀ j, 1 ≤ w j)
    (hi : w i = 1) (q : ℝ) (hq : 1 ≤ q) :
    2 * ctGateW (Function.update w i (q*w i)) ≤ (q+1)*ctGateW w := by
  rw [ctGate_affine]
  have h := ctGate_odds w i hw
  rw [hi] at h
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h)]

-- The fraction through any child of weight ≤ q is at most q/(1+q).
theorem ctGate_share (w : Fin 6 → ℝ) (i : Fin 6) (hw : ∀ j, 1 ≤ w j)
    (q : ℝ) (hq : w i ≤ q) :
    (1+q)*(ctGateW w - ctGateW (Function.update w i 0)) ≤ q*ctGateW w := by
  have hn (j : Fin 6) : 0 ≤ Function.update w i 0 j := by
    by_cases hj : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hj]
      linarith [hw j]
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have h4 := hn 4
  have h5 := hn 5
  have ha : 0 ≤ ctGateW (Function.update w i 0) := by
    unfold ctGateW
    positivity
  nlinarith only [ctGate_odds w i hw, mul_nonneg (sub_nonneg.mpr hq) ha]

-- Apply to x_j = log(M_j/M_0). The first query costs one and can reduce
-- log-count by at most loss. Consecutive examples are at most step apart.
theorem ct_charge_chain (N : ℕ) (x v : ℕ → ℝ) (step loss : ℝ)
    (hs : 0 ≤ step) (hl : 0 < loss) (hx : x 0 = 0)
    (hstep : ∀ i < N, x (i+1) ≤ x i + step)
    (hbase : ∀ j ≤ N, 1 ≤ v j)
    (hinc : ∀ i j, i < j → j ≤ N → x i + loss ≤ x j → 1 + v i ≤ v j) :
    ∀ j ≤ N, x j ≤ (step+loss) * v j := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hpos : 0 ≤ step+loss := by linarith
    by_cases small : x j ≤ step + loss
    · have hp := mul_le_mul_of_nonneg_left (hbase j hj) hpos
      linarith only [small, hp]
    · have hex : ∃ t : ℕ, x j - loss < x t := ⟨j, by linarith⟩
      let k := Nat.find hex
      have hk : x j - loss < x k := Nat.find_spec hex
      have hkj : k ≤ j := Nat.find_min' hex (show x j - loss < x j by linarith)
      have hkn : k ≠ 0 := by
        intro hz
        rw [hz, hx] at hk
        linarith
      let i := k-1
      have hik : i < k := by dsimp [i]; omega
      have hi1 : i+1 = k := by dsimp [i]; omega
      have hlo : ¬ x j - loss < x i := Nat.find_min hex hik
      have hiN : i < N := by omega
      have hij : i < j := by omega
      have hadj := hstep i hiN
      rw [hi1] at hadj
      have hprev := ih i hij (Nat.le_of_lt hiN)
      have hgain := hinc i j hij hj (by linarith)
      have hscaled := mul_le_mul_of_nonneg_left hgain hpos
      linarith only [hk, hadj, hprev, hscaled]

theorem ct_chain_log_scale (s : ℝ) (hs : 2 ≤ s) :
    (Real.log (1 + 9/s) + Real.log (1 + 10/(s-1))) * s ≤ 29 := by
  have h : 0 < s := by linarith
  have h' : 0 < s-1 := by linarith
  have ha := Real.log_le_sub_one_of_pos (show 0 < 1 + 9/s by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0 < 1 + 10/(s-1) by positivity)
  have hc : (10 : ℝ)/(s-1) ≤ 20/s := (div_le_div_iff₀ h' h).2 (by linarith)
  apply (le_div_iff₀ h).mp
  linarith only [ha, hb, hc]

end



end Problem
