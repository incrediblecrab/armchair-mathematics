```lean
open scoped BigOperators

namespace BinaryShell

local notation "Kfit" => (fun x y : ℝ =>
  (min x y)^2 * (1 - max x y)^2 * (3 * max x y - min x y - 2*x*y) / 6)

private noncomputable def orderedK (x y : ℝ) : ℝ :=
  (x^2 * ((1-y)^2 * (3*y)) - x^3 * ((1-y)^2 * (1+2*y))) / 6

noncomputable def momentPair {n : ℕ} (x u y v : Fin n → ℝ) : ℝ :=
  ((∑ k, u k * (x k)^2) * (∑ l, v l * ((1-y l)^2 * (3*y l))) -
   (∑ k, u k * (x k)^3) * (∑ l, v l * ((1-y l)^2 * (1+2*y l)))) / 6

set_option maxHeartbeats 1000000 in
theorem cell_compression (b n : ℕ) (t w : Fin b → Fin n → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ i k, |w i k| ≤ 1)
    (hord : ∀ i j, i < j → ∀ k l, t i k ≤ t j l)
    (hdiam : ∀ i k l, |t i k - t i l| ≤ δ) :
    let Q := fun i j => momentPair (t i) (w i) (t j) (w j)
    let R :=
      (∑ i, ∑ j, ∑ k, ∑ l, w i k * w j l * Kfit (t i k) (t j l)) -
        ∑ i, ∑ j, Q (min i j) (max i j)
    R = (∑ i, ∑ k, ∑ l, w i k * w i l * ((max (t i k - t i l) 0)^3 / 6)) ∧
      |R| ≤ (b : ℝ) * (n : ℝ)^2 * δ^3 / 6 := by
  classical
  let Q (i j : Fin b) := momentPair (t i) (w i) (t j) (w j)
  let G (i j : Fin b) := ∑ k, ∑ l, w i k * w j l * Kfit (t i k) (t j l)
  let D (i : Fin b) := ∑ k, ∑ l, w i k * w i l * ((max (t i k - t i l) 0)^3 / 6)
  let R := (∑ i, ∑ j, G i j) - ∑ i, ∑ j, Q (min i j) (max i j)
  change R = (∑ i, D i) ∧ |R| ≤ _
  have ordered {x y : ℝ} (h : x ≤ y) : Kfit x y = orderedK x y := by
    dsimp only
    rw [min_eq_left h, max_eq_right h]
    unfold orderedK
    ring
  have symmK (x y : ℝ) : Kfit x y = Kfit y x := by
    dsimp only
    rw [min_comm x y, max_comm x y]
    ring
  have correction (x y : ℝ) :
      Kfit x y = orderedK x y + (max (x-y) 0)^3 / 6 := by
    rcases le_total x y with h | h
    · rw [ordered h, max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [symmK x y, ordered h, max_eq_left (sub_nonneg.mpr h)]
      unfold orderedK
      ring
  have sumprod (a c : Fin n → ℝ) :
      (∑ k, a k) * (∑ l, c l) = ∑ k, ∑ l, a k * c l := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have evalQ (i j : Fin b) :
      Q i j = ∑ k, ∑ l, w i k * w j l * orderedK (t i k) (t j l) := by
    dsimp only [Q, momentPair]
    rw [sumprod, sumprod]
    simp only [div_eq_mul_inv, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    unfold orderedK
    ring
  have evalRev (i j : Fin b) :
      Q j i = ∑ k, ∑ l, w i k * w j l * orderedK (t j l) (t i k) := by
    rw [evalQ j i, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  have cell (i j : Fin b) :
      G i j - Q (min i j) (max i j) = if i = j then D i else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg h.ne, min_eq_left h.le, max_eq_right h.le, sub_eq_zero, evalQ]
      unfold G
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [ordered (hord i j h k l)]
    · rw [if_pos rfl, min_self, max_self, evalQ]
      dsimp only [G, D]
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      calc
        _ = w i k * w i l *
              (orderedK (t i k) (t i l) + (max (t i k - t i l) 0)^3 / 6) -
              w i k * w i l * orderedK (t i k) (t i l) :=
          congrArg (fun z : ℝ =>
            w i k * w i l * z - w i k * w i l * orderedK (t i k) (t i l))
            (correction (t i k) (t i l))
        _ = _ := by ring
    · rw [if_neg h.ne', min_eq_right h.le, max_eq_left h.le, sub_eq_zero, evalRev i j]
      unfold G
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [symmK (t i k) (t j l), ordered (hord j i h l k)]
  have err : R = ∑ i, D i := by
    dsimp only [R]
    simp only [← Finset.sum_sub_distrib, cell]
    simp
  have sumBound {m : ℕ} (f : Fin m → ℝ) {C : ℝ} (hf : ∀ k, |f k| ≤ C) :
      |∑ k, f k| ≤ (m : ℝ) * C := by
    calc
      _ ≤ ∑ k, |f k| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ : Finset (Fin m)) f
      _ ≤ ∑ _k : Fin m, C := Finset.sum_le_sum (fun k _ => hf k)
      _ = _ := by simp
  have term (i : Fin b) (k l : Fin n) :
      |w i k * w i l * ((max (t i k - t i l) 0)^3 / 6)| ≤ δ^3 / 6 := by
    have hp : 0 ≤ max (t i k - t i l) 0 := le_max_right _ _
    have hd : max (t i k - t i l) 0 ≤ δ :=
      max_le ((le_abs_self _).trans (hdiam i k l)) hδ
    have hprod := mul_le_mul (hw i k) (hw i l) (abs_nonneg _) zero_le_one
    have hp3 : 0 ≤ (max (t i k - t i l) 0)^3 / 6 := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hp3]
    exact (mul_le_of_le_one_left hp3 (by simpa only [one_mul] using hprod)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp hd 3) (by norm_num))
  have hD (i : Fin b) : |D i| ≤ (n : ℝ) * ((n : ℝ) * (δ^3 / 6)) := by
    unfold D
    apply sumBound
    intro k
    exact sumBound _ (term i k)
  refine ⟨err, ?_⟩
  rw [err]
  exact (sumBound D hD).trans_eq (by ring)

end BinaryShell
```
