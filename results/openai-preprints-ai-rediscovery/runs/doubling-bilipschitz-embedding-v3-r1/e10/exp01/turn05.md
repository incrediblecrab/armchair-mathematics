```lean
namespace SignedRouting

variable {X I E : Type*}

noncomputable def boundary [Fintype I] (p q : I → X) (F : I → ℝ) (x : X) : ℝ := by
  classical
  exact ∑ i, ((if p i = x then F i else 0) - (if q i = x then F i else 0))

theorem pairing [Fintype X] [Fintype I] (p q : I → X) (F : I → ℝ) (g : X → ℝ) :
    ∑ x, boundary p q F x * g x = ∑ i, F i * (g (p i) - g (q i)) := by
  classical
  simp only [boundary, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]

def Routes [Fintype I] [Fintype E] (p q : I → X) (w : I → ℝ)
    (u v : E → X) (len : E → ℝ) (B : ℝ) : Prop :=
  ∀ s : I → ℝ, (∀ i, |s i| = 1) → ∃ F : E → ℝ,
    boundary u v F = boundary p q (fun i => s i * w i) ∧
    (∑ e, |F e| * len e) ≤ B

theorem scalar_certificate [Fintype X] [Fintype I] [Fintype E]
    {p q : I → X} {w : I → ℝ} {u v : E → X} {len : E → ℝ} {B : ℝ}
    (hroute : Routes p q w u v len B) (g : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ e, |g (u e) - g (v e)| ≤ len e * L) :
    (∑ i, w i * |g (p i) - g (q i)|) ≤ B * L := by
  classical
  let s (i : I) : ℝ := if 0 ≤ g (p i) - g (q i) then 1 else -1
  obtain ⟨F, heq, hcost⟩ := hroute s (fun i => by dsimp [s]; split <;> norm_num)
  calc
    _ = ∑ i, (s i * w i) * (g (p i) - g (q i)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 ≤ g (p i) - g (q i)
      · simp only [s, if_pos h, abs_of_nonneg h, one_mul]
      · simp only [s, if_neg h, abs_of_neg (lt_of_not_ge h), neg_one_mul, neg_mul, mul_neg]
    _ = ∑ e, F e * (g (u e) - g (v e)) := by
      rw [← pairing p q _ g, ← pairing u v F g, heq]
    _ ≤ ∑ e, (|F e| * len e) * L := by
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ |F e * (g (u e) - g (v e))| := le_abs_self _
        _ ≤ (|F e| * len e) * L := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hg e) (abs_nonneg _)
    _ = (∑ e, |F e| * len e) * L := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost hL

theorem coordinate_bounds {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    (∀ i, dist (x i) (y i) ≤ dist x y) ∧
    dist x y ≤ ∑ i, dist (x i) (y i) := by
  classical
  let d (i : Fin k) := dist (x i) (y i)
  have hn (i : Fin k) : 0 ≤ d i := dist_nonneg
  have he : dist x y = Real.sqrt (∑ i, (d i)^2) := EuclideanSpace.dist_eq x y
  rw [he]
  constructor
  · intro i
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun j => (d j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · change Real.sqrt _ ≤ ∑ i, d i
    have H : ∑ i, (d i)^2 ≤ (∑ i, d i)^2 := by
      rw [sq (∑ i, d i), Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hn j) hi) (hn i)
    simpa only [Real.sqrt_sq (Finset.sum_nonneg (fun j _ => hn j))] using Real.sqrt_le_sqrt H

theorem chart_barrier {S : Set RealL2} [Fintype S] [Fintype I] [Fintype E]
    (p q : I → S) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i * dist (p i) (q i)) = 1)
    (u v : E → S) (B : ℝ)
    (hr : Routes p q w u v (fun e => dist (u e) (v e)) B)
    {k : ℕ} (f : S → EuclideanSpace ℝ (Fin k)) (a D : ℝ) (ha : 0 < a) (hD : 1 ≤ D)
    (hf : ∀ x y, a * dist x y ≤ dist (f x) (f y) ∧ dist (f x y) (f y) ≤ D*a*dist x y) :
    1 ≤ (k : ℝ) * D * B := by
  classical
  let g (j : Fin k) (x : S) : ℝ := f x j
  have coord (j : Fin k) : (∑ i, w i * |g j (p i) - g j (q i)|) ≤ B*(D*a) := by
    apply scalar_certificate hr _ _ (by positivity)
    intro e
    change dist (f (u e) j) (f (v e) j) ≤ _
    exact ((coordinate_bounds _ _).1 j).trans (by simpa only [mul_comm (D*a)] using (hf (u e) (v e)).2)
  have H : a ≤ (k : ℝ) * (B * (D*a)) := calc
    a = a * (∑ i, w i * dist (p i) (q i)) := by rw [hn, mul_one]
    _ = ∑ i, w i * (a * dist (p i) (q i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, w i * (∑ j, |g j (p i) - g j (q i)|) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact ((hf _ _).1).trans (coordinate_bounds _ _).2
    _ = ∑ j, ∑ i, w i * |g j (p i) - g j (q i)| := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j : Fin k, B * (D*a) := Finset.sum_le_sum fun j _ => coord j
    _ = _ := by simp
  by_contra! h
  have ht := mul_lt_mul_of_pos_right h ha
  linarith only [H, ht]

end SignedRouting
```
