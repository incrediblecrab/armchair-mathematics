```lean
namespace EscapeWeights

theorem aggregate {X I K : Type*} [PseudoMetricSpace X] [Fintype K]
    (A : Finset I) (w : I → ℝ) (hw : ∀ j ∈ A, 0 ≤ w j)
    (x y : I → X) (n : ℕ) (level : I → ℕ) (hl : ∀ j ∈ A, level j < n)
    (G : ℕ → K → X → ℝ) (C M : ℝ) (hC : 0 < C)
    (glue : ∀ k (s : ℕ → ℝ), (∀ i, |s i| = 1) → ∀ u v : X,
      |(∑ i ∈ Finset.range n, s i * G i k u) -
       (∑ i ∈ Finset.range n, s i * G i k v)| ≤ C * dist u v)
    (hM : ∀ g : X → ℝ, (∀ u v, |g u - g v| ≤ dist u v) →
      (∑ j ∈ A, w j * |g (x j) - g (y j)|) ≤ M)
    (score : I → ℝ)
    (detect : ∀ j ∈ A, ∃ k : K,
      score j ≤ |G (level j) k (x j) - G (level j) k (y j)|) :
    (∑ j ∈ A, w j * score j) ≤ (Fintype.card K : ℝ) * (C*M) := by
  classical
  let v (k : K) (i : ℕ) (j : I) := G i k (x j) - G i k (y j)
  have single (k : K) : (∑ j ∈ A, w j * |v k (level j) j|) ≤ C*M := by
    obtain ⟨s, hs, pay⟩ := route_select_signs A w hw (v k) level n hl
    let F (z : X) := ∑ i ∈ Finset.range n, s i * G i k z
    have normed (u z : X) : |F u / C - F z / C| = |F u - F z| / C := by
      rw [← sub_div, abs_div, abs_of_pos hC]
    have lip (u z : X) : |F u / C - F z / C| ≤ dist u z := by
      rw [normed]
      exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using glue k s hs u z)
    have cap := hM (fun u => F u / C) lip
    simp only [normed, ← mul_div_assoc, ← Finset.sum_div] at cap
    have eqv (j : I) :
        (∑ i ∈ Finset.range n, s i * v k i j) = F (x j) - F (y j) := by
      simp only [F, v, mul_sub, Finset.sum_sub_distrib]
    apply pay.trans
    simp only [eqv]
    simpa only [mul_comm M C] using (div_le_iff₀ hC).mp cap
  calc
    _ ≤ ∑ j ∈ A, ∑ k : K, w j * |v k (level j) j| := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨k, hk⟩ := detect j hj
      have hk' : w j * score j ≤ w j * |v k (level j) j| :=
        mul_le_mul_of_nonneg_left hk (hw j hj)
      exact hk'.trans (Finset.single_le_sum
        (f := fun c : K => w j * |v c (level j) j|)
        (fun c _ => mul_nonneg (hw j hj) (abs_nonneg _)) (Finset.mem_univ k))
    _ = ∑ k : K, ∑ j ∈ A, w j * |v k (level j) j| := Finset.sum_comm
    _ ≤ ∑ _k : K, C*M := Finset.sum_le_sum (fun k _ => single k)
    _ = _ := by simp [nsmul_eq_mul]

theorem endpoint_bound {X I K : Type*} [PseudoMetricSpace X] [Fintype K]
    (A : Finset I) (w : I → ℝ) (hw : ∀ j ∈ A, 0 ≤ w j)
    (x y : I → X) (n : ℕ) (level : I → ℕ) (hl : ∀ j ∈ A, level j < n)
    (h : ℕ → ℝ) (R : ℕ → X → ℝ) (hR : ∀ i z, 0 ≤ R i z)
    (band : ∀ j ∈ A, dist (x j) (y j) < 2 * h (level j))
    (G : ℕ → K → X → ℝ) (C M : ℝ) (hC : 0 < C)
    (glue : ∀ k (s : ℕ → ℝ), (∀ i, |s i| = 1) → ∀ u v : X,
      |(∑ i ∈ Finset.range n, s i * G i k u) -
       (∑ i ∈ Finset.range n, s i * G i k v)| ≤ C * dist u v)
    (hM : ∀ g : X → ℝ, (∀ u v, |g u - g v| ≤ dist u v) →
      (∑ j ∈ A, w j * |g (x j) - g (y j)|) ≤ M)
    (detect : ∀ j ∈ A, ∃ k : K,
      h (level j) * max (R (level j) (x j)) (R (level j) (y j)) ≤
        |G (level j) k (x j) - G (level j) k (y j)|) :
    (∑ j ∈ A, w j * dist (x j) (y j) * max (R (level j) (x j)) (R (level j) (y j))) ≤
      2 * (Fintype.card K : ℝ) * C * M := by
  let r (j : I) := max (R (level j) (x j)) (R (level j) (y j))
  have cap := aggregate A w hw x y n level hl G C M hC glue hM
    (fun j => h (level j) * r j) detect
  calc
    _ ≤ ∑ j ∈ A, 2 * (w j * (h (level j) * r j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hr : 0 ≤ r j := (hR _ _).trans (le_max_left _ _)
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (band j hj).le (hw j hj)) hr
      change w j * dist (x j) (y j) * r j ≤ _
      linarith only [H]
    _ = 2 * (∑ j ∈ A, w j * (h (level j) * r j)) := (Finset.mul_sum ..).symm
    _ ≤ 2 * ((Fintype.card K : ℝ) * (C*M)) :=
      mul_le_mul_of_nonneg_left cap (by norm_num)
    _ = _ := by ring

end EscapeWeights
```
