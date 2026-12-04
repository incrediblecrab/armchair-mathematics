```lean
open scoped BigOperators

theorem galerkin_shift_pairs {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (m : G) (h : G → ℝ) :
    (∑ k ∈ s.filter (fun k => k + m ∈ s), h k * h (k+m)) ≤ ∑ k ∈ s, (h k)^2 := by
  let F := s.filter (fun k => k + m ∈ s)
  have hsub : F.image (fun k => k + m) ⊆ s := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hk).2
  have ht : (∑ k ∈ F, (h (k+m))^2) ≤ ∑ k ∈ s, (h k)^2 := calc
    _ = ∑ j ∈ F.image (fun k => k + m), (h j)^2 := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact add_right_cancel hab
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have hs : (∑ k ∈ F, (h k)^2) ≤ ∑ k ∈ s, (h k)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
  have hp : (∑ k ∈ F, 2 * (h k * h (k+m))) ≤
      ∑ k ∈ F, ((h k)^2 + (h (k+m))^2) := by
    exact Finset.sum_le_sum fun k _ => by nlinarith only [sq_nonneg (h k - h (k+m))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hp
  change (∑ k ∈ F, h k * h (k+m)) ≤ _
  linarith only [hs, ht, hp]

theorem galerkin_fourier_tail_abs {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s shifts : Finset G) (r e w : G → ℝ) (q : G → G → ℝ)
    (N : ℝ) (hN : 0 < N) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i, 0 ≤ e i) (hw : ∀ i, 0 ≤ w i) (hcut : ∀ k ∈ s, N ≤ r k)
    (hq : ∀ m ∈ shifts, ∀ k ∈ s, k+m ∈ s →
      |q m k| ≤ (r (k+m) * e (k+m)) * w m * ((r k + r m) * e k)) :
    |∑ m ∈ shifts, ∑ k ∈ s.filter (fun k => k+m ∈ s), q m k| ≤
      (∑ m ∈ shifts, w m * (1 + r m/N)) * ∑ k ∈ s, (r k * e k)^2 := by
  let z := fun k => r k * e k
  have hz (k : G) : 0 ≤ z k := mul_nonneg (hr k) (he k)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ m ∈ shifts, |∑ k ∈ s.filter (fun k => k+m ∈ s), q m k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      let F := s.filter (fun k => k+m ∈ s)
      let c := w m * (1 + r m/N)
      have hc : 0 ≤ c := mul_nonneg (hw m) (by linarith only [div_nonneg (hr m) hN.le])
      change |∑ k ∈ F, q m k| ≤ c * ∑ k ∈ s, (z k)^2
      calc
        _ ≤ ∑ k ∈ F, |q m k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ F, c * (z k * z (k+m)) := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hks, hms⟩ := Finset.mem_filter.mp hk
          have hmN : r m ≤ r m / N * r k := calc
            r m = r m / N * N := (div_mul_cancel₀ _ hN.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (hcut k hks) (div_nonneg (hr m) hN.le)
          have hh : r k + r m ≤ (1 + r m/N) * r k := by linarith only [hmN]
          have hh' := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hh (he k)) (mul_nonneg (hz (k+m)) (hw m))
          exact (hq m hm k hks hms).trans (hh'.trans_eq (by dsimp only [z, c]; ring))
        _ = c * ∑ k ∈ F, z k * z (k+m) := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (galerkin_shift_pairs s m z) hc

theorem galerkin_sharp_tail {G : Type*} (s : Finset G) (r e : G → ℝ)
    {C N ν : ℝ} (hν : 0 ≤ ν) (hN : 0 ≤ N) (hc : 2*C ≤ ν*N)
    (hcut : ∀ k ∈ s, N ≤ r k) :
    C * (∑ k ∈ s, (r k * e k)^2) - ν/4 * (∑ k ∈ s, (r k)^3 * (e k)^2) ≤
      (C*N - ν*N^2/4) * ∑ k ∈ s, r k * (e k)^2 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have h := hcut k hk
  have ht : C - ν*(r k+N)/4 ≤ 0 := by
    nlinarith only [hc, mul_le_mul_of_nonneg_left h hν]
  have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) ht
  have hq := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hN.trans h) (sq_nonneg (e k))) hp
  nlinarith only [hq]
```
