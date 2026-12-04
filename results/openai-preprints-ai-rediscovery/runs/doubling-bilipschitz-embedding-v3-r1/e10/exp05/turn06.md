```lean
namespace CyclicSpectralBudget

private theorem scale_budget (n : ℕ) (e v : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ve : ∀ j, 0 ≤ v j)
    (he : ∀ j ≤ n, 0 ≤ e j ∧ e j ≤ M)
    (half : ∀ j, 2 * v (j+1) = v j)
    (cap : ∀ j < n, e j ≤ 4 * v j)
    (grow : ∀ j < n, M ≤ v j → 3 * e j ≤ 2 * e (j+1)) :
    ∑ j ∈ Finset.range n, e j ≤ 11*M := by
  let R (j : ℕ) := if M ≤ v j then 11*M - 2*e j else 8*v j
  have step (j : ℕ) (hj : j < n) : e j + R (j+1) ≤ R j := by
    by_cases h : M ≤ v j
    · by_cases h' : M ≤ v (j+1)
      · simp only [R, if_pos h, if_pos h']
        linarith only [grow j hj h]
      · simp only [R, if_pos h, if_neg h']
        linarith only [h', (he j hj.le).2]
    · have h' : ¬ M ≤ v (j+1) := by
        linarith only [h, half j, ve (j+1)]
      simp only [R, if_neg h, if_neg h']
      linarith only [half j, cap j hj]
  have pay (k : ℕ) (hk : k ≤ n) :
      (∑ j ∈ Finset.range k, e j) + R k ≤ R 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih (by omega), step k (by omega)]
  have first : R 0 ≤ 11*M := by
    dsimp only [R]
    split_ifs with h <;> linarith only [hM, (he 0 (Nat.zero_le n)).1, *]
  have last : 0 ≤ R n := by
    dsimp only [R]
    split_ifs <;> linarith only [hM, (he n le_rfl).2, ve n]
  linarith only [pay n le_rfl, first, last]

theorem sparse_dyadic_lower_bound {I : Type*} (s : Finset I)
    (a : I → ℝ) (z : I → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (n : ℕ) (U : ℝ)
    (fit : ∀ j ≤ n,
      (2 : ℝ)^j ≤ ∑ i ∈ s, (a i * ‖z i ^ (2^j : ℕ) - 1‖)^2 ∧
      (∑ i ∈ s, (a i * ‖z i ^ (2^j : ℕ) - 1‖)^2) ≤ U * (2 : ℝ)^j) :
    (n : ℝ) ≤ 11 * U * s.card := by
  let p (i : I) (j : ℕ) := z i ^ (2^j : ℕ)
  let v (i : I) (j : ℕ) := (a i)^2 / (2 : ℝ)^j
  let e (i : I) (j : ℕ) := v i j * ‖p i j - 1‖^2
  have v0 (i : I) (j : ℕ) : 0 ≤ v i j := by dsimp [v]; positivity
  have e0 (i : I) (j : ℕ) : 0 ≤ e i j := mul_nonneg (v0 i j) (sq_nonneg _)
  have total (j : ℕ) (hj : j ≤ n) :
      1 ≤ ∑ i ∈ s, e i j ∧ (∑ i ∈ s, e i j) ≤ U := by
    have H : (∑ i ∈ s, e i j) =
        (∑ i ∈ s, (a i * ‖z i ^ (2^j : ℕ) - 1‖)^2) / (2 : ℝ)^j := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [e, v, p]
      ring
    rw [H]
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      simpa only [one_mul] using (fit j hj).1
    · exact (div_le_iff₀ (by positivity)).mpr (fit j hj).2
  have hU : 0 < U := by
    obtain ⟨L, R⟩ := total 0 (Nat.zero_le n)
    linarith only [L, R]
  have per (i : I) (hi : i ∈ s) (j : ℕ) (hj : j ≤ n) : e i j ≤ U :=
    (Finset.single_le_sum (f := fun t => e t j) (fun t _ => e0 t j) hi).trans
      (total j hj).2
  have budget (i : I) (hi : i ∈ s) : ∑ j ∈ Finset.range n, e i j ≤ 11*U := by
    have half (j : ℕ) : 2 * v i (j+1) = v i j := by
      dsimp only [v]
      rw [pow_succ]
      field_simp <;> ring
    have para (j : ℕ) : ‖p i j - 1‖^2 + ‖p i j + 1‖^2 = 4 := by
      have unit : ‖p i j‖ = 1 := by simp [p, norm_pow, hz i hi]
      rw [norm_sub_sq_real, norm_add_sq_real, unit, norm_one]
      ring
    apply scale_budget n (e i) (v i) U hU.le (v0 i)
      (fun j hj => ⟨e0 i j, per i hi j hj⟩) half
    · intro j _
      calc
        e i j ≤ v i j * 4 := mul_le_mul_of_nonneg_left
          (by linarith only [para j, sq_nonneg ‖p i j + 1‖]) (v0 i j)
        _ = _ := mul_comm .. 
    · intro j hj large
      have small : ‖p i j - 1‖^2 ≤ 1 := by
        apply (le_of_mul_le_mul_left ?_ (hU.trans_le large) : _ ≤ _)
        simpa only [mul_one] using (per i hi j hj.le).trans large
      have q : p i (j+1) = p i j ^ 2 := by
        dsimp only [p]
        rw [pow_succ (2 : ℕ) j, pow_mul]
      have factor : ‖p i (j+1) - 1‖^2 = ‖p i j - 1‖^2 * ‖p i j + 1‖^2 := by
        rw [q, show p i j ^ 2 - 1 = (p i j - 1)*(p i j + 1) by ring,
          norm_mul, mul_pow]
      have next : 2 * e i (j+1) = e i j * ‖p i j + 1‖^2 := calc
        _ = (2*v i (j+1)) * (‖p i j - 1‖^2 * ‖p i j + 1‖^2) := by
          rw [← factor]
          dsimp only [e]
          ring
        _ = _ := by rw [half]; dsimp only [e]; ring
      rw [next, mul_comm 3]
      exact mul_le_mul_of_nonneg_left (by linarith only [para j, small]) (e0 i j)
  calc
    (n : ℝ) = ∑ _j ∈ Finset.range n, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ Finset.range n, ∑ i ∈ s, e i j :=
      Finset.sum_le_sum fun j hj => (total j (Finset.mem_range.mp hj).le).1
    _ = ∑ i ∈ s, ∑ j ∈ Finset.range n, e i j := Finset.sum_comm
    _ ≤ ∑ _i ∈ s, 11*U := Finset.sum_le_sum budget
    _ = _ := by simp [mul_comm]

end CyclicSpectralBudget
```
