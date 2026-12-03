```lean
namespace PrivateOneSide
open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem row_budget (M B L : Matrix V V ℚ) (d : V) (y : V → ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hLd : ∀ i, L i d = 0)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) (k : V) :
    y k + ((y ᵥ* L) ᵥ* B) k ≤ (y ᵥ* M) d * B d k := by
  let a := (y ᵥ* M) d
  let e : V → ℚ := Pi.single d a
  have hdom (j : V) : (y ᵥ* (M + L)) j ≤ e j := by
    by_cases h : j = d
    · subst j
      have hz : (y ᵥ* L) d = 0 := by
        change (∑ i, y i * L i d) = 0
        simp [hLd]
      rw [vecMul_add]
      simp [hz, a, e]
    · simpa [e, Pi.single_apply, h, Ne.symm h] using hyN j h
  have hmul : ((y ᵥ* (M + L)) ᵥ* B) k ≤ (e ᵥ* B) k :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hdom j) (hB j k))
  have he : (e ᵥ* B) k = a * B d k := single_dotProduct (fun j => B j k) a d
  rw [vecMul_add, add_vecMul, vecMul_vecMul, hMB, vecMul_one, he] at hmul
  exact hmul

theorem private_entry (M B L : Matrix V V ℚ) (d : V) (y : V → ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hLd : ∀ i, L i d = 0)
    (hL : ∀ i j, 0 ≤ L i j) (hy : ∀ i, 0 ≤ y i)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) (i j k : V) :
    y k + y i * L i j * B j k ≤ (y ᵥ* M) d * B d k := by
  have hn (t : V) : 0 ≤ (y ᵥ* L) t :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hy s) (hL s t))
  have hi : y i * L i j ≤ (y ᵥ* L) j :=
    Finset.single_le_sum (fun s _ => mul_nonneg (hy s) (hL s j)) (Finset.mem_univ i)
  have hj : (y ᵥ* L) j * B j k ≤ ((y ᵥ* L) ᵥ* B) k :=
    Finset.single_le_sum (fun t _ => mul_nonneg (hn t) (hB t k)) (Finset.mem_univ j)
  exact (add_le_add_right ((mul_le_mul_of_nonneg_right hi (hB j k)).trans hj) _).trans
    (row_budget M B L d y hMB hB hLd hyN k)

theorem clean_pred_of_zero_diag (M B L : Matrix V V ℚ) (d : V) (y : V → ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hLd : ∀ i, L i d = 0)
    (hL : ∀ i j, 0 ≤ L i j) (hy : ∀ i, 0 ≤ y i) (hpos : ∃ k, 0 < y k)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) (hdd : B d d = 0) :
    ∃ i, 0 < y i ∧ 0 < M i d ∧ ∀ j, 0 < L i j → B j d = 0 := by
  obtain ⟨k, hk⟩ := hpos
  have hb := private_entry M B L d y hMB hB hLd hL hy hyN d d k
  rw [hLd, mul_zero, zero_mul, add_zero] at hb
  have ha : 0 < (y ᵥ* M) d := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (hB d k)]
  have hex : ∃ i, 0 < y i * M i d := by
    by_contra! hn
    exact (not_le_of_gt ha) (Finset.sum_nonpos (fun i _ => hn i))
  obtain ⟨i, hi⟩ := hex
  rcases mul_pos_iff.mp hi with ⟨hyi, hmi⟩ | ⟨hyi, _⟩
  · refine ⟨i, hyi, hmi, fun j hj => ?_⟩
    apply le_antisymm _ (hB j d)
    by_contra! hbd
    have hh := private_entry M B L d y hMB hB hLd hL hy hyN i j d
    rw [hdd, mul_zero] at hh
    linarith [hy d, mul_pos (mul_pos hyi hj) hbd]
  · exact False.elim ((not_lt_of_ge (hy i)) hyi)

end PrivateOneSide
```
