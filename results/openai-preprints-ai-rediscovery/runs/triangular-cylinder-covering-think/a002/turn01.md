```lean
/-- A one-fold lattice-line cover of the full `n`-fold cubic refinement of `Q`
descends to a one-fold cover of `Q` at most `1/n²` as expensive. The directions
can be any integer vectors: they need not be coordinate axes or even primitive. -/
theorem multiAxis_oneFold_grid_descent (m n : ℕ) (hn : 0 < n)
    (Q : Set (Fin 3 → ℤ)) (d b : Fin m → Fin 3 → ℤ) (w : Fin m → ℝ)
    (h : ∀ x ∈ Q, ∀ s : Fin 3 → Fin n, ∃ (i : Fin m) (k : ℤ),
      ∀ j, (n : ℤ) * x j + ((s j).val : ℤ) = b i j + k * d i j) :
    ∃ (S : Finset (Fin m × Fin n)) (c : Fin m × Fin n → Fin 3 → ℤ),
      (∀ x ∈ Q, ∃ v ∈ S, ∃ k : ℤ, ∀ j, x j = c v j + k * d v.1 j) ∧
      (n : ℝ)^2 * (∑ v ∈ S, w v.1) ≤ ∑ i, w i := by
  classical
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have splitZ (z : ℤ) : ∃ q : ℤ, ∃ r : Fin n, z = (n : ℤ)*q + (r.val : ℤ) := by
    have h₀ := Int.emod_nonneg z hnz.ne'
    have h₁ := Int.emod_lt_of_pos z hnz
    refine ⟨z / (n : ℤ), ⟨(z % (n : ℤ)).toNat, by omega⟩, ?_⟩
    change z = (n : ℤ) * (z / (n : ℤ)) + ((z % (n : ℤ)).toNat : ℤ)
    rw [Int.toNat_of_nonneg h₀]
    simpa only [add_comm, mul_comm] using (Int.emod_add_ediv z (n : ℤ)).symm
  choose quo rem hqr using splitZ
  have uniqueQR (A B : ℤ) (u v : Fin n)
      (hh : (n : ℤ)*A + (u.val : ℤ) = (n : ℤ)*B + (v.val : ℤ)) :
      A = B ∧ u = v := by
    have hu : (u.val : ℤ) < n := by exact_mod_cast u.isLt
    have hv : (v.val : ℤ) < n := by exact_mod_cast v.isLt
    have hu₀ : 0 ≤ (u.val : ℤ) := by positivity
    have hv₀ : 0 ≤ (v.val : ℤ) := by positivity
    have he : A = B := by
      rcases lt_trichotomy A B with hab | hab | hab
      · have H := mul_le_mul_of_nonneg_left (show A+1 ≤ B by omega) hnz.le
        exfalso
        linarith only [hh, H, hu, hv₀]
      · exact hab
      · have H := mul_le_mul_of_nonneg_left (show B+1 ≤ A by omega) hnz.le
        exfalso
        linarith only [hh, H, hv, hu₀]
    refine ⟨he, Fin.ext ?_⟩
    rw [he] at hh
    exact_mod_cast (add_left_cancel hh : (u.val : ℤ) = (v.val : ℤ))

  -- Splitting the line parameter modulo n assigns each fine line's n
  -- sublines to offsets. Each subline is charged at just one offset.
  let p (v : Fin m × Fin n) (j : Fin 3) := b v.1 j + (v.2.val : ℤ) * d v.1 j
  let tag (v : Fin m × Fin n) (j : Fin 3) := rem (p v j)
  let c (v : Fin m × Fin n) (j : Fin 3) := quo (p v j)
  let S (s : Fin 3 → Fin n) := Finset.univ.filter (fun v : Fin m × Fin n => tag v = s)
  have cover (s : Fin 3 → Fin n) (x : Fin 3 → ℤ) (hx : x ∈ Q) :
      ∃ v ∈ S s, ∃ k : ℤ, ∀ j, x j = c v j + k * d v.1 j := by
    obtain ⟨i, k, hk⟩ := h x hx s
    let v : Fin m × Fin n := (i, rem k)
    have coord (j : Fin 3) :
        x j - quo k * d i j = c v j ∧ s j = tag v j := by
      apply uniqueQR
      calc
        (n : ℤ) * (x j - quo k * d i j) + ((s j).val : ℤ) = p v j := by
          change (n : ℤ) * (x j - quo k * d i j) + ((s j).val : ℤ) =
            b i j + ((rem k).val : ℤ) * d i j
          linear_combination (hk j) + (d i j) * (hqr k)
        _ = (n : ℤ) * c v j + ((tag v j).val : ℤ) := hqr _
    have ht : tag v = s := funext fun j => (coord j).2.symm
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, quo k, ?_⟩
    intro j
    change x j = c v j + quo k * d i j
    linarith only [(coord j).1]

  let cost (s : Fin 3 → Fin n) : ℝ := ∑ v ∈ S s, w v.1
  have hsum : (∑ s : Fin 3 → Fin n, cost s) = (n : ℝ) * ∑ i, w i := by
    calc
      _ = ∑ v : Fin m × Fin n, ∑ s : Fin 3 → Fin n,
            if tag v = s then w v.1 else 0 := by
        simp only [cost, S, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = ∑ v : Fin m × Fin n, w v.1 := by simp
      _ = _ := by simp [Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]
  obtain ⟨s, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3 → Fin n))
    cost ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨S s, c, fun x hx => cover s x hx, ?_⟩
  change (n : ℝ)^2 * cost s ≤ ∑ i, w i
  apply (mul_le_mul_left₀ hnr).mp
  calc
    (n : ℝ) * ((n : ℝ)^2 * cost s) = ∑ _t : Fin 3 → Fin n, cost s := by
      simp [Fintype.card_fun, nsmul_eq_mul] <;> ring
    _ ≤ ∑ t : Fin 3 → Fin n, cost t := Finset.sum_le_sum fun t ht => hmin t ht
    _ = _ := hsum
```
