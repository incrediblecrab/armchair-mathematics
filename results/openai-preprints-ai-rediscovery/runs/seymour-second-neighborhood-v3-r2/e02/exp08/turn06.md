```lean
open scoped Matrix

noncomputable def poolingMatrix {V : Type} [Fintype V]
    (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => if r i j then 1 else if j ∈ secondNeighbors r i then -1 else 0

private theorem pool_common_scale {V : Type} [Fintype V] (w : V → ℚ)
    (hw : ∀ i, 0 < w i) :
    ∃ (d : ℕ) (u : V → ℕ), 0 < d ∧ (∀ i, 0 < u i) ∧
      ∀ i, (u i : ℚ) = (d : ℚ) * w i := by
  classical
  have frac (q : ℚ) (hq : 0 < q) :
      ∃ (b a : ℕ), 0 < b ∧ (a : ℚ) = (b : ℚ) * q := by
    refine ⟨q.den, q.num.toNat, q.den_pos, ?_⟩
    have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have hrepr : (q.num : ℚ) / (q.den : ℚ) = q := by exact?
    have he : (q.num : ℚ) = (q.den : ℚ) * q := by
      simpa only [mul_comm q] using (div_eq_iff hd.ne').mp hrepr
    have hn : 0 ≤ (q.num : ℚ) := he ▸ (mul_pos hd hq).le
    have hn' : 0 ≤ q.num := by exact_mod_cast hn
    calc
      (q.num.toNat : ℚ) = ((q.num.toNat : ℤ) : ℚ) := by norm_cast
      _ = (q.num : ℚ) := by rw [Int.toNat_of_nonneg hn']
      _ = _ := he
  choose b a hb ha using fun i => frac (w i) (hw i)
  let d := ∏ i, b i
  have hd : 0 < d := Finset.prod_pos fun i _ => hb i
  have dvd (i : V) : b i ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose c hc using dvd
  have he (i : V) : ((a i * c i : ℕ) : ℚ) = (d : ℚ) * w i := by
    rw [Nat.cast_mul, ha i, hc i, Nat.cast_mul]
    ring
  refine ⟨d, fun i => a i * c i, hd, ?_, he⟩
  intro i
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  have hi : 0 < ((a i * c i : ℕ) : ℚ) := (he i) ▸ mul_pos hd' (hw i)
  exact_mod_cast hi

private theorem pool_weighted_gap {V : Type} [Fintype V]
    (r : V → V → Prop) (i : V) (w : V → ℚ) :
    (∑ j, poolingMatrix r i j * w j) =
      (∑ j ∈ firstNeighbors r i, w j) - ∑ j ∈ secondNeighbors r i, w j := by
  classical
  have hf (s : Finset V) :
      (∑ j ∈ s, w j) = ∑ j : V, if j ∈ s then w j else 0 := by
    have he : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
    rw [← Finset.sum_filter, he]
  rw [hf (firstNeighbors r i), hf (secondNeighbors r i), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r i j
  · have hs : j ∉ secondNeighbors r i :=
      fun hs => ((template_mem_secondNeighbors _ _ _).mp hs).2.1 h
    simp [poolingMatrix, firstNeighbors, h, hs]
  · by_cases hs : j ∈ secondNeighbors r i <;> simp [poolingMatrix, firstNeighbors, h, hs]

theorem pool_inverse_uniform_gap {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (A : Matrix V V ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (hL : A * poolingMatrix r = 1) (hR : poolingMatrix r * A = 1) :
    ∃ (d : ℕ) (u : V → ℕ), 0 < d ∧ (∀ i, 0 < u i) ∧
      ∀ i, (∑ j ∈ firstNeighbors r i, u j) = (∑ j ∈ secondNeighbors r i, u j) + d := by
  classical
  let w (i : V) := ∑ k, A i k
  have hw (i : V) : 0 < w i := by
    by_contra! h
    have hz (k : V) : A i k = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ => hA i j) (Finset.mem_univ k)).trans h) (hA i k)
    have he := congrArg (fun B : Matrix V V ℚ => B i i) hL
    simpa [Matrix.mul_apply, hz] using he
  have hMw (i : V) : (∑ j, poolingMatrix r i j * w j) = 1 := by
    calc
      _ = ∑ k, ∑ j, poolingMatrix r i j * A j k := by
        simp only [w, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ k, (1 : Matrix V V ℚ) i k := by
        change (∑ k, (poolingMatrix r * A) i k) = _
        rw [hR]
      _ = 1 := by simp [Matrix.one_apply]
  obtain ⟨d, u, hd, hu, he⟩ := pool_common_scale w hw
  refine ⟨d, u, hd, hu, fun i => ?_⟩
  have hs : (∑ j, poolingMatrix r i j * (u j : ℚ)) = (d : ℚ) := by
    simp_rw [he]
    calc
      _ = (d : ℚ) * ∑ j, poolingMatrix r i j * w j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hMw, mul_one]
  rw [pool_weighted_gap] at hs
  have heq : (∑ j ∈ firstNeighbors r i, (u j : ℚ)) =
      (∑ j ∈ secondNeighbors r i, (u j : ℚ)) + (d : ℚ) := by linarith
  exact_mod_cast heq

theorem pool_inverse_forces_notP {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (A : Matrix V V ℚ)
    (hA : ∀ i j, 0 ≤ A i j) (hL : A * poolingMatrix r = 1)
    (hR : poolingMatrix r * A = 1) : ¬ P := by
  obtain ⟨d, u, hd, hu, hgap⟩ := pool_inverse_uniform_gap r A hA hL hR
  letI (i : V) : Nonempty (Fin (u i)) := ⟨⟨0, hu i⟩⟩
  let F (i : V) := Fin (u i)
  letI : Nonempty (Sigma F) := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact ⟨⟨i, ⟨0, hu i⟩⟩⟩
  intro hP
  obtain ⟨v, hv⟩ := hP (Sigma F) (templateBlowup F r) (templateBlowup_oriented F hr)
  obtain ⟨hf, hs⟩ := templateBlowup_cards F r hr v
  rw [hf, hs] at hv
  simp only [F, Fintype.card_fin] at hv
  have := hgap v.1
  omega
```
