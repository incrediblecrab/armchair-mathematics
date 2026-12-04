```lean
set_option maxHeartbeats 2000000 in
theorem additive_block_averageSensitivity
    {m b n : ℕ} (e : (Fin (m+1) × Fin b) ≃ Fin n)
    (q : Fin (m+1) → Cube b → ℝ) (t : ℝ)
    (F : Fin (m+1) → ℝ → ℝ)
    (hF : ∀ j u, F j u =
      (∑ z : Fin m → Cube b,
        if t ≤ u + ∑ k : Fin m, q ((Equiv.swap j 0) k.succ) (z k)
        then (1 : ℝ) else 0) / (2 : ℝ)^(m*b)) :
    averageSensitivity (fun x : Cube n =>
      thresholdSign ((∑ j : Fin (m+1), q j (fun i => x (e (j,i)))) - t)) =
      ∑ j : Fin (m+1),
        (∑ i : Fin b, ∑ a : Cube b,
          |F j (q j a) - F j (q j (flipAt i a))|) / (2 : ℝ)^b := by
  classical
  let row (x : Cube n) (j : Fin (m+1)) : Cube b := fun i => x (e (j,i))
  let rest (j : Fin (m+1)) (x : Cube n) (k : Fin m) : Cube b :=
    row x ((Equiv.swap j 0) k.succ)
  let E (j : Fin (m+1)) : Cube n ≃ (Cube b × (Fin m → Cube b)) :=
    { toFun := fun x => (row x j, rest j x)
      invFun := fun az l => (Fin.cons az.1 az.2 : Fin (m+1) → Cube b)
        ((Equiv.swap j 0) (e.symm l).1) (e.symm l).2
      left_inv := by
        intro x
        funext l
        obtain ⟨⟨k,i⟩,rfl⟩ := e.surjective l
        obtain ⟨s,rfl⟩ := (Equiv.swap j 0).surjective k
        refine Fin.cases ?_ (fun k => ?_) s <;> simp [row, rest]
      right_inv := by
        rintro ⟨a,z⟩
        apply Prod.ext
        · funext i
          simp [row]
        · funext k i
          simp [rest, row] }
  have row_flip (j : Fin (m+1)) (i : Fin b) (x : Cube n) :
      row (flipAt (e (j,i)) x) j = flipAt i (row x j) := by
    funext l
    by_cases h : l = i
    · subst l
      simp [row, flipAt]
    · have he : e (j,l) ≠ e (j,i) :=
        fun h' => h (congrArg Prod.snd (e.injective h'))
      simp [row, flipAt, h, he]
  have rest_flip (j : Fin (m+1)) (i : Fin b) (x : Cube n) :
      rest j (flipAt (e (j,i)) x) = rest j x := by
    funext k l
    have h : (Equiv.swap j 0) k.succ ≠ j := by
      intro hh
      have hh' : (Equiv.swap j 0) k.succ = (Equiv.swap j 0) 0 :=
        hh.trans (by simp)
      exact Fin.succ_ne_zero k ((Equiv.swap j 0).injective hh')
    have he : e ((Equiv.swap j 0) k.succ,l) ≠ e (j,i) :=
      fun h' => h (congrArg Prod.fst (e.injective h'))
    simp [rest, row, flipAt, he]
  let energy (j : Fin (m+1)) (z : Fin m → Cube b) : ℝ :=
    ∑ k : Fin m, q ((Equiv.swap j 0) k.succ) (z k)
  let f (x : Cube n) := thresholdSign ((∑ k, q k (row x k)) - t)
  have hf (j : Fin (m+1)) (x : Cube n) :
      f x = thresholdSign (q j (row x j) + energy j (rest j x) - t) := by
    dsimp only [f]
    rw [← Equiv.sum_comp (Equiv.swap j 0) (fun k => q k (row x k)), Fin.sum_univ_succ]
    simp [energy, rest]
  let H (j : Fin (m+1)) (u : ℝ) (z : Fin m → Cube b) : ℝ :=
    if t ≤ u + energy j z then 1 else 0
  have monoH (j : Fin (m+1)) (z : Fin m → Cube b) :
      Monotone (fun u => H j u z) := by
    intro u v huv
    by_cases hu : t ≤ u + energy j z
    · have hv : t ≤ v + energy j z := hu.trans (add_le_add huv (le_refl (energy j z)))
      simp [H, hu, hv]
    · by_cases hv : t ≤ v + energy j z <;> simp [H, hu, hv]
  have indicator (j : Fin (m+1)) (u v : ℝ) (z : Fin m → Cube b) :
      (if thresholdSign (u + energy j z - t) ≠ thresholdSign (v + energy j z - t)
       then (1 : ℝ) else 0) = |H j u z - H j v z| := by
    by_cases hu : t ≤ u + energy j z <;> by_cases hv : t ≤ v + energy j z <;>
      norm_num [H, thresholdSign, sub_nonneg, hu, hv]
  have sumH (j : Fin (m+1)) (u : ℝ) :
      (∑ z, H j u z) = F j u * (2 : ℝ)^(m*b) := by
    rw [hF, div_mul_cancel₀ _ (by positivity)]
  have collapse (j : Fin (m+1)) (u v : ℝ) :
      (∑ z, |H j u z - H j v z|) = |F j u - F j v| * (2 : ℝ)^(m*b) := by
    calc
      _ = |(∑ z, H j u z) - (∑ z, H j v z)| := by
        rw [← Finset.sum_sub_distrib]
        rcases le_total u v with h | h
        · have hh (z) : H j u z - H j v z ≤ 0 := sub_nonpos.mpr (monoH j z h)
          rw [abs_of_nonpos (Finset.sum_nonpos (fun z _ => hh z))]
          simp only [fun z => abs_of_nonpos (hh z), Finset.sum_neg_distrib]
        · have hh (z) : 0 ≤ H j u z - H j v z := sub_nonneg.mpr (monoH j z h)
          rw [abs_of_nonneg (Finset.sum_nonneg (fun z _ => hh z))]
          simp only [fun z => abs_of_nonneg (hh z)]
      _ = _ := by
        simp only [sumH, ← sub_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^(m*b))]
  have count (j : Fin (m+1)) (i : Fin b) :
      ((sensitiveVertices f (e (j,i))).card : ℝ) =
        (∑ a : Cube b, |F j (q j a) - F j (q j (flipAt i a))|) *
          (2 : ℝ)^(m*b) := by
    let D (az : Cube b × (Fin m → Cube b)) : ℝ :=
      |H j (q j az.1) az.2 - H j (q j (flipAt i az.1)) az.2|
    calc
      _ = ∑ x : Cube n, if f x ≠ f (flipAt (e (j,i)) x) then (1 : ℝ) else 0 := by
        simp only [sensitiveVertices, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      _ = ∑ x : Cube n, D ((E j) x) := by
        apply Finset.sum_congr rfl
        intro x _
        change (if f x ≠ f (flipAt (e (j,i)) x) then (1 : ℝ) else 0) =
          |H j (q j (row x j)) (rest j x) - H j (q j (flipAt i (row x j))) (rest j x)|
        simp only [hf j x, hf j (flipAt (e (j,i)) x), row_flip, rest_flip]
        exact indicator j _ _ _
      _ = ∑ az, D az := (E j).sum_comp D
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        exact collapse j (q j a) (q j (flipAt i a))
  have hn : n = b + m*b := by
    calc
      n = (m+1)*b := by simpa using (Fintype.card_congr e).symm
      _ = _ := by ring
  have hp : (2 : ℝ)^n = (2 : ℝ)^b * (2 : ℝ)^(m*b) := by rw [hn, pow_add]
  have slice (j : Fin (m+1)) (i : Fin b) :
      ((sensitiveVertices f (e (j,i))).card : ℝ) / (2 : ℝ)^n =
        (∑ a : Cube b, |F j (q j a) - F j (q j (flipAt i a))|) / (2 : ℝ)^b := by
    rw [count j i, hp]
    field_simp <;> ring
  change averageSensitivity f = _
  unfold averageSensitivity
  rw [← e.sum_comp (fun l : Fin n => ((sensitiveVertices f l).card : ℝ) / (2 : ℝ)^n),
    Fintype.sum_prod_type]
  simp only [slice, Finset.sum_div]
```
