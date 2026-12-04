```lean
def foldAtBits {n : ℕ} (i j : Fin n) (b : Bool) (x : Cube n) : Cube n :=
  Function.update x i (if b then !(x j) else x j)

private noncomputable def pfDist (a b : ℝ) : ℝ :=
  if a = b then 0 else 1

private noncomputable def pfDir {n : ℕ} (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  ∑ x : Cube n, pfDist (f x) (f (flipAt i x))

private theorem pf_total {n : ℕ} (f : Cube n → ℝ) :
    averageSensitivity f * (2 : ℝ)^n = ∑ i, pfDir f i := by
  classical
  unfold averageSensitivity
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_cancel₀ _ (by positivity)]
  calc
    ((sensitiveVertices f i).card : ℝ) =
        ∑ _x ∈ sensitiveVertices f i, (1 : ℝ) := by simp
    _ = pfDir f i := by
      rw [sensitiveVertices, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : f x = f (flipAt i x) <;> simp [pfDist, h]

private theorem pf_back {n : ℕ} (i : Fin n) (x : Cube n) :
    flipAt i (flipAt i x) = x := by
  funext k
  by_cases h : k = i <;> simp [flipAt, h]

private theorem pf_sum_flip {n : ℕ} (i : Fin n) (u : Cube n → ℝ) :
    (∑ x : Cube n, u (flipAt i x)) = ∑ x : Cube n, u x := by
  let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, pf_back i, pf_back i⟩
  exact e.sum_comp u

private theorem pf_mass {n : ℕ} (i j : Fin n) (u : Cube n → ℝ) :
    (∑ x : Cube n, u (foldAtBits i j false x)) +
      (∑ x : Cube n, u (foldAtBits i j true x)) = 2 * ∑ x : Cube n, u x := by
  have upd (x : Cube n) : Function.update x i (x i) = x := by
    funext k
    by_cases h : k = i <;> simp [h]
  have point (x : Cube n) :
      u (foldAtBits i j false x) + u (foldAtBits i j true x) =
        u x + u (flipAt i x) := by
    by_cases h : x j = x i
    · simp [foldAtBits, flipAt, h, upd]
    · have he : x j = !(x i) := by
        cases hi : x i <;> cases hj : x j <;> simp_all
      simp [foldAtBits, flipAt, he, upd, add_comm]
  rw [← Finset.sum_add_distrib]
  simp_rw [point]
  rw [Finset.sum_add_distrib, pf_sum_flip]
  ring

private theorem pf_step {n : ℕ} (i j k : Fin n) (hij : i ≠ j)
    (b : Bool) (x : Cube n) :
    foldAtBits i j b (flipAt k x) =
      if k = i then foldAtBits i j b x
      else if k = j then flipAt i (flipAt j (foldAtBits i j b x))
      else flipAt k (foldAtBits i j b x) := by
  by_cases hi : k = i
  · subst k
    simp only [if_pos rfl]
    funext l
    by_cases hl : l = i <;> simp [foldAtBits, flipAt, hl, Ne.symm hij]
  · by_cases hj : k = j
    · subst k
      simp only [if_neg (Ne.symm hij), if_pos rfl]
      funext l
      cases b <;> by_cases hl : l = i <;> by_cases hm : l = j <;>
        simp_all [foldAtBits, flipAt, Ne.symm hij]
    · simp only [if_neg hi, if_neg hj]
      funext l
      by_cases hl : l = i <;> by_cases hm : l = k <;>
        simp_all [foldAtBits, flipAt, Ne.symm hi, Ne.symm hj]

private theorem pf_dirs {n : ℕ} (f : Cube n → ℝ) (i j k : Fin n) (hij : i ≠ j) :
    pfDir (fun x => f (foldAtBits i j false x)) k +
      pfDir (fun x => f (foldAtBits i j true x)) k =
        if k = i then 0 else if k = j then
          2 * ∑ x : Cube n, pfDist (f x) (f (flipAt i (flipAt j x)))
        else 2 * pfDir f k := by
  classical
  unfold pfDir
  simp_rw [pf_step i j k hij]
  by_cases hi : k = i
  · simp [hi, pfDist]
  · by_cases hj : k = j
    · simp only [if_neg hi, if_pos hj]
      exact pf_mass i j (fun x => pfDist (f x) (f (flipAt i (flipAt j x))))
    · simp only [if_neg hi, if_neg hj]
      exact pf_mass i j (fun x => pfDist (f x) (f (flipAt k x)))

private theorem pf_triangle {a b c : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    pfDist b c + 2 * (pfDist a c * pfDist a b) = pfDist a c + pfDist a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num [pfDist]

/-- Identifying two bits with a uniformly chosen relative sign loses exactly
twice the mass of vertices simultaneously pivotal in both directions. The
folds are written on the original cube with coordinate `i` now unused. -/
theorem pairFoldInfluenceLoss {n : ℕ} (f : Cube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (i j : Fin n) (hij : i ≠ j) :
    (averageSensitivity f -
      (averageSensitivity (fun x => f (foldAtBits i j false x)) +
       averageSensitivity (fun x => f (foldAtBits i j true x))) / 2) * (2 : ℝ)^n =
      2 * ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) := by
  classical
  let F (b : Bool) (x : Cube n) := f (foldAtBits i j b x)
  let D := ∑ x : Cube n, pfDist (f x) (f (flipAt i (flipAt j x)))
  let U := ∑ x : Cube n,
    pfDist (f x) (f (flipAt i x)) * pfDist (f x) (f (flipAt j x))
  have diag : D + 2 * U = pfDir f i + pfDir f j := by
    dsimp only [D, U, pfDir]
    have he := pf_sum_flip j (fun x => pfDist (f (flipAt j x)) (f (flipAt i x)))
    simp only [pf_back] at he
    rw [he, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ =>
      pf_triangle (hf x) (hf (flipAt j x)) (hf (flipAt i x))
  have point (k : Fin n) :
      pfDir (F false) k + pfDir (F true) k +
        (if k = i then 2 * pfDir f i else 0) + (if k = j then 2 * pfDir f j else 0) =
      2 * pfDir f k + (if k = j then 2 * D else 0) := by
    dsimp only [F]
    rw [pf_dirs f i j k hij]
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j
      · subst k
        simp [Ne.symm hij, D, add_comm]
      · simp [hi, hj]
  have hs := congrArg (fun u : Fin n → ℝ => ∑ k, u k) (funext point)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hU : U = ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) := by
    let V := sensitiveVertices f i ∩ sensitiveVertices f j
    have hv : Finset.univ.filter (fun x : Cube n => x ∈ V) = V := by
      ext x
      simp
    calc
      U = ∑ _x ∈ Finset.univ.filter (fun x : Cube n => x ∈ V), (1 : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hi : f x = f (flipAt i x) <;>
          by_cases hj : f x = f (flipAt j x) <;>
          simp [V, sensitiveVertices, pfDist, hi, hj]
      _ = _ := by simp [hv, V]
  change (averageSensitivity f -
    (averageSensitivity (F false) + averageSensitivity (F true)) / 2) * (2 : ℝ)^n = _
  rw [← hU]
  linarith only [pf_total f, pf_total (F false), pf_total (F true), hs, diag]
```
