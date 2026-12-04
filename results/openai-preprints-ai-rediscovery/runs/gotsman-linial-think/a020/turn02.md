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

private theorem pf_overlap {n : ℕ} (f : Cube n → ℝ) (i j : Fin n) :
    (∑ x : Cube n, pfDist (f x) (f (flipAt i x)) * pfDist (f x) (f (flipAt j x))) =
      ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) := by
  classical
  let V := sensitiveVertices f i ∩ sensitiveVertices f j
  have hv : Finset.univ.filter (fun x : Cube n => x ∈ V) = V := by
    ext x
    simp
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : Cube n => x ∈ V), (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hi : f x = f (flipAt i x) <;>
        by_cases hj : f x = f (flipAt j x) <;>
        simp [V, sensitiveVertices, pfDist, hi, hj]
    _ = _ := by rw [hv]; simp [V]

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
  have hU : U = ((sensitiveVertices f i ∩ sensitiveVertices f j).card : ℝ) :=
    pf_overlap f i j
  change (averageSensitivity f -
    (averageSensitivity (F false) + averageSensitivity (F true)) / 2) * (2 : ℝ)^n = _
  rw [← hU]
  linarith only [pf_total f, pf_total (F false), pf_total (F true), hs, diag]

noncomputable def foldLocalSensitivity {n : ℕ} (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, if f x = f (flipAt i x) then (0 : ℝ) else 1

/-- If every pair identification loses at least the influence required of a
square-root record, at least one seventh of all sensitive edge endpoints lie
at vertices with more than `(n+7)/8` sensitive coordinates. -/
theorem pairFoldLargeStars {n : ℕ} (hn : 2 ≤ n) (f : Cube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hdrop : ∀ i j : Fin n, i ≠ j →
      averageSensitivity f ≤ 2 * (n : ℝ) * (averageSensitivity f -
        (averageSensitivity (fun x => f (foldAtBits i j false x)) +
         averageSensitivity (fun x => f (foldAtBits i j true x))) / 2)) :
    averageSensitivity f * (2 : ℝ)^n ≤
      7 * ∑ x : Cube n, if (n : ℝ) + 7 < 8 * foldLocalSensitivity f x
        then foldLocalSensitivity f x else 0 := by
  classical
  let A := averageSensitivity f * (2 : ℝ)^n
  let a (i : Fin n) (x : Cube n) := pfDist (f x) (f (flipAt i x))
  let s := foldLocalSensitivity f
  have hstar (x : Cube n) : (∑ i, a i x) = s x := rfl
  have htot : (∑ i, ∑ x, a i x) = A := (pf_total f).symm
  have hmass : (∑ x, s x) = A := by
    simp_rw [← hstar]
    rw [Finset.sum_comm]
    exact htot
  have hidem (i : Fin n) (x : Cube n) : a i x * a i x = a i x := by
    by_cases h : f x = f (flipAt i x) <;> simp [a, pfDist, h]
  have hpairs (i j : Fin n) :
      A ≤ 4 * (n : ℝ) * (∑ x, a i x * a j x) +
        (if j = i then A - 4 * (n : ℝ) * (∑ x, a i x) else 0) := by
    by_cases h : j = i
    · subst j
      simp only [if_pos rfl, hidem]
      linarith
    · rw [if_neg h, add_zero]
      have he := pairFoldInfluenceLoss f hf i j (Ne.symm h)
      have hh := mul_le_mul_of_nonneg_right (hdrop i j (Ne.symm h))
        (show 0 ≤ (2 : ℝ)^n by positivity)
      calc
        A ≤ _ := hh
        _ = _ := by
          rw [mul_assoc, he]
          dsimp only [a]
          rw [pf_overlap]
          ring
  have hrw (i : Fin n) : (∑ j, ∑ x, a i x * a j x) = ∑ x, a i x * s x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hstar]
  have hrow (i : Fin n) :
      (n : ℝ) * A ≤ 4 * (n : ℝ) * (∑ x, a i x * s x) +
        (A - 4 * (n : ℝ) * ∑ x, a i x) := by
    have hr := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun j _ => hpairs i j)
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul, hrw] using hr
  have hsecond : (∑ i, ∑ x, a i x * s x) = ∑ x, (s x)^2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hstar, pow_two]
  have hraw := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => hrow i)
  have hm : (n : ℝ) * ((n : ℝ) * A) ≤
      4 * (n : ℝ) * (∑ x, (s x)^2) + ((n : ℝ) * A - 4 * (n : ℝ) * A) := by
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      nsmul_eq_mul, hsecond, htot, mul_assoc] using hraw
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmom : ((n : ℝ) + 3) * A ≤ 4 * ∑ x, (s x)^2 := by
    apply (mul_le_mul_iff_of_pos_left (show (0 : ℝ) < n by linarith)).mp
    linarith only [hm]
  have ha (i : Fin n) (x : Cube n) : 0 ≤ a i x ∧ a i x ≤ 1 := by
    by_cases h : f x = f (flipAt i x) <;> simp [a, pfDist, h]
  have hs0 (x : Cube n) : 0 ≤ s x := by
    rw [← hstar]
    exact Finset.sum_nonneg fun i _ => (ha i x).1
  have hsle (x : Cube n) : s x ≤ n := by
    rw [← hstar]
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (ha i x).2
      _ = _ := by simp
  have hupper (x : Cube n) : 8 * (s x)^2 ≤ ((n : ℝ) + 7) * s x +
      (7 * ((n : ℝ) - 1)) * (if (n : ℝ) + 7 < 8 * s x then s x else 0) := by
    split_ifs with h
    · nlinarith only [mul_le_mul_of_nonneg_right (hsle x) (hs0 x)]
    · nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h) (hs0 x)]
  have hlim := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n)))
    (fun x _ => hupper x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass] at hlim
  change A ≤ 7 * ∑ x : Cube n, if (n : ℝ) + 7 < 8 * s x then s x else 0
  apply (mul_le_mul_iff_of_pos_left (show 0 < (n : ℝ) - 1 by linarith)).mp
  linarith only [hmom, hlim]
```
