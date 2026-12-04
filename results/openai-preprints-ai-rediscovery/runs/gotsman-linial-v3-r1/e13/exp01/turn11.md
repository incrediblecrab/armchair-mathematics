```lean
noncomputable def dyAv {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ)^n

private theorem dyAvSplit {n : ℕ} (f : Cube (n+1) → ℝ) :
    dyAv f = (dyAv (fun x => f (Fin.cons true x)) +
      dyAv (fun x => f (Fin.cons false x))) / 2 := by
  unfold dyAv
  rw [← (blockSplitCube n).sum_comp f, Fintype.sum_prod_type]
  change ((∑ s : Bool, ∑ x : Cube n, f (Fin.cons s x)) / _) = _
  rw [Fintype.sum_bool, pow_succ]
  ring

private theorem dyAvMix {n : ℕ} (a b : Cube n → ℝ) (C D : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : dyAv (fun x => (a x)^4) ≤ C^2)
    (hb : dyAv (fun x => (b x)^4) ≤ D^2) :
    dyAv (fun x => (a x)^2*(b x)^2) ≤ C*D := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n))
    (fun x => (a x)^2) (fun x => (b x)^2)
  have he (z : ℝ) : (z^2)^2 = z^4 := by ring
  simp_rw [he] at hh
  have ht : 0 < (2 : ℝ)^n := by positivity
  unfold dyAv at *
  have ha' := (div_le_iff₀ ht).mp ha
  have hb' := (div_le_iff₀ ht).mp hb
  have h := mul_le_mul ha' hb'
    (Finset.sum_nonneg fun x _ => pow_nonneg (sq_nonneg (b x)) 2 |>.trans_eq (he _))
    (mul_nonneg (sq_nonneg C) ht.le)
  apply (div_le_iff₀ ht).mpr
  have hm : 0 ≤ C*D*(2 : ℝ)^n := by positivity
  have hs : (∑ x : Cube n, (a x)^2*(b x)^2)^2 ≤ (C*D*(2 : ℝ)^n)^2 :=
    hh.trans (h.trans_eq (by ring))
  nlinarith only [hs, hm, sq_nonneg ((∑ x : Cube n, (a x)^2*(b x)^2) - C*D*2^n)]

private theorem dyAvFourthStep {n : ℕ} (f : Cube (n+1) → ℝ)
    (a b : Cube n → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hplus : ∀ x, f (Fin.cons true x) = a x + b x)
    (hminus : ∀ x, f (Fin.cons false x) = a x - b x)
    (ha : dyAv (fun x => (a x)^4) ≤ C^2)
    (hb : dyAv (fun x => (b x)^4) ≤ D^2) :
    dyAv (fun x => (f x)^4) ≤ (C+3*D)^2 := by
  have he : dyAv (fun x => (f x)^4) = dyAv (fun x => (a x)^4) +
      6 * dyAv (fun x => (a x)^2*(b x)^2) + dyAv (fun x => (b x)^4) := by
    rw [dyAvSplit]
    simp only [hplus, hminus, dyAv]
    rw [← add_div, ← Finset.sum_add_distrib]
    have hp (x : Cube n) : (a x+b x)^4 + (a x-b x)^4 =
        2*((a x)^4 + 6*((a x)^2*(b x)^2) + (b x)^4) := by ring
    simp_rw [hp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  nlinarith only [ha, hb, dyAvMix a b C D hC hD ha hb, sq_nonneg D]

private theorem dyAvSquareStep {n : ℕ} (f : Cube (n+1) → ℝ) (a b : Cube n → ℝ)
    (hplus : ∀ x, f (Fin.cons true x) = a x + b x)
    (hminus : ∀ x, f (Fin.cons false x) = a x - b x) :
    dyAv (fun x => (f x)^2) = dyAv (fun x => (a x)^2) + dyAv (fun x => (b x)^2) := by
  rw [dyAvSplit]
  simp only [hplus, hminus, dyAv]
  rw [← add_div, ← Finset.sum_add_distrib]
  have hp (x : Cube n) : (a x+b x)^2 + (a x-b x)^2 = 2*((a x)^2 + (b x)^2) := by ring
  simp_rw [hp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

noncomputable def dyLinR : (n : ℕ) → (Fin n → ℝ) → Cube n → ℝ
  | 0, _, _ => 0
  | n+1, u, x => dyLinR n (fun i => u i.succ) (fun i => x i.succ) + cubeCoord x 0 * u 0

noncomputable def dyQuadR : (n : ℕ) → (Fin n → Fin n → ℝ) → Cube n → ℝ
  | 0, _, _ => 0
  | n+1, A, x => dyQuadR n (fun i j => A i.succ j.succ) (fun i => x i.succ) +
      cubeCoord x 0 * dyLinR n (fun j => A 0 j.succ) (fun j => x j.succ)

noncomputable def dyPairNorm : (n : ℕ) → (Fin n → Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, A => dyPairNorm n (fun i j => A i.succ j.succ) + ∑ j : Fin n, (A 0 j.succ)^2

private theorem dyPairNorm_nonneg (n : ℕ) (A : Fin n → Fin n → ℝ) :
    0 ≤ dyPairNorm n A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact add_nonneg (ih _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem dyLinR_fourth (n : ℕ) (u : Fin n → ℝ) :
    dyAv (fun x => (dyLinR n u x)^4) ≤ (3 * ∑ i, (u i)^2)^2 := by
  induction n with
  | zero => simp [dyAv, dyLinR]
  | succ n ih =>
    let v := fun i : Fin n => u i.succ
    have hc : dyAv (fun _ : Cube n => (u 0)^4) ≤ ((u 0)^2)^2 := by
      simp [dyAv, Cube, Fintype.card_pi, ← pow_mul]
    have h := dyAvFourthStep (dyLinR (n+1) u) (dyLinR n v) (fun _ => u 0)
      (3 * ∑ i, (v i)^2) ((u 0)^2) (by positivity) (sq_nonneg _)
      (fun x => by simp [dyLinR, v, cubeCoord])
      (fun x => by simp [dyLinR, v, cubeCoord, sub_eq_add_neg])
      (ih v) hc
    rw [Fin.sum_univ_succ]
    exact h.trans_eq (by dsimp [v]; ring)

theorem dyQuadR_fourth (n : ℕ) (A : Fin n → Fin n → ℝ) :
    dyAv (fun x => (dyQuadR n A x)^4) ≤ (9 * dyPairNorm n A)^2 := by
  induction n with
  | zero => simp [dyAv, dyQuadR, dyPairNorm]
  | succ n ih =>
    let T := fun i j : Fin n => A i.succ j.succ
    let u := fun j : Fin n => A 0 j.succ
    have h := dyAvFourthStep (dyQuadR (n+1) A) (dyQuadR n T) (dyLinR n u)
      (9 * dyPairNorm n T) (3 * ∑ j, (u j)^2)
      (mul_nonneg (by norm_num) (dyPairNorm_nonneg _ _)) (by positivity)
      (fun x => by simp [dyQuadR, T, u, cubeCoord])
      (fun x => by simp [dyQuadR, T, u, cubeCoord, sub_eq_add_neg])
      (ih T) (dyLinR_fourth n u)
    exact h.trans_eq (by simp only [dyPairNorm, T, u]; ring)

theorem dyLinR_second (n : ℕ) (u : Fin n → ℝ) :
    dyAv (fun x => (dyLinR n u x)^2) = ∑ i, (u i)^2 := by
  induction n with
  | zero => simp [dyAv, dyLinR]
  | succ n ih =>
    let v := fun i : Fin n => u i.succ
    rw [dyAvSquareStep (dyLinR (n+1) u) (dyLinR n v) (fun _ => u 0)
      (fun x => by simp [dyLinR, v, cubeCoord])
      (fun x => by simp [dyLinR, v, cubeCoord, sub_eq_add_neg]), ih, Fin.sum_univ_succ]
    simp [dyAv, Cube, Fintype.card_pi, v, add_comm]

theorem dyQuadR_second (n : ℕ) (A : Fin n → Fin n → ℝ) :
    dyAv (fun x => (dyQuadR n A x)^2) = dyPairNorm n A := by
  induction n with
  | zero => simp [dyAv, dyQuadR, dyPairNorm]
  | succ n ih =>
    let T := fun i j : Fin n => A i.succ j.succ
    let u := fun j : Fin n => A 0 j.succ
    rw [dyAvSquareStep (dyQuadR (n+1) A) (dyQuadR n T) (dyLinR n u)
      (fun x => by simp [dyQuadR, T, u, cubeCoord])
      (fun x => by simp [dyQuadR, T, u, cubeCoord, sub_eq_add_neg]), ih, dyLinR_second]
    rfl
```
