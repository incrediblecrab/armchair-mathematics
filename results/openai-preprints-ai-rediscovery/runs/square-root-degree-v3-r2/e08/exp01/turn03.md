```lean
private noncomputable def acL (n : ℕ) (x : Cube (Fin n)) : ℝ :=
  ∑ i : Fin n, character {i} x

private theorem acL_moments (n : ℕ) :
    average (acL n) = 0 ∧ average (fun x => (acL n x)^2) = (n : ℝ) := by
  classical
  have hz (i : Fin n) : average (character ({i} : Finset (Fin n))) = 0 := by
    simpa [character] using (cut_orth ({i} : Finset (Fin n)) ∅)
  constructor
  · unfold acL
    rw [cut_avg_sum]
    simp [hz]
  · have he (x : Cube (Fin n)) : (acL n x)^2 =
        ∑ i : Fin n, ∑ j : Fin n, character {i} x * character {j} x := by
      simp only [acL, pow_two, Finset.sum_mul, Finset.mul_sum]
    simp_rw [he]
    simp [cut_avg_sum, cut_orth]

private theorem ac_disintegrate {κ α : Type*} [Fintype κ] [Fintype α]
    (p : κ → ℝ) (q : κ → α → ℝ)
    (hc : ∀ x, ∑ b, p b * q b x = (Fintype.card α : ℝ)⁻¹) (h : α → ℝ) :
    (∑ b, p b * ∑ x, q b x * h x) = average h := by
  calc
    _ = ∑ b, ∑ x, (p b * q b x) * h x := by simp [Finset.mul_sum, mul_assoc]
    _ = ∑ x, ∑ b, (p b * q b x) * h x := Finset.sum_comm
    _ = average h := by simp only [← Finset.sum_mul, hc, average, Finset.mul_sum]

private theorem ac_weighted_cs {κ : Type*} [Fintype κ]
    (p u v : κ → ℝ) (hp : ∀ b, 0 ≤ p b) :
    (∑ b, p b * (u b * v b))^2 ≤
      (∑ b, p b * (u b)^2) * (∑ b, p b * (v b)^2) := by
  have H (i j : κ) : 0 ≤ (p i * (u i)^2) * (p j * (v j)^2) +
      (p i * (v i)^2) * (p j * (u j)^2) -
      2 * ((p i * (u i * v i)) * (p j * (u j * v j))) := by
    nlinarith only [mul_nonneg (mul_nonneg (hp i) (hp j))
      (sq_nonneg (u i * v j - v i * u j))]
  have hh := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) fun j _ => H i j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hh
  nlinarith only [hh]

theorem affine_cover_variance_bound {κ : Type*} [Fintype κ] (n : ℕ)
    (f : Cube (Fin n) → ℝ) (g p : κ → ℝ) (q : κ → Cube (Fin n) → ℝ)
    (hg : IsBoolean g) (hp : ∀ b, 0 ≤ p b)
    (hq : ∀ b, ∑ x, q b x = 1)
    (hc : ∀ x, ∑ b, p b * q b x = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹)
    (hm : ∀ b x, q b x ≠ 0 → f x = g b) :
    let m := fun b => ∑ x, q b x * acL n x
    let V := fun b => (∑ x, q b x * (acL n x)^2) - (m b)^2
    let D := ∑ b, p b * ((n : ℝ) - V b)
    D = ∑ b, p b * (m b)^2 ∧
      (singletonSum f)^2 ≤ (1 - (average f)^2) * D := by
  classical
  let m := fun b => ∑ x, q b x * acL n x
  let u := average f
  have hc0 : (Fintype.card (Cube (Fin n)) : ℝ) ≠ 0 := by positivity
  have hone : average (fun _ : Cube (Fin n) => (1 : ℝ)) = 1 := by
    simp [average, hc0]
  have hmass : ∑ b, p b = 1 := by
    simpa only [mul_one, hq, hone] using
      ac_disintegrate p q hc (fun _ => (1 : ℝ))
  have trans (h : Cube (Fin n) → ℝ) :
      (∑ b, p b * (g b * ∑ x, q b x * h x)) = average (fun x => f x * h x) := by
    rw [← ac_disintegrate p q hc]
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg (p b * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : q b x = 0
    · simp [hx]
    · rw [hm b x hx]
      ring
  have hgu : ∑ b, p b * g b = u := by
    simpa only [mul_one, hq, u] using trans (fun _ => 1)
  have hLA : singletonSum f = average (fun x => f x * acL n x) := by
    simp only [singletonSum, coeffAvg (inferInstance : Fintype (Cube (Fin n))),
      acL, Finset.mul_sum, cut_avg_sum]
  have hcross : ∑ b, p b * (g b * m b) = singletonSum f := (trans (acL n)).trans hLA.symm
  have hzero : (∑ b, p b * m b) = 0 :=
    (ac_disintegrate p q hc (acL n)).trans (acL_moments n).1
  have hsecond := (ac_disintegrate p q hc (fun x => (acL n x)^2)).trans (acL_moments n).2
  have hvar : (∑ b, p b * (g b - u)^2) = 1 - u^2 := by
    have pt (b : κ) : p b * (g b-u)^2 =
        p b - (2*u)*(p b*g b) + u^2*p b := by
      rcases hg b with h | h <;> rw [h] <;> ring
    simp_rw [pt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, hgu]
    ring
  have hcov : (∑ b, p b * ((g b-u)*m b)) = singletonSum f := by
    have pt (b : κ) : p b * ((g b-u)*m b) = p b * (g b*m b) - u*(p b*m b) := by ring
    simp_rw [pt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, hcross]
    ring
  have hD : (∑ b, p b * ((n : ℝ) - ((∑ x, q b x * (acL n x)^2) - (m b)^2))) =
      ∑ b, p b * (m b)^2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, hsecond]
    ring
  refine ⟨hD, ?_⟩
  rw [hD]
  simpa only [hcov, hvar, u] using ac_weighted_cs p (fun b => g b-u) m hp
```
