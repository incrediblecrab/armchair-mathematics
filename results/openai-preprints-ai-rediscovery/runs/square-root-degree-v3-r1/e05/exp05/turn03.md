```lean
namespace SignedMask

structure Law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Type*) [Fintype Ω] (f : Cube ι → ℝ) where
  wt : Ω → ℝ
  mask : Ω → Finset ι
  spin : Ω → ι → ℝ
  nonneg : ∀ a, 0 ≤ wt a
  mass : (∑ a, wt a) = 1
  supported : ∀ a, fourierCoeff f (mask a) ≠ 0
  square : ∀ a i, spin a i ^ 2 = if i ∈ mask a then 1 else 0
  mean : ∀ i, (∑ a, wt a * spin a i) = fourierCoeff f {i}
  cross : ∀ i j, i ≠ j → (∑ a, wt a * (spin a i * spin a j)) = 0

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {f : Cube ι → ℝ}

noncomputable def Law.incl (L : Law Ω f) (i : ι) : ℝ :=
  ∑ a, if i ∈ L.mask a then L.wt a else 0

theorem Law.gram (L : Law Ω f) (i j : ι) :
    (∑ a, L.wt a * (L.spin a i * L.spin a j)) =
      if i = j then L.incl i else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos (rfl : i = i)]
    simp only [← pow_two, L.square, mul_ite, mul_one, mul_zero, Law.incl]
  · simpa only [if_neg h] using L.cross i j h

theorem Law.projected (L : Law Ω f) (r : ι → ℝ) :
    (∑ i, fourierCoeff f {i} * r i)^2 ≤ ∑ i, L.incl i * r i^2 := by
  classical
  let Y (a : Ω) := ∑ i, L.spin a i * r i
  let m := ∑ i, fourierCoeff f {i} * r i
  have first : ∑ a, L.wt a * Y a = m := by
    calc
      _ = ∑ a, ∑ i, (L.wt a * L.spin a i) * r i := by
        simp only [Y, Finset.mul_sum, mul_assoc]
      _ = ∑ i, (∑ a, L.wt a * L.spin a i) * r i := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = m := by simp only [L.mean, m]
  have corr (j : ι) : ∑ a, (L.wt a * Y a) * L.spin a j = L.incl j * r j := by
    calc
      _ = ∑ a, ∑ i, (L.wt a * (L.spin a i * L.spin a j)) * r i := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [Y, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (∑ a, L.wt a * (L.spin a i * L.spin a j)) * r i := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = _ := by simp [L.gram, ite_mul]
  have second : ∑ a, L.wt a * Y a ^ 2 = ∑ i, L.incl i * r i ^ 2 := by
    calc
      _ = ∑ a, ∑ i, (L.wt a * Y a * L.spin a i) * r i := by
        apply Finset.sum_congr rfl
        intro a _
        rw [pow_two, ← mul_assoc]
        change (L.wt a * Y a) * (∑ i, L.spin a i * r i) = _
        rw [Finset.mul_sum]
        simp only [mul_assoc]
      _ = ∑ i, (∑ a, (L.wt a * Y a) * L.spin a i) * r i := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = _ := by simp only [corr]; simp only [pow_two, mul_assoc]
  have h : 0 ≤ ∑ a, L.wt a * (Y a - m)^2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (L.nonneg a) (sq_nonneg _)
  have ex (a : Ω) : L.wt a * (Y a - m)^2 =
      (L.wt a * Y a^2 - (2*m) * (L.wt a * Y a)) + m^2 * L.wt a := by ring
  simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, L.mass, mul_one, first, second] at h
  change m^2 ≤ _
  linarith

noncomputable def Law.toMix (L : Law Ω f) : FourierSupportMix f := by
  classical
  let p (s : Finset ι) := ∑ a, if L.mask a = s then L.wt a else 0
  let t (i : ι) := fourierCoeff f {i} / L.incl i
  have single (i : ι) : fourierCoeff f {i} = L.incl i * t i := by
    by_cases hz : L.incl i = 0
    · have h : (fourierCoeff f {i})^2 ≤ L.incl i := by
        simpa [ite_pow, mul_ite] using L.projected (fun j => if j = i then 1 else 0)
      rw [hz] at h ⊢
      rw [zero_mul]
      nlinarith
    · dsimp [t]
      field_simp
  refine ⟨p, L.incl, t, ?_, ?_, ?_, ?_, single, ?_⟩
  · intro s
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> first | exact L.nonneg a | rfl
  · dsimp [p]
    rw [Finset.sum_comm]
    simpa using L.mass
  · intro s hs hc
    apply hs
    have H (a : Ω) : L.mask a ≠ s := fun he => L.supported a (he ▸ hc)
    simp [p, H]
  · intro i
    symm
    calc
      _ = ∑ s : Finset ι, ∑ a, if L.mask a = s then
              (if i ∈ s then L.wt a else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hi : i ∈ s <;> simp [p, hi]
      _ = L.incl i := by rw [Finset.sum_comm]; simp [Law.incl]
  · let E := ∑ i, L.incl i * t i ^ 2
    have he : (∑ i, fourierCoeff f {i} * t i) = E := by
      apply Finset.sum_congr rfl
      intro i _
      rw [single i, pow_two, mul_assoc]
    have h := L.projected t
    rw [he] at h
    change E ^ 2 ≤ E at h
    change E ≤ 1
    nlinarith only [h, sq_nonneg (E-1)]

end SignedMask
```
