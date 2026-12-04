```lean
noncomputable def pvParity {d : ℕ} (x : Cube d) : ℝ :=
  ∏ j : Fin d, cubeCoord x j

noncomputable def pvWeight {d : ℕ} (c : ℝ) (p : Cube d → ℝ) (x : Cube d) : ℝ :=
  pvParity x * p x / ((2 : ℝ)^d * c)

noncomputable def pvPairScore {d : ℕ} (c A : ℝ) (a b x : Cube d) : ℝ := by
  classical
  exact (2 : ℝ)^d * c * pvParity x *
    ((if x = a then (1 + A)/2 else 0) + (if x = b then (1 - A)/2 else 0))

private theorem pvParity_mul_self {d : ℕ} (x : Cube d) :
    pvParity x * pvParity x = 1 := by
  have h (j : Fin d) : cubeCoord x j * cubeCoord x j = 1 := by
    cases hj : x j <;> simp [cubeCoord, hj]
  unfold pvParity
  rw [← Finset.prod_mul_distrib]
  simp [h]

private theorem pvSumPair {α : Type*} [Fintype α] (a b : α) (hab : a ≠ b)
    (f : α → ℝ) (hf : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x, f x = f a + f b := by
  classical
  have h (x : α) :
      f x = (if x = a then f a else 0) + (if x = b then f b else 0) := by
    by_cases ha : x = a
    · subst x
      simp [hab]
    · by_cases hb : x = b
      · subst x
        simp [Ne.symm hab]
      · simp [ha, hb, hf x ha hb]
  calc
    ∑ x, f x = ∑ x, ((if x = a then f a else 0) + (if x = b then f b else 0)) :=
      Finset.sum_congr rfl fun x _ => h x
    _ = _ := by simp [Finset.sum_add_distrib]

theorem pvRecover {d : ℕ} (i : Fin d) (a b : Cube d)
    (ha : a i = true) (hb : b i = false) (c : ℝ) (hc : c ≠ 0)
    (p : Cube d → ℝ) (hs : ∀ x, x ≠ a → x ≠ b → p x = 0)
    (hn : ∑ x, pvWeight c p x = 1) :
    ∀ x, pvPairScore c (∑ z, pvWeight c p z * cubeCoord z i) a b x = p x := by
  classical
  let w := pvWeight c p
  let A := ∑ z, w z * cubeCoord z i
  change ∀ x, pvPairScore c A a b x = p x
  have hab : a ≠ b := by
    intro he
    have h : true = false := ha.symm.trans ((congrFun he i).trans hb)
    cases h
  have hw (x : Cube d) (h₁ : x ≠ a) (h₂ : x ≠ b) : w x = 0 := by
    simp [w, pvWeight, hs x h₁ h₂]
  have hone : w a + w b = 1 := (pvSumPair a b hab w hw).symm.trans hn
  have hA : A = w a - w b := by
    change (∑ z, w z * cubeCoord z i) = _
    rw [pvSumPair a b hab (fun z => w z * cubeCoord z i)
      (fun z h₁ h₂ => by rw [hw z h₁ h₂, zero_mul])]
    simp [cubeCoord, ha, hb, sub_eq_add_neg]
  have hplus : (1 + A)/2 = w a := by linarith only [hone, hA]
  have hminus : (1 - A)/2 = w b := by linarith only [hone, hA]
  have hinv (x : Cube d) : (2 : ℝ)^d * c * pvParity x * w x = p x := by
    have hden : (2 : ℝ)^d * c ≠ 0 := mul_ne_zero (by positivity) hc
    dsimp only [w, pvWeight]
    calc
      _ = ((pvParity x * pvParity x) * p x) *
          (((2 : ℝ)^d * c) / ((2 : ℝ)^d * c)) := by ring
      _ = p x := by rw [pvParity_mul_self, div_self hden, one_mul, mul_one]
  intro x
  by_cases h₁ : x = a
  · subst x
    simpa [pvPairScore, hab, hplus] using hinv a
  · by_cases h₂ : x = b
    · subst x
      simpa [pvPairScore, Ne.symm hab, hminus] using hinv b
    · simp [pvPairScore, h₁, h₂, hs x h₁ h₂]

theorem pvGate (r z : ℝ) :
    vcG (r^2 * z) = if r = 0 then 0 else vcG z := by
  by_cases hr : r = 0
  · simp [hr, vcG]
  rw [if_neg hr]
  have hr₂ : 0 < r^2 := sq_pos_of_ne_zero hr
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have h := mul_neg_of_pos_of_neg hr₂ hz
    simp [vcG, thresholdSign, h.ne, hz.ne, not_le.mpr h, not_le.mpr hz]
  · simp [hz]
  · have h := mul_pos hr₂ hz
    simp [vcG, thresholdSign, h.ne', hz.ne', h.le, hz.le]

theorem pvGatedError (a b : ℝ) :
    vcG a - vcG b = vcG ((a-b)^2 * a) - vcG ((a-b)^2 * b) := by
  by_cases h : a = b
  · simp [h]
  · simp [pvGate, sub_ne_zero.mpr h]

theorem pvGatedHit (a b z : ℝ) (h : vcG ((a-b)^2 * z) ≠ 0) :
    a ≠ b ∧ z ≠ 0 := by
  constructor
  · rintro rfl
    simp [vcG] at h
  · rintro rfl
    simp [vcG] at h
```
