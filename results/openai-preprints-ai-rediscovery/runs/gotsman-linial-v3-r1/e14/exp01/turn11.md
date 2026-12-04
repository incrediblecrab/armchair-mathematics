```lean
def fhSignedBucket {n m : ℕ} (h : Fin n → Fin m) (σ : Cube n) (x : Cube m) :
    Cube n := fun i => if σ i then x (h i) else !(x (h i))

def fhShift {n : ℕ} (t x : Cube n) : Cube n := fun i =>
  if t i then x i else !(x i)

def fhHashStep {n m : ℕ} (j : Fin m) (h : Fin n → Fin m) : Cube n :=
  fun i => decide (h i ≠ j)

private theorem fhBucketTwice {n m : ℕ} (h : Fin n → Fin m) (x : Cube m)
    (τ : Cube n) : fhSignedBucket h (fhSignedBucket h τ x) x = τ := by
  funext i
  cases ht : τ i <;> cases hx : x (h i) <;> simp [fhSignedBucket, ht, hx]

def fhBucketEquiv {n m : ℕ} (h : Fin n → Fin m) (x : Cube m) : Cube n ≃ Cube n :=
  ⟨fun τ => fhSignedBucket h τ x, fun τ => fhSignedBucket h τ x,
    fhBucketTwice h x, fhBucketTwice h x⟩

theorem fhBucketEdge {n m : ℕ} (h : Fin n → Fin m) (x : Cube m)
    (τ : Cube n) (j : Fin m) :
    fhSignedBucket h τ (flipAt j x) = fhShift (fhHashStep j h) (fhSignedBucket h τ x) := by
  funext i
  by_cases hj : h i = j <;> cases ht : τ i <;>
    simp [fhSignedBucket, fhHashStep, fhShift, flipAt, hj, ht]

noncomputable def fhHits {n m : ℕ} (v : Cube n → ℝ) (h : Fin n → Fin m)
    (x : Cube m) : Finset (Cube n) :=
  Finset.univ.filter fun τ => v (fhSignedBucket h τ x) ≠ 0

theorem fhHits_nonempty {n m : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (x : Cube m) : (fhHits v h x).Nonempty := by
  obtain ⟨y, hy⟩ := hv
  exact ⟨fhSignedBucket h y x, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [fhBucketTwice] using hy⟩⟩

noncomputable def fhPick {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β) : α :=
  Classical.choose (Finset.exists_min_image A (fun x => π x) hA)

private theorem fhPick_spec {α β : Type*} [LinearOrder β]
    (A : Finset α) (hA : A.Nonempty) (π : α ≃ β) :
    fhPick A hA π ∈ A ∧ ∀ x ∈ A, π (fhPick A hA π) ≤ π x :=
  Classical.choose_spec (Finset.exists_min_image A (fun x => π x) hA)

noncomputable def fhLabel {α : Type*} (σ : α → Bool) (a : α) : ℝ :=
  if σ a then 1 else -1

noncomputable def fhFirstSign {n : ℕ} :
    List (MvPolynomial (Fin n) ℝ) → Cube n → ℝ
  | [], _ => 1
  | a :: l, x => if polynomialValue a x = 0 then fhFirstSign l x
      else thresholdSign (polynomialValue a x)

private theorem fhFirstSign_at {m N : ℕ} (a : Fin N → MvPolynomial (Fin m) ℝ)
    (x : Cube m) (j : Fin N) (hj : polynomialValue (a j) x ≠ 0)
    (he : ∀ i : Fin N, i < j → polynomialValue (a i) x = 0) :
    fhFirstSign (List.ofFn a) x = thresholdSign (polynomialValue (a j) x) := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ N ih =>
    revert hj he
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hj _
      simp [List.ofFn_succ, fhFirstSign, hj]
    · intro hj he
      have hz := he 0 (Fin.succ_pos k)
      rw [List.ofFn_succ, fhFirstSign, if_pos hz]
      apply ih (fun i => a i.succ) k hj
      intro i hi
      exact he i.succ (Fin.succ_lt_succ_iff.mpr hi)

private theorem fhLabel_ne_zero {α : Type*} (σ : α → Bool) (a : α) :
    fhLabel σ a ≠ 0 := by
  cases h : σ a <;> norm_num [fhLabel, h]

private theorem fhThresholdLabel {α : Type*} (σ : α → Bool) (a : α) (r : ℝ)
    (hr : r ≠ 0) : thresholdSign (fhLabel σ a * r) = fhLabel σ a * vcG r := by
  rcases lt_or_gt_of_ne hr with hr' | hr' <;> cases h : σ a <;>
    simp [fhLabel, h, vcG, thresholdSign, hr, hr'.le, not_le_of_gt hr']

noncomputable def fhCompleted {n m N : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool) (x : Cube m) : ℝ :=
  let τ := fhPick (fhHits v h x) (fhHits_nonempty v hv h x) π
  fhLabel σ τ * vcG (v (fhSignedBucket h τ x))

theorem fhCompleted_realizable {n m N D : ℕ} (v : Cube n → ℝ) (hv : ∃ y, v y ≠ 0)
    (h : Fin n → Fin m) (π : Cube n ≃ Fin N) (σ : Cube n → Bool)
    (hbucket : ∀ τ : Cube n, ∃ q : MvPolynomial (Fin m) ℝ,
      IsMultilinear q ∧ q.totalDegree ≤ D ∧
        ∀ x, polynomialValue q x = fhLabel σ τ * v (fhSignedBucket h τ x))
    (hlex : ∀ l : List (MvPolynomial (Fin m) ℝ),
      (∀ a ∈ l, IsMultilinear a ∧ a.totalDegree ≤ D) →
      ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ D ∧
        ∀ x, polynomialThreshold q x = fhFirstSign l x) :
    ∃ q : MvPolynomial (Fin m) ℝ, IsMultilinear q ∧ q.totalDegree ≤ D ∧
      polynomialThreshold q = fhCompleted v hv h π σ := by
  classical
  choose q hq hd he using hbucket
  let a (i : Fin N) := q (π.symm i)
  obtain ⟨p, hp, hpd, hpv⟩ := hlex (List.ofFn a) (by
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact ⟨hq _, hd _⟩)
  refine ⟨p, hp, hpd, ?_⟩
  funext x
  let τ := fhPick (fhHits v h x) (fhHits_nonempty v hv h x) π
  have H := fhPick_spec (fhHits v h x) (fhHits_nonempty v hv h x) π
  have hn : v (fhSignedBucket h τ x) ≠ 0 := (Finset.mem_filter.mp H.1).2
  have hit : polynomialValue (a (π τ)) x = fhLabel σ τ * v (fhSignedBucket h τ x) := by
    simpa only [a, π.symm_apply_apply] using he τ x
  have prev (i : Fin N) (hi : i < π τ) : polynomialValue (a i) x = 0 := by
    have hz : v (fhSignedBucket h (π.symm i) x) = 0 := by
      by_contra hb
      have hm : π.symm i ∈ fhHits v h x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      have hle : π τ ≤ π (π.symm i) := H.2 _ hm
      exact (not_le_of_gt hi) (by simpa only [π.apply_symm_apply] using hle)
    simpa only [a, hz, mul_zero] using he (π.symm i) x
  rw [hpv, fhFirstSign_at a x (π τ) (hit ▸ mul_ne_zero (fhLabel_ne_zero σ τ) hn) prev, hit]
  exact fhThresholdLabel σ τ _ hn
```
