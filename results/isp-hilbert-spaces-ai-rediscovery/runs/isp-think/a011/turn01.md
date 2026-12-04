```lean
/-- For the Banach-to-Hilbert transfer, one can search for a Hilbert-factorable
`A = V.comp U` in the *norm closure* of the polynomials in `S`. The squared
Hilbertian seminorm below controls `U`, makes `S` bounded, and preserves
operator-norm approximation to `A` in the induced seminorm. -/
theorem hilbertian_control_of_norm_closure
    {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : X →L[ℂ] X) (U : X →L[ℂ] E)
    (𝒜 : Set (X →L[ℂ] X)) (A : X →L[ℂ] X) (hA : A ∈ closure 𝒜) :
    ∃ (q : X → ℝ) (D : ℕ → X →L[ℂ] X),
      (∀ x, ‖U x‖ ^ 2 ≤ q x ∧ q x ≤ 2 * (‖U‖ ^ 2 * ‖x‖ ^ 2)) ∧
      (∀ x y, q (x + y) + q (x - y) = 2 * (q x + q y)) ∧
      (∀ (c : ℂ) x, q (c • x) = ‖c‖ ^ 2 * q x) ∧
      (∀ x, q (S x) ≤ (4 * (‖S‖ + 1) ^ 2) * q x) ∧
      ∀ n, D n ∈ 𝒜 ∧ ∀ x, q ((D n - A) x) ≤ ((n : ℝ) + 1)⁻¹ * q x := by
  classical
  let b : ℕ → ℝ
    | 0 => (‖S‖ + 1) ^ 2
    | n + 1 => ((n : ℝ) + 1)⁻¹ / 4 ^ (n + 2)
  have hb (i : ℕ) : 0 < b i := by
    cases i <;> dsimp [b] <;> positivity
  have near (n : ℕ) : ∃ D ∈ 𝒜, ‖D - A‖ ^ 2 ≤ b (n + 1) := by
    obtain ⟨D, hD, hd⟩ := Metric.mem_closure_iff.mp hA
      (Real.sqrt (b (n + 1))) (Real.sqrt_pos.mpr (hb _))
    have hd' : dist D A ≤ Real.sqrt (b (n + 1)) := by
      first | exact hd.le | rw [dist_comm]; exact hd.le
    rw [dist_eq_norm] at hd'
    refine ⟨D, hD, ?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) hd' 2).trans_eq (Real.sq_sqrt (hb _).le)
  choose D hD hnear using near
  let R : ℕ → X →L[ℂ] X
    | 0 => S
    | n + 1 => D n - A
  have hR (i : ℕ) : ‖R i‖ ^ 2 ≤ b i := by
    cases i with
    | zero =>
      change ‖S‖ ^ 2 ≤ (‖S‖ + 1) ^ 2
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    | succ n => exact hnear n
  have hRx (i : ℕ) (x : X) : ‖R i x‖ ^ 2 ≤ b i * ‖x‖ ^ 2 := calc
    _ ≤ (‖R i‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((R i).le_opNorm x) 2
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)

  -- At index i the two branches skip to i+1, or apply R i and restart.
  let F : ℕ → ℕ → X → ℝ :=
    Nat.rec (motive := fun _ => ℕ → X → ℝ)
      (fun _ x => ‖U x‖ ^ 2)
      (fun _ g i x => (g (i + 1) x + g 0 (R i x) / b i) / 4)
  have F0 (i : ℕ) (x : X) : F 0 i x = ‖U x‖ ^ 2 := rfl
  have Fs (n i : ℕ) (x : X) :
      F (n + 1) i x = (F n (i + 1) x + F n 0 (R i x) / b i) / 4 := rfl
  have bounds (n i : ℕ) (x : X) :
      0 ≤ F n i x ∧ F n i x ≤ (1 / 2 : ℝ) ^ n * (‖U‖ ^ 2 * ‖x‖ ^ 2) := by
    induction n generalizing i x with
    | zero =>
      simpa only [F0, pow_zero, one_mul, mul_pow] using
        (show 0 ≤ ‖U x‖ ^ 2 ∧ ‖U x‖ ^ 2 ≤ (‖U‖ * ‖x‖) ^ 2 from
          ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm x) 2⟩)
    | succ n ih =>
      have h₁ := ih (i + 1) x
      have h₂ := ih 0 (R i x)
      have hd : F n 0 (R i x) / b i ≤ (1 / 2 : ℝ) ^ n * (‖U‖ ^ 2 * ‖x‖ ^ 2) := by
        apply (div_le_iff₀ (hb i)).mpr
        calc
          _ ≤ (1 / 2 : ℝ) ^ n * (‖U‖ ^ 2 * ‖R i x‖ ^ 2) := h₂.2
          _ ≤ (1 / 2 : ℝ) ^ n * (‖U‖ ^ 2 * (b i * ‖x‖ ^ 2)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hRx i x) (sq_nonneg _)) (by positivity)
          _ = _ := by ring
      rw [Fs, pow_succ]
      exact ⟨div_nonneg (add_nonneg h₁.1 (div_nonneg h₂.1 (hb i).le)) (by norm_num),
        by linarith [h₁.2]⟩
  have par (n i : ℕ) (x y : X) :
      F n i (x + y) + F n i (x - y) = 2 * (F n i x + F n i y) := by
    induction n generalizing i x y with
    | zero =>
      simp only [F0, map_add, map_sub]
      have h : inner ℂ (U x + U y) (U x + U y) + inner ℂ (U x - U y) (U x - U y) =
          2 * (inner ℂ (U x) (U x) + inner ℂ (U y) (U y)) := by
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
        ring
      simp only [inner_self_eq_norm_sq_to_K] at h
      exact_mod_cast h
    | succ n ih =>
      simp only [Fs, map_add, map_sub]
      linear_combination (1 / 4 : ℝ) * ih (i + 1) x y +
        ((b i)⁻¹ / 4) * ih 0 (R i x) (R i y)
  have hom (n i : ℕ) (c : ℂ) (x : X) : F n i (c • x) = ‖c‖ ^ 2 * F n i x := by
    induction n generalizing i x with
    | zero => simp only [F0, map_smul, norm_smul, mul_pow]
    | succ n ih =>
      simp only [Fs, map_smul, ih]
      ring
  have geom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num) using 1 <;> norm_num
  have hs (i : ℕ) (x : X) : Summable (fun n => F n i x) := by
    apply Summable.of_norm_bounded (geom.summable.mul_right (‖U‖ ^ 2 * ‖x‖ ^ 2))
    intro n
    simpa only [Real.norm_eq_abs, abs_of_nonneg (bounds n i x).1] using (bounds n i x).2
  let G (i : ℕ) (x : X) := ∑' n, F n i x
  have hpos (i : ℕ) (x : X) : 0 ≤ G i x := tsum_nonneg fun n => (bounds n i x).1
  have step (i : ℕ) (x : X) :
      G i x = ‖U x‖ ^ 2 + (G (i + 1) x + G 0 (R i x) / b i) / 4 := by
    have ht : HasSum (fun n : ℕ => F (n + 1) i x)
        ((G (i + 1) x + G 0 (R i x) / b i) / 4) := by
      simpa only [Fs, G, div_eq_mul_inv] using
        (((hs (i + 1) x).hasSum.add
          ((hs 0 (R i x)).hasSum.mul_right (b i)⁻¹)).mul_right (4 : ℝ)⁻¹)
    calc
      G i x = F 0 i x + ∑' n : ℕ, F (n + 1) i x := (hs i x).tsum_eq_zero_add
      _ = _ := by rw [F0, ht.tsum_eq]
  have skip (i : ℕ) (x : X) : G i x ≤ 4 ^ i * G 0 x := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        G (i + 1) x ≤ 4 * G i x := by
          linarith [step i x, sq_nonneg ‖U x‖, div_nonneg (hpos 0 (R i x)) (hb i).le]
        _ ≤ 4 * (4 ^ i * G 0 x) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have act (i : ℕ) (x : X) : G 0 (R i x) ≤ (4 ^ (i + 1) * b i) * G 0 x := by
    have hd : G 0 (R i x) / b i ≤ 4 * G i x := by
      linarith [step i x, sq_nonneg ‖U x‖, hpos (i + 1) x]
    calc
      _ ≤ (4 * G i x) * b i := (div_le_iff₀ (hb i)).mp hd
      _ ≤ (4 * (4 ^ i * G 0 x)) * b i := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (skip i x) (by norm_num)) (hb i).le
      _ = _ := by rw [pow_succ]; ring
  refine ⟨G 0, D, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · linarith [step 0 x, hpos (0 + 1) x, div_nonneg (hpos 0 (R 0 x)) (hb 0).le]
    · calc
        G 0 x ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (‖U‖ ^ 2 * ‖x‖ ^ 2) :=
          (hs 0 x).tsum_le_tsum (fun n => (bounds n 0 x).2) (geom.summable.mul_right _)
        _ = _ := (geom.mul_right _).tsum_eq
  · intro x y
    apply ((hs 0 (x + y)).hasSum.add (hs 0 (x - y)).hasSum).unique
    simpa only [Pi.add_apply, par, G] using
      (((hs 0 x).hasSum.add (hs 0 y).hasSum).mul_left (2 : ℝ))
  · intro c x
    apply (hs 0 (c • x)).hasSum.unique
    simpa only [hom, G] using ((hs 0 x).hasSum.mul_left (‖c‖ ^ 2))
  · intro x
    simpa [R, b] using act 0 x
  · intro n
    refine ⟨hD n, fun x => ?_⟩
    have h := act (n + 1) x
    change G 0 ((D n - A) x) ≤
      ((4 : ℝ) ^ (n + 2) * (((n : ℝ) + 1)⁻¹ / 4 ^ (n + 2))) * G 0 x at h
    have hc : (4 : ℝ) ^ (n + 2) * (((n : ℝ) + 1)⁻¹ / 4 ^ (n + 2)) =
        ((n : ℝ) + 1)⁻¹ := by
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
    rwa [hc] at h
```
