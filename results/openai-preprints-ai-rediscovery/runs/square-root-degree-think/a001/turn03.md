```lean
namespace BlockAmplifier

open scoped Classical

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

noncomputable def H (f : Cube ι → ℝ) (z : ℝ) : ℝ :=
  ∑ s : Finset ι, fourierCoeff f s * z ^ s.card

private theorem masked (s : Finset ι) (v : ι → ℝ) :
    (∏ i, if i ∈ s then v i else 1) = ∏ i ∈ s, v i := by
  classical
  calc
    _ = ∏ i ∈ s, (if i ∈ s then v i else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      exact if_neg hi
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

private theorem expansion (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  classical
  have kernel (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add]
        simp [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have bit (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
            cases x i <;> norm_num [sign]
          simp [bit, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hh
            exact h (funext hh)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  symm
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
      simp only [fourierCoeff, average, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = f x := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, kernel]
      simp [mul_ite, hc, mul_comm, mul_left_comm, mul_assoc]

private noncomputable def test (f w : Cube ι → ℝ) :=
  average (fun x => f x * w x)

private theorem test_sum {α : Type*} [Fintype α] (c : α → ℝ)
    (v : α → Cube ι → ℝ) (w : Cube ι → ℝ) :
    test (fun x => ∑ j, c j * v j x) w = ∑ j, c j * test (v j) w := by
  classical
  unfold test average
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  ring

private theorem test_density (f : Cube ι → ℝ) (z : ℝ) :
    test f (CylinderCharge.density (fun _ => z)) = H f z := by
  classical
  let w := CylinderCharge.density (fun _ : ι => z)
  have hc (s : Finset ι) : test (character s) w = z ^ s.card := by
    simpa [test, w, mul_comm] using
      CylinderCharge.density_character (fun _ : ι => z) s
  calc
    _ = test (fun x => ∑ s : Finset ι, fourierCoeff f s * character s x) w :=
      congrArg (fun g => test g w) (funext (expansion f))
    _ = _ := by rw [test_sum]; simp only [hc, H]

private theorem one_density (z : ℝ) :
    test (fun _ : Cube ι => 1) (CylinderCharge.density (fun _ => z)) = 1 := by
  simpa [test, character] using
    CylinderCharge.density_character (fun _ : ι => z) (∅ : Finset ι)

private theorem coeff_one (t : Finset ι) :
    fourierCoeff (fun _ : Cube ι => 1) t = (0 : ℝ)^t.card := by
  simpa [fourierCoeff, CylinderCharge.density] using
    CylinderCharge.density_character (fun _ : ι => (0 : ℝ)) t

private def cubeRows (e : ι × κ ≃ μ) : Cube μ ≃ (ι → Cube κ) where
  toFun x i j := x (e (i,j))
  invFun v a := v (e.symm a).1 (e.symm a).2
  left_inv x := by funext a; simp
  right_inv v := by funext i j; simp

private noncomputable def rows (e : ι × κ ≃ μ) (v : ι → Cube κ → ℝ)
    (x : Cube μ) : ℝ :=
  ∏ i, v i (fun j => x (e (i,j)))

private theorem average_rows (e : ι × κ ≃ μ) (v : ι → Cube κ → ℝ) :
    average (rows e v) = ∏ i, average (v i) := by
  classical
  have sm : (∑ x, rows e v x) = ∏ i, ∑ y : Cube κ, v i y := by
    calc
      _ = ∑ a : ι → Cube κ, ∏ i, v i (a i) :=
        (cubeRows e).sum_comp (fun a => ∏ i, v i (a i))
      _ = _ := by rw [Fintype.prod_sum]
  have hc : Fintype.card (Cube μ) = (Fintype.card (Cube κ)) ^ Fintype.card ι := by
    rw [Fintype.card_congr (cubeRows e)]
    simp [Fintype.card_pi]
  simp only [average, sm, hc, Nat.cast_pow, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, inv_pow]

private theorem test_rows (e : ι × κ ≃ μ) (v w : ι → Cube κ → ℝ) :
    test (rows e v) (rows e w) = ∏ i, test (v i) (w i) := by
  calc
    _ = average (rows e (fun i y => v i y * w i y)) := by
      unfold test
      congr 1
      funext x
      simp only [rows, Finset.prod_mul_distrib]
    _ = _ := average_rows e _

private theorem prod_cells (e : ι × κ ≃ μ) (v : μ → ℝ) :
    (∏ a, v a) = ∏ i : ι, ∏ j : κ, v (e (i,j)) := by
  calc
    _ = ∏ p : ι × κ, v (e p) := (e.prod_comp v).symm
    _ = _ := by rw [Fintype.prod_prod_type]

private theorem density_rows (e : ι × κ ≃ μ) (z : ℝ) :
    CylinderCharge.density (fun _ : μ => z) =
      rows e (fun _ => CylinderCharge.density (fun _ : κ => z)) := by
  funext x
  exact prod_cells e (fun a => 1 + z * sign (x a))

private noncomputable def fiber (e : ι × κ ≃ μ) (t : Finset μ) (i : ι) :=
  Finset.univ.filter (fun j : κ => e (i,j) ∈ t)

private theorem character_rows (e : ι × κ ≃ μ) (t : Finset μ) :
    character t = rows e (fun i => character (fiber e t i)) := by
  classical
  funext x
  calc
    _ = ∏ a : μ, if a ∈ t then sign (x a) else 1 :=
      (masked t (fun a => sign (x a))).symm
    _ = ∏ i : ι, ∏ j : κ, if e (i,j) ∈ t then sign (x (e (i,j))) else 1 :=
      prod_cells e _
    _ = _ := by simp only [rows, character, fiber, Finset.prod_filter]

private theorem fiber_card (e : ι × κ ≃ μ) (t : Finset μ) :
    t.card = ∑ i, (fiber e t i).card := by
  classical
  let v : μ → ℕ := fun a => if a ∈ t then 1 else 0
  calc
    _ = ∑ a : μ, v a := by simp [v, ← Finset.sum_filter]
    _ = ∑ p : ι × κ, v (e p) := (e.sum_comp v).symm
    _ = ∑ i : ι, ∑ j : κ, v (e (i,j)) := by rw [Fintype.sum_prod_type]
    _ = _ := by simp [v, fiber, ← Finset.sum_filter]

private noncomputable def bit (g : Cube κ → ℝ) (y : Cube κ) : Bool :=
  decide (g y = -1)

private theorem sign_bit (g : Cube κ → ℝ) (hg : IsBoolean g) (y : Cube κ) :
    sign (bit g y) = g y := by
  rcases hg y with h | h <;> norm_num [bit, sign, h]

noncomputable def plug (e : ι × κ ≃ μ) (f : Cube ι → ℝ) (g : Cube κ → ℝ)
    (x : Cube μ) : ℝ :=
  f (fun i => bit g (fun j => x (e (i,j))))

private noncomputable def branch (g : Cube κ → ℝ) (s : Finset ι) (i : ι) :
    Cube κ → ℝ :=
  if i ∈ s then g else fun _ => 1

private theorem plug_expand (e : ι × κ ≃ μ) (f : Cube ι → ℝ) (g : Cube κ → ℝ)
    (hg : IsBoolean g) :
    plug e f g = fun x => ∑ s : Finset ι, fourierCoeff f s * rows e (branch g s) x := by
  classical
  funext x
  let y : Cube ι := fun i => bit g (fun j => x (e (i,j)))
  have hs (s : Finset ι) : rows e (branch g s) x = character s y := by
    calc
      _ = ∏ i : ι, if i ∈ s then g (fun j => x (e (i,j))) else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ s <;> simp [branch, hi]
      _ = _ := by rw [masked]; simp only [character, y, sign_bit g hg]
  simpa only [hs] using expansion f y

private theorem plug_test (e : ι × κ ≃ μ) (f : Cube ι → ℝ) (g : Cube κ → ℝ)
    (hg : IsBoolean g) (w : ι → Cube κ → ℝ) :
    test (plug e f g) (rows e w) =
      ∑ s : Finset ι, fourierCoeff f s * ∏ i, test (branch g s i) (w i) := by
  rw [plug_expand e f g hg, test_sum]
  simp only [test_rows]

theorem plug_diagonal (e : ι × κ ≃ μ) (f : Cube ι → ℝ) (g : Cube κ → ℝ)
    (hg : IsBoolean g) (z : ℝ) :
    H (plug e f g) z = H f (H g z) := by
  classical
  let w : ι → Cube κ → ℝ := fun _ => CylinderCharge.density (fun _ => z)
  calc
    _ = test (plug e f g) (rows e w) := by
      rw [← test_density, density_rows e z]
    _ = _ := plug_test e f g hg w
    _ = H f (H g z) := by
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      calc
        _ = ∏ i : ι, if i ∈ s then H g z else 1 := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases h : i ∈ s
          · simp only [branch, if_pos h, w, test_density]
          · simp only [branch, if_neg h, w, one_density]
        _ = _ := by rw [masked s (fun _ => H g z)]; simp

private theorem card_le_degree (f : Cube ι → ℝ) (s : Finset ι)
    (hs : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩

theorem plug_degree (e : ι × κ ≃ μ) (f : Cube ι → ℝ) (g : Cube κ → ℝ)
    (hg : IsBoolean g) :
    fourierDegree (plug e f g) ≤ fourierDegree f * fourierDegree g := by
  classical
  apply Finset.sup_le
  intro t ht
  have hc : fourierCoeff (plug e f g) t ≠ 0 := (Finset.mem_filter.mp ht).2
  change t.card ≤ fourierDegree f * fourierDegree g
  by_contra! bad
  apply hc
  change test (plug e f g) (character t) = 0
  rw [character_rows e t, plug_test e f g hg]
  apply Finset.sum_eq_zero
  intro s _
  by_contra hn
  have hs : fourierCoeff f s ≠ 0 := fun h => hn (by rw [h, zero_mul])
  have hi (i : ι) : fourierCoeff (branch g s i) (fiber e t i) ≠ 0 := by
    intro hz
    apply hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show
      test (branch g s i) (character (fiber e t i)) = 0 from hz), mul_zero]
  have hb (i : ι) :
      (fiber e t i).card ≤ if i ∈ s then fourierDegree g else 0 := by
    by_cases h : i ∈ s
    · simp only [if_pos h]
      apply card_le_degree
      simpa only [branch, if_pos h] using hi i
    · rw [if_neg h]
      by_contra! hpos
      apply hi i
      simp [branch, h, coeff_one, Nat.ne_of_gt hpos]
  apply (not_le_of_gt bad)
  calc
    _ = _ := fiber_card e t
    _ ≤ ∑ i : ι, if i ∈ s then fourierDegree g else 0 := Finset.sum_le_sum fun i _ => hb i
    _ = s.card * fourierDegree g := by simp [← Finset.sum_filter, nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_degree f s hs)

theorem fixed_point_iterates {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (t a : ℝ) (fixed : H f t = t) (slope : HasDerivAt (H f) a t) (k : ℕ) :
    ∃ (m : ℕ) (g : Cube (Fin m) → ℝ), IsBoolean g ∧
      fourierDegree g ≤ (fourierDegree f)^(k+1) ∧
      H g t = t ∧ HasDerivAt (H g) (a^(k+1)) t := by
  induction k with
  | zero => exact ⟨n, f, hf, by simp, fixed, by simpa using slope⟩
  | succ k ih =>
    obtain ⟨m, g, hg, hd, ht, ha⟩ := ih
    let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
    refine ⟨n*m, plug e f g, fun x => hf _, ?_, ?_, ?_⟩
    · calc
        _ ≤ _ := plug_degree e f g hg
        _ ≤ fourierDegree f * (fourierDegree f)^(k+1) := Nat.mul_le_mul_left _ hd
        _ = _ := by rw [pow_succ _ (k+1), Nat.mul_comm]
    · rw [plug_diagonal e f g hg, ht, fixed]
    · have he : H (plug e f g) = H f ∘ H g := funext (plug_diagonal e f g hg)
      rw [he]
      have houter : HasDerivAt (H f) a (H g t) := by rwa [ht]
      simpa only [pow_succ a (k+1), mul_comm a (a^(k+1))] using houter.comp t ha

/-- The negated proposition here is exactly the right side of
`BiasTransfer.iff_biased_derivative`, since the two diagonals agree by definition. -/
theorem no_biased_bound_of_gate {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (t a : ℝ) (ht : |t| < 1) (fixed : H f t = t) (slope : HasDerivAt (H f) a t)
    (gain : Real.sqrt (fourierDegree f) < |a|) :
    ¬ ∃ C : ℝ, ∀ m : ℕ, ∀ g : Cube (Fin m) → ℝ, IsBoolean g →
      ∀ z : ℝ, |z| ≤ 1 →
        (1 - |z|) * |deriv (H g) z| ≤ C * Real.sqrt (fourierDegree g) := by
  rintro ⟨C, hC⟩
  let D := Real.sqrt (fourierDegree f)
  let r := (D + |a|)/2
  let B := max C 0
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hDr : D < r := by dsimp [r, D] at *; linarith
  have hr : 0 < r := lt_of_le_of_lt hD hDr
  have hratio : 1 < |a| / r := (one_lt_div hr).mpr (by dsimp [r, D]; linarith)
  have hδ : 0 < 1 - |t| := sub_pos.mpr ht
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B/(1-|t|)) hratio
  have hk' : B/(1-|t|) < (|a|/r)^(k+1) := by
    refine hk.trans_le ?_
    rw [pow_succ]
    calc
      _ = (|a|/r)^k * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio.le (pow_nonneg (div_nonneg (abs_nonneg _) hr.le) _)
  have lo : B * r^(k+1) < (1-|t|) * |a|^(k+1) := by
    have hh := (div_lt_iff₀ hδ).mp hk'
    rw [div_pow] at hh
    apply (lt_div_iff₀ (pow_pos hr (k+1))).mp
    calc
      B < (|a|^(k+1)/r^(k+1)) * (1-|t|) := hh
      _ = _ := by ring
  obtain ⟨m, g, hg, hd, _, ha⟩ := fixed_point_iterates f hf t a fixed slope k
  have hd₀ : (fourierDegree f : ℝ) ≤ r^2 := calc
    _ = D^2 := (Real.sq_sqrt (by positivity)).symm
    _ ≤ _ := pow_le_pow_left₀ hD hDr.le _
  have hs : (fourierDegree g : ℝ) ≤ (r^(k+1))^2 := calc
    _ ≤ (fourierDegree f : ℝ)^(k+1) := by exact_mod_cast hd
    _ ≤ (r^2)^(k+1) := pow_le_pow_left₀ (by positivity) hd₀ _
    _ = _ := by simp only [← pow_mul, Nat.mul_comm 2 (k+1)]
  have hsqrt := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (pow_nonneg hr.le _)] at hsqrt
  have upper := hC m g hg t ht.le
  rw [ha.deriv, abs_pow] at upper
  apply (not_lt_of_ge (upper.trans (show
      C * Real.sqrt (fourierDegree g) ≤ B*r^(k+1) from calc
    _ ≤ B * Real.sqrt (fourierDegree g) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (le_max_right _ _))))
  exact lo

end BlockAmplifier
```
