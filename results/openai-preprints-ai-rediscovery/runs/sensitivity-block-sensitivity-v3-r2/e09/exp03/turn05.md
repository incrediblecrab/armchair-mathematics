```lean
namespace SpectralPacking

noncomputable def step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (v : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f (flip x {i}) ≠ f x), v (flip x {i})

theorem step_domination {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v w : (I → Bool) → ℝ} {a : ℝ} (h : ∀ y, v y ≤ a * w y) (x : I → Bool) :
    step f v x ≤ a * step f w x := by
  classical
  unfold step
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _

theorem step_one {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    step f (fun _ => 1) x = (sensitivityAt f x : ℝ) := by
  classical
  simp [step, sensitivityAt]

theorem touches_barrier {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v w : (I → Bool) → ℝ} {m : ℝ} (hv : ∃ x, 0 < v x) (hw : ∀ x, 0 < w x)
    (hm : ∀ x, m * v x ≤ step f (step f v) x) :
    ∃ x, 0 < v x ∧ m * w x ≤ step f (step f w) x := by
  classical
  obtain ⟨z, hz⟩ := hv
  let D := fun y => v y / w y
  obtain ⟨x, _, hmax⟩ := (Finset.univ : Finset (I → Bool)).exists_max_image D
    ⟨z, Finset.mem_univ z⟩
  have hD : 0 < D x := lt_of_lt_of_le (div_pos hz (hw z)) (hmax z (Finset.mem_univ z))
  have hle (y : I → Bool) : v y ≤ D x * w y :=
    (div_le_iff₀ (hw y)).mp (hmax y (Finset.mem_univ y))
  have he : D x * w x = v x := div_mul_cancel₀ _ (ne_of_gt (hw x))
  refine ⟨x, he ▸ mul_pos hD (hw x), (mul_le_mul_left₀ hD).mp ?_⟩
  calc
    D x * (m * w x) = m * (D x * w x) := by ring
    _ = m * v x := by rw [he]
    _ ≤ step f (step f v) x := hm x
    _ ≤ D x * step f (step f w) x :=
      step_domination f (w := step f w) (fun y => step_domination f hle y) x

theorem certificate_le_sensitivity_sq {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v : (I → Bool) → ℝ} {m : ℝ} (hv : ∃ x, 0 < v x)
    (hm : ∀ x, m * v x ≤ step f (step f v) x) :
    m ≤ (sensitivity f : ℝ) ^ 2 := by
  classical
  have hs (x : I → Bool) : (sensitivityAt f x : ℝ) ≤ (sensitivity f : ℝ) := by
    exact_mod_cast (show sensitivityAt f x ≤ sensitivity f from
      Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x))
  have h (y : I → Bool) : step f (fun _ => 1) y ≤ (sensitivity f : ℝ) * 1 := by
    rw [step_one, mul_one]
    exact hs y
  obtain ⟨x, _, hx⟩ := touches_barrier f (w := fun _ => 1) hv (fun _ => zero_lt_one) hm
  calc
    m = m * 1 := (mul_one m).symm
    _ ≤ step f (step f (fun _ => 1)) x := hx
    _ ≤ (sensitivity f : ℝ) * step f (fun _ => 1) x :=
      step_domination f (w := fun _ => 1) h x
    _ ≤ (sensitivity f : ℝ) ^ 2 := by
      rw [step_one, pow_two]
      exact mul_le_mul_of_nonneg_left (hs x) (by positivity)

theorem P_of_block_certificates
    (h : ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
      ∃ v : (Fin n → Bool) → ℝ, (∃ x, 0 < v x) ∧
        ∀ x, (blockSensitivity f : ℝ) * v x ≤ step f (step f v) x) : P := by
  refine ⟨1, ?_⟩
  intro n f
  obtain ⟨v, hv, hm⟩ := h n f
  simpa only [one_mul] using certificate_le_sensitivity_sq f hv hm

-- On a packet component a two-step move chooses one of t ready packets
-- and replaces its leaf by any of the d leaves, including its original leaf.
theorem packet_component_iff (t d : ℕ) [NeZero d] (m : ℝ) :
    (∃ v : (Fin t → Fin d) → ℝ, (∃ x, 0 < v x) ∧
      ∀ x, m * v x ≤ ∑ i : Fin t, ∑ b : Fin d, v (Function.update x i b)) ↔
      m ≤ (t : ℝ) * (d : ℝ) := by
  classical
  constructor
  · rintro ⟨v, ⟨z, hz⟩, hm⟩
    obtain ⟨x, _, hmax⟩ := Finset.univ.exists_max_image v ⟨z, Finset.mem_univ z⟩
    have hx : 0 < v x := lt_of_lt_of_le hz (hmax z (Finset.mem_univ z))
    apply (mul_le_mul_right₀ hx).mp
    calc
      m * v x ≤ _ := hm x
      _ ≤ ∑ _i : Fin t, ∑ _b : Fin d, v x :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ =>
          hmax (Function.update x i b) (Finset.mem_univ _)
      _ = ((t : ℝ) * (d : ℝ)) * v x := by simp [nsmul_eq_mul, mul_assoc]
  · intro hm
    refine ⟨fun _ => 1, ⟨fun _ => 0, zero_lt_one⟩, ?_⟩
    intro x
    simpa [nsmul_eq_mul] using hm

end SpectralPacking
```
