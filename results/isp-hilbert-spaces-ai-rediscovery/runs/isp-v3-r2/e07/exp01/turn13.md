```lean
open scoped BigOperators

-- A nearly invariant finite-dimensional cut for an isometry also approximates
-- the cut from the reverse direction, since its compressed map is onto.
theorem finite_cut_reverse_approx
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : Submodule ℂ H) [FiniteDimensional ℂ F]
    (U : H →ₗ[ℂ] H) (A : F →ₗ[ℂ] F) {ε : ℝ} (hε : 0 ≤ ε) (hlt : ε < 1)
    (hU : ∀ v, ‖U v‖ = ‖v‖)
    (herr : ∀ v : F, ‖U (v : H) - (A v : H)‖ ≤ ε * ‖(v : H)‖) :
    ∀ y : F, ∃ v : F, A v = y ∧
      ‖U (v : H) - (y : H)‖ ≤ ε / (1 - ε) * ‖(y : H)‖ := by
  have hlo (v : F) : (1 - ε) * ‖(v : H)‖ ≤ ‖(A v : H)‖ := by
    have hh := norm_add_le (U (v : H) - (A v : H)) (A v : H)
    rw [sub_add_cancel, hU] at hh
    linarith [herr v]
  have hinj : Function.Injective A := by
    intro v w he
    have hz : A (v - w) = 0 := by rw [map_sub, he, sub_self]
    have hh := hlo (v - w)
    rw [hz] at hh
    change (1 - ε) * ‖v - w‖ ≤ ‖(0 : H)‖ at hh
    rw [norm_zero] at hh
    by_contra hn
    exact (not_lt_of_ge hh)
      (mul_pos (sub_pos.mpr hlt) (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  have hsur : Function.Surjective A := by
    first
    | exact (LinearMap.injective_iff_surjective (f := A)).mp hinj
    | exact (LinearMap.injective_iff_surjective A).mp hinj
    | exact?
  intro y
  obtain ⟨v, rfl⟩ := hsur y
  refine ⟨v, rfl, (herr v).trans ?_⟩
  have hv : ‖(v : H)‖ ≤ ‖(A v : H)‖ / (1 - ε) :=
    (le_div_iff₀ (sub_pos.mpr hlt)).mpr (by simpa only [mul_comm] using hlo v)
  calc
    ε * ‖(v : H)‖ ≤ ε * (‖(A v : H)‖ / (1 - ε)) :=
      mul_le_mul_of_nonneg_left hv hε
    _ = ε / (1 - ε) * ‖(A v : H)‖ := by ring

theorem finite_cut_power_error
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : Submodule ℂ H) (U : H →ₗ[ℂ] H) (A : F →ₗ[ℂ] F) {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ v, ‖U v‖ = ‖v‖) (hA : ∀ v : F, ‖(A v : H)‖ ≤ ‖(v : H)‖)
    (herr : ∀ v : F, ‖U (v : H) - (A v : H)‖ ≤ ε * ‖(v : H)‖) :
    ∀ (k : ℕ) (v : F),
      ‖(U ^ k) (v : H) - ((A ^ k) v : H)‖ ≤ (k : ℝ) * ε * ‖(v : H)‖ := by
  have hpow (k : ℕ) (v : F) : ‖((A ^ k) v : H)‖ ≤ ‖(v : H)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      exact (hA ((A ^ k) v)).trans ih
  intro k
  induction k with
  | zero => intro v; simp
  | succ k ih =>
    intro v
    rw [pow_succ' U, pow_succ' A]
    let w : F := (A ^ k) v
    let x : H := (U ^ k) (v : H)
    change ‖U x - (A w : H)‖ ≤ _
    calc
      _ ≤ ‖U x - U (w : H)‖ + ‖U (w : H) - (A w : H)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (U x) (U (w : H)) (A w : H)
      _ ≤ (k : ℝ) * ε * ‖(v : H)‖ + ε * ‖(v : H)‖ := by
        rw [← U.map_sub, hU]
        exact add_le_add (ih v)
          ((herr w).trans (mul_le_mul_of_nonneg_left (hpow k v) hε))
      _ = _ := by push_cast; ring
```
