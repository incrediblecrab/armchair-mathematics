```lean
-- Test whether the prescribed windows can become asymptotically full after
-- an affine change of operator, which preserves all invariant subspaces.
section EndpointWindows

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def endpointWindow (T : H →L[ℂ] H) (u : H) (a b : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ ((fun j : ℕ => ((T : H → H)^[j]) u) '' Set.Icc a b)

theorem endpointWindow_mono (T : H →L[ℂ] H) (u : H) {a b a' b' : ℕ}
    (hl : a' ≤ a) (hr : b ≤ b') :
    endpointWindow T u a b ≤ endpointWindow T u a' b' := by
  apply Submodule.span_mono
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, ⟨hl.trans hj.1, hj.2.trans hr⟩, rfl⟩

theorem endpointWindow_step (T : H →L[ℂ] H) (u : H) {a b : ℕ} {x : H}
    (hx : x ∈ endpointWindow T u a b) :
    T x ∈ endpointWindow T u (a + 1) (b + 1) := by
  have h : endpointWindow T u a b ≤
      (endpointWindow T u (a + 1) (b + 1)).comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change T (((T : H → H)^[j]) u) ∈ endpointWindow T u (a + 1) (b + 1)
    rw [← Function.iterate_succ_apply' (T : H → H) j u]
    exact Submodule.subset_span
      ⟨j + 1, ⟨Nat.succ_le_succ hj.1, Nat.succ_le_succ hj.2⟩, rfl⟩
  exact h hx

-- At m = a - 1 the error bound is 8 * (1/2)^a * ‖u‖.
theorem endpointWindow_near_id_approx (T : H →L[ℂ] H) (u : H)
    (hT : ∀ v : H, ‖T v‖ ≤ 2 * ‖v‖)
    (hD : ∀ v : H, ‖v - T v‖ ≤ (1 / 16 : ℝ) * ‖v‖) (a m : ℕ) :
    ∃ v ∈ endpointWindow T u a (a + m),
      ‖u - v‖ ≤ (4 : ℝ) ^ a * (1 / 8 : ℝ) ^ m * ‖u‖ := by
  induction a generalizing m with
  | zero =>
    refine ⟨u, ?_, ?_⟩
    · exact Submodule.subset_span ⟨0, ⟨Nat.le_refl 0, Nat.zero_le _⟩, rfl⟩
    · rw [sub_self, norm_zero]
      positivity
  | succ a iha =>
    induction m with
    | zero =>
      refine ⟨0, (endpointWindow T u _ _).zero_mem, ?_⟩
      rw [sub_zero, pow_zero, mul_one]
      have hp (j : ℕ) : (1 : ℝ) ≤ 4 ^ j := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ]; linarith
      calc
        ‖u‖ = 1 * ‖u‖ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hp (a + 1)) (norm_nonneg _)
    | succ m ihm =>
      obtain ⟨x, hx, hex⟩ := iha (m + 1)
      obtain ⟨y, hy, hey⟩ := ihm
      let K := endpointWindow T u (a + 1) ((a + 1) + (m + 1))
      have hTx : T x ∈ K := by
        simpa only [K, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using endpointWindow_step T u hx
      have hy' : y ∈ K :=
        endpointWindow_mono T u (a := a + 1) (b := (a + 1) + m)
          (a' := a + 1) (b' := (a + 1) + (m + 1)) le_rfl (by omega) hy
      have hTy : T y ∈ K :=
        endpointWindow_mono T u (a := (a + 1) + 1) (b := ((a + 1) + m) + 1)
          (a' := a + 1) (b' := (a + 1) + (m + 1)) (by omega) (by omega)
          (endpointWindow_step T u hy)
      refine ⟨T x + (y - T y), K.add_mem hTx (K.sub_mem hy' hTy), ?_⟩
      have heq : u - (T x + (y - T y)) =
          T (u - x) + ((u - y) - T (u - y)) := by
        simp only [map_sub]
        abel
      rw [heq]
      calc
        _ ≤ ‖T (u - x)‖ + ‖(u - y) - T (u - y)‖ := norm_add_le _ _
        _ ≤ 2 * ‖u - x‖ + (1 / 16 : ℝ) * ‖u - y‖ :=
          add_le_add (hT _) (hD _)
        _ ≤ 2 * ((4 : ℝ) ^ a * (1 / 8 : ℝ) ^ (m + 1) * ‖u‖) +
              (1 / 16 : ℝ) * ((4 : ℝ) ^ (a + 1) * (1 / 8 : ℝ) ^ m * ‖u‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hex (by norm_num))
            (mul_le_mul_of_nonneg_left hey (by norm_num))
        _ = _ := by simp only [pow_succ]; ring

end EndpointWindows
```
