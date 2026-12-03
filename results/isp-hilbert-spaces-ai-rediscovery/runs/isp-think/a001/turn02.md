```lean
/-- In a linearly independent Krylov prefix, evaluation at `c` in the power
basis gives the exact squared error required by `linear_seed_bounded_sums_iff_proper`. -/
theorem krylov_linear_seed_exact_error
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (c : ℂ) (n : ℕ)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] [CompleteSpace V]
    (b : Module.Basis (Fin (n + 2)) ℂ V)
    (hb : ∀ i : Fin (n + 2), (b i : H) = ((T : H → H)^[i.val]) u)
    (e : OrthonormalBasis (Fin (n + 2)) ℂ V) :
    IsLeast {r : ℝ | ∃ w ∈ Submodule.span ℂ (Set.range fun i : Fin (n + 1) =>
      ((T : H → H)^[i.val]) (T u - c • u)), ‖u - w‖ ^ 2 = r}
      (∑ j : Fin (n + 2), ‖b.constr ℂ (fun i => c ^ i.val) (e j)‖ ^ 2)⁻¹ := by
  classical
  let L₀ : V →ₗ[ℂ] ℂ := b.constr ℂ (fun i => c ^ i.val)
  let L : V →L[ℂ] ℂ := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
  let W := Submodule.span ℂ (Set.range fun i : Fin (n + 1) =>
    ((T : H → H)^[i.val]) (T u - c • u))
  let S : ℝ := ∑ j : Fin (n + 2), ‖L (e j)‖ ^ 2
  change IsLeast {r : ℝ | ∃ w ∈ W, ‖u - w‖ ^ 2 = r} S⁻¹
  have hL (i : Fin (n + 2)) : L (b i) = c ^ i.val := by
    change b.constr ℂ (fun j => c ^ j.val) (b i) = _
    simp
  have hu : (b 0 : H) = u := hb 0
  have hL0 : L (b 0) = 1 := by simpa using hL 0
  have hLne : L ≠ 0 := by
    intro hz
    simp [hz] at hL0
  have hpow (k : ℕ) :
      ((T : H → H)^[k]) (T u - c • u) =
        ((T : H → H)^[k + 1]) u - c • ((T : H → H)^[k]) u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simpa only [Function.iterate_succ_apply', map_sub, map_smul] using congrArg T ih
  have hdiff (i : Fin (n + 1)) :
      ((T : H → H)^[i.val]) (T u - c • u) =
        ((b i.succ - c • b i.castSucc : V) : H) := by
    change _ = (b i.succ : H) - c • (b i.castSucc : H)
    simp only [hpow, hb]
    rfl
  have hdiff0 (i : Fin (n + 1)) : L (b i.succ - c • b i.castSucc) = 0 := by
    simp only [map_sub, map_smul, hL]
    change c ^ (i.val + 1) - c * c ^ i.val = 0
    rw [pow_succ', sub_self]
  have hWker : W ≤ (LinearMap.ker L.toLinearMap).map V.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨b i.succ - c • b i.castSucc, hdiff0 i, (hdiff i).symm⟩
  have hdmem (i : Fin (n + 1)) :
      (b i.succ : H) - c • (b i.castSucc : H) ∈ W := by
    change ((b i.succ - c • b i.castSucc : V) : H) ∈ W
    rw [← hdiff i]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hrec (i : Fin (n + 2)) : (b i : H) - c ^ i.val • u ∈ W := by
    induction i using Fin.induction with
    | zero => simp [hu]
    | succ i ih =>
      have heq : (b i.succ : H) - c ^ i.succ.val • u =
          ((b i.succ : H) - c • (b i.castSucc : H)) +
            c • ((b i.castSucc : H) - c ^ i.castSucc.val • u) := by
        change (b i.succ : H) - c ^ (i.val + 1) • u =
          _ + c • ((b i.castSucc : H) - c ^ i.val • u)
        simp only [pow_succ', smul_sub, smul_smul] <;> abel
      rw [heq]
      exact W.add_mem (hdmem i) (W.smul_mem c ih)
  let D : V →ₗ[ℂ] H := V.subtype - L.toLinearMap.smulRight u
  have htop : (⊤ : Submodule ℂ V) ≤ W.comap D := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (b i : H) - L (b i) • u ∈ W
    rw [hL]
    exact hrec i
  have hcorr (z : V) : (z : H) - L z • u ∈ W :=
    htop (show z ∈ (⊤ : Submodule ℂ V) from trivial)
  have hm : IsLeast {r : ℝ | ∃ z : V, L z = 1 ∧ ‖z‖ = r} (Real.sqrt S)⁻¹ :=
    least_norm_onb_interpolant e L hLne
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : ((Real.sqrt S)⁻¹) ^ 2 = S⁻¹ := by
    simp only [← one_div, div_pow, one_pow, Real.sq_sqrt hS]
  constructor
  · obtain ⟨z, hz, hnorm⟩ := hm.1
    have hw : u - (z : H) ∈ W := by
      simpa only [hz, one_smul, neg_sub] using W.neg_mem (hcorr z)
    refine ⟨u - (z : H), hw, ?_⟩
    rw [show u - (u - (z : H)) = (z : H) by abel]
    exact (congrArg (fun t : ℝ => t ^ 2) hnorm).trans hs
  · rintro r ⟨w, hw, rfl⟩
    obtain ⟨v, hv, he⟩ := hWker hw
    have hv0 : L v = 0 := hv
    have hev : (v : H) = w := he
    have hone : L (b 0 - v) = 1 := by rw [map_sub, hL0, hv0, sub_zero]
    have hle : (Real.sqrt S)⁻¹ ≤ ‖b 0 - v‖ := hm.2 ⟨b 0 - v, hone, rfl⟩
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg S)) hle 2
    change ((Real.sqrt S)⁻¹) ^ 2 ≤ ‖(b 0 : H) - (v : H)‖ ^ 2 at hsq
    simpa only [hs, hu, hev] using hsq
```
