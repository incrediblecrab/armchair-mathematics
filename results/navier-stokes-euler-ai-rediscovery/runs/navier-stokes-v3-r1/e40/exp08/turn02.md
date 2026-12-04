```lean
open MeasureTheory
open scoped ENNReal BigOperators

theorem cylinder_shell_extract {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {μ : Measure α} {J : ℕ} (hJ : 0 < J)
    {u h low high : α → V} {band : Fin J → α → V} {R : ℝ}
    (hu : u =ᵐ[μ] h + low + high + ∑ j, band j)
    (hh : MemLp h 3 μ) (hl : MemLp low 3 μ) (ht : MemLp high 3 μ)
    (hb : ∀ j, MemLp (band j) 3 μ)
    (hterminal : R ≤ (eLpNorm u 3 μ).toReal)
    (herrors : (eLpNorm h 3 μ).toReal + (eLpNorm low 3 μ).toReal +
      (eLpNorm high 3 μ).toReal ≤ R / 2) :
    ∃ j, R / (2 * J) ≤ (eLpNorm (band j) 3 μ).toReal := by
  classical
  have hp : (1 : ℝ≥0∞) ≤ 3 := by norm_num
  have hsum : eLpNorm u 3 μ ≤ eLpNorm h 3 μ + eLpNorm low 3 μ +
      eLpNorm high 3 μ + ∑ j, eLpNorm (band j) 3 μ := by
    rw [eLpNorm_congr_ae hu]
    exact (eLpNorm_add_le hp).trans (add_le_add
      ((eLpNorm_add_le hp).trans (add_le_add_right (eLpNorm_add_le hp) _))
      (eLpNorm_sum_le hp))
  have hbl : ∀ j ∈ (Finset.univ : Finset (Fin J)), eLpNorm (band j) 3 μ ≠ ⊤ :=
    fun j _ => (hb j).eLpNorm_lt_top.ne
  have hfin : (∑ j, eLpNorm (band j) 3 μ) ≠ ⊤ := by
    simpa using hbl
  have hhl : eLpNorm h 3 μ + eLpNorm low 3 μ ≠ ⊤ := by
    simp [hh.eLpNorm_lt_top.ne, hl.eLpNorm_lt_top.ne]
  have hht : eLpNorm h 3 μ + eLpNorm low 3 μ + eLpNorm high 3 μ ≠ ⊤ := by
    simp [hhl, hh.eLpNorm_lt_top.ne, hl.eLpNorm_lt_top.ne, ht.eLpNorm_lt_top.ne]
  have htall : eLpNorm h 3 μ + eLpNorm low 3 μ + eLpNorm high 3 μ +
      ∑ j, eLpNorm (band j) 3 μ ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨hht, hfin⟩
  have hreal := hterminal.trans (ENNReal.toReal_mono htall hsum)
  rw [ENNReal.toReal_add hht hfin, ENNReal.toReal_add hhl ht.eLpNorm_lt_top.ne,
    ENNReal.toReal_add hh.eLpNorm_lt_top.ne hl.eLpNorm_lt_top.ne,
    ENNReal.toReal_sum hbl] at hreal
  by_contra! hsmall
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hs := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hsmall j)
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc : (∑ _j : Fin J, R / (2 * J)) = R / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hc] at hs
  linarith

#check integral_mul_le_Lp_mul_Lq_of_nonneg
#check Real.HolderConjugate
#check memLp_norm_rpow_iff
#check MemLp.norm_rpow
#check ENNReal.sum_ne_top
#check eLpNorm_eq_integral_rpow_norm
#check integral_rpow_norm_eq_rpow_eLpNorm
```
