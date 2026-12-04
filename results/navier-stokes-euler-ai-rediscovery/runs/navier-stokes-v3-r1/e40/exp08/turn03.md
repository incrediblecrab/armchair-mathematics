```lean
open MeasureTheory
open scoped ENNReal BigOperators

set_option maxHeartbeats 1500000 in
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
  let L := fun w : α → V => eLpNorm w 3 μ
  have addL (a b : α → V) : L (a+b) ≤ L a + L b :=
    eLpNorm_add_le (f := a) (g := b) hp
  have hsum : L u ≤ L h + L low + L high + ∑ j, L (band j) := calc
    _ = L (h + low + high + ∑ j, band j) := eLpNorm_congr_ae hu
    _ ≤ L (h + low + high) + L (∑ j, band j) := addL _ _
    _ ≤ L (h + low + high) + ∑ j, L (band j) :=
      add_le_add_left (eLpNorm_sum_le (f := band) (s := Finset.univ) hp) _
    _ ≤ _ := add_le_add_right ((addL _ _).trans (add_le_add_right (addL h low) _)) _
  have hbl : ∀ j ∈ (Finset.univ : Finset (Fin J)), L (band j) ≠ ⊤ :=
    fun j _ => (hb j).eLpNorm_lt_top.ne
  have hsfin := ENNReal.sum_ne_top.mpr hbl
  have hhfin : L h ≠ ⊤ := hh.eLpNorm_lt_top.ne
  have hlfin : L low ≠ ⊤ := hl.eLpNorm_lt_top.ne
  have htfin : L high ≠ ⊤ := ht.eLpNorm_lt_top.ne
  have hhl := ENNReal.add_ne_top.mpr ⟨hhfin, hlfin⟩
  have hht := ENNReal.add_ne_top.mpr ⟨hhl, htfin⟩
  have htall := ENNReal.add_ne_top.mpr ⟨hht, hsfin⟩
  change R ≤ (L u).toReal at hterminal
  change (L h).toReal + (L low).toReal + (L high).toReal ≤ R / 2 at herrors
  have hreal := hterminal.trans (ENNReal.toReal_mono htall hsum)
  rw [ENNReal.toReal_add hht hsfin, ENNReal.toReal_add hhl htfin,
    ENNReal.toReal_add hhfin hlfin, ENNReal.toReal_sum hbl] at hreal
  change ∃ j, R / (2 * J) ≤ (L (band j)).toReal
  by_contra! hsmall
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hs := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hsmall j)
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc : (∑ _j : Fin J, R / (2 * J)) = R / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hJ'] <;> ring
  rw [hc] at hs
  linarith

theorem cylinder_high_cubic_slice {N a b q d M S : ℝ}
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hM : a ≤ M) (hS : 0 ≤ S)
    (hfreq : N^6 * a ≤ d) (hsob : b ≤ S^2 * d)
    (hinterp : q^2 ≤ a^3 * b^3) :
    N^3 * q ≤ M * S^3 * d^2 := by
  have hMs : a^2 ≤ M^2 := pow_le_pow_left₀ ha hM 2
  have hprod := mul_le_mul hMs hfreq (mul_nonneg (pow_nonneg hN _) ha)
    (sq_nonneg M)
  have hpow : b^3 ≤ (S^2*d)^3 := pow_le_pow_left₀ hb hsob 3
  have hsq : (N^3*q)^2 ≤ (M*S^3*d^2)^2 := calc
    _ = N^6 * q^2 := by ring
    _ ≤ N^6 * (a^3*b^3) := mul_le_mul_of_nonneg_left hinterp (pow_nonneg hN _)
    _ = (a^2 * (N^6*a)) * b^3 := by ring
    _ ≤ (M^2*d) * (S^2*d)^3 :=
      mul_le_mul hprod hpow (pow_nonneg hb _) (mul_nonneg (sq_nonneg _) hd)
    _ = _ := by ring
  have hm := ha.trans hM
  have hnon : 0 ≤ M*S^3*d^2 := by positivity
  exact le_of_not_gt fun h => (not_lt_of_ge hsq) (pow_lt_pow_left₀ h hnon (by decide : 2 ≠ 0))

#check integral_mono_of_nonneg
#check integral_mono_ae
#check Integrable.mono'
#check Real.rpow_le_rpow
#check Real.mul_rpow
#check MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
#check MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_nonneg
#check MeasureTheory.eLpNorm'_le_eLpNorm'_mul_eLpNorm'
#check eLpNorm_le_eLpNorm_mul_eLpNorm_of_eLpNorm_le_mul
```
