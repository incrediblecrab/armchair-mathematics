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
    _ ≤ _ := add_le_add
      ((addL (h + low) high).trans (add_le_add (addL h low) le_rfl))
      (eLpNorm_sum_le (f := band) (s := Finset.univ) hp)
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

theorem cylinder_shell_parameters {δ H L T : ℝ} (hδ : 0 < δ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) :
    ∃ (s : ℝ) (k : ℕ), 0 < s ∧ s ≤ 1/2 ∧ 0 < k ∧
      H*s^3 + L*s^5 + T / 2^k ≤ δ*s^2/2 := by
  let s : ℝ := min (1/2) (δ / (4*(1+H+L)))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hc : s ≤ 1/2 := min_le_left _ _
  have hx : s * (4*(1+H+L)) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hs1 : s ≤ 1 := by linarith
  have h53 : s^5 ≤ s^3 := calc
    _ = (s^3*s)*s := by ring
    _ ≤ (s^3*1)*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by positivity)) hs1 hs.le (by positivity)
    _ = _ := by ring
  have hc' : (H+L)*s ≤ δ/4 := by linarith only [hx, hs]
  have hspace : H*s^3 + L*s^5 ≤ δ*s^2/4 := calc
    _ ≤ H*s^3 + L*s^3 := add_le_add le_rfl (mul_le_mul_of_nonneg_left h53 hL)
    _ = ((H+L)*s)*s^2 := by ring
    _ ≤ (δ/4)*s^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ = _ := by ring
  have hg : 0 < δ*s^2/4 := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (δ*s^2/4)) (by norm_num : (1:ℝ) < 2)
  have hn' := (div_lt_iff₀ hg).mp hn
  have hn1 : (2:ℝ)^n ≤ 2^(n+1) := by rw [pow_succ]; linarith [pow_pos (by norm_num : (0:ℝ)<2) n]
  have ht : T / 2^(n+1) ≤ δ*s^2/4 := by
    apply (le_div_iff₀' hg).mp at * <;> skip
    first
    | exact (div_le_iff₀ (by positivity)).mpr
        (by simpa only [mul_comm] using hn'.le.trans (mul_le_mul_of_nonneg_right hn1 hg.le))
    | exact (div_le_iff₀ (by positivity)).mpr
        ((by linarith only [hn'] : T ≤ (δ*s^2/4)*2^n).trans
          (mul_le_mul_of_nonneg_left hn1 hg.le))
  exact ⟨s, n+1, hs, hc, Nat.succ_pos _, by linarith only [hspace, ht]⟩
```
