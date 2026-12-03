```lean
theorem inverse_snow_max_interval (n : ℕ) (R : ℕ → ℕ → ℝ) (hn : 0 < n)
    {K : ℝ} (hK : K ≤ R 0 n) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ K ≤ R a b ∧
      ∀ u v : ℕ, u < v → v ≤ n → R u v ≤ R a b := by
  let pairs := ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
    (fun ij : ℕ × ℕ => ij.1 < ij.2)
  have mem (u v : ℕ) : (u,v) ∈ pairs ↔ u < v ∧ v ≤ n := by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have H := (mem 0 n).mpr ⟨hn, le_rfl⟩
  obtain ⟨⟨a,b⟩, hab, hbest⟩ := Finset.exists_max_image pairs
    (fun ij => R ij.1 ij.2) ⟨(0,n), H⟩
  obtain ⟨hlt, hle⟩ := (mem a b).mp hab
  exact ⟨a, b, hlt, hle, hK.trans (hbest _ H),
    fun u v huv hv => hbest (u,v) ((mem u v).mpr ⟨huv,hv⟩)⟩

theorem inverse_snow_extract {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → E) (c : ℕ → ℝ) (hc : StrictMono c)
    {n : ℕ} (hn : 0 < n) {p K : ℝ} (hp : 0 < p) (hK : 0 < K)
    (hstep : ∀ i < n, ‖v (i+1) - v i‖ ^ p = c (i+1) - c i)
    (hratio : K ≤ ‖v n - v 0‖ / (c n - c 0) ^ (1 / p)) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ 0 < ‖v b - v a‖ ∧
      ∃ t : ℕ → ℝ, t 0 = 0 ∧ t (b-a) = 1 ∧
        (∀ i ≤ b-a, 0 ≤ t i ∧ t i ≤ 1 ∧
          ‖v (a+i) - v a‖ ≤ ‖v b - v a‖ * (t i) ^ (1/p) ∧
          ‖v (a+i) - v b‖ ≤ ‖v b - v a‖ * (1-t i) ^ (1/p)) ∧
        ∀ i < b-a, ‖v (a+i+1) - v (a+i)‖ ≤ ‖v b - v a‖ / K := by
  let R (u j : ℕ) := ‖v j - v u‖ / (c j - c u) ^ (1/p)
  obtain ⟨a,b,hab,hbn,hgain,hmax⟩ := inverse_snow_max_interval n R hn hratio
  have hd := sub_pos.mpr (hc hab)
  have he : 0 < 1 / p := one_div_pos.mpr hp
  have gain : K * (c b-c a) ^ (1/p) ≤ ‖v b - v a‖ :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hd _)).mp hgain
  have local_bd (u j : ℕ) (huj : u ≤ j) (hj : j ≤ n) :
      ‖v j - v u‖ ≤ ‖v b - v a‖ * ((c j - c u) / (c b - c a)) ^ (1/p) := by
    rcases eq_or_lt_of_le huj with rfl | h
    · simp [Real.zero_rpow he.ne']
    have dd := sub_pos.mpr (hc h)
    have H := (div_le_iff₀ (Real.rpow_pos_of_pos dd (1/p))).mp
      (show ‖v j - v u‖ / (c j - c u) ^ (1/p) ≤ R a b from hmax u j h hj)
    rw [Real.div_rpow dd.le hd.le]
    dsimp [R] at H
    exact H.trans_eq (by ring)
  let t (i : ℕ) := (c (a+i) - c a) / (c b - c a)
  refine ⟨a,b,hab,hbn,(mul_pos hK (Real.rpow_pos_of_pos hd _)).trans_le gain,
    t, by simp [t], ?_, ?_, ?_⟩
  · simp [t, show a + (b-a) = b by omega, hd.ne']
  · intro i hi
    have H : a+i ≤ b := by omega
    have A := hc.monotone (show a ≤ a+i by omega)
    have B := hc.monotone H
    refine ⟨div_nonneg (sub_nonneg.mpr A) hd.le,
      (div_le_iff₀ hd).mpr (by linarith), local_bd a (a+i) (by omega) (by omega), ?_⟩
    have suffix : 1 - t i = (c b - c (a+i)) / (c b - c a) := by
      dsimp [t]
      field_simp [hd.ne'] <;> ring
    rw [norm_sub_rev (v (a+i)) (v b), suffix]
    exact local_bd _ _ H hbn
  · intro i hi
    have cost : ‖v (a+i+1) - v (a+i)‖ ^ p ≤ c b - c a := by
      rw [hstep (a+i) (by omega)]
      linarith only [hc.monotone (show a ≤ a+i by omega),
        hc.monotone (show a+i+1 ≤ b by omega)]
    have H := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) cost he.le
    rw [← Real.rpow_mul (norm_nonneg _), show p * (1/p) = 1 by field_simp,
      Real.rpow_one] at H
    exact H.trans ((le_div_iff₀ hK).mpr (by linarith only [gain]))
```
