```lean
theorem marked_glue_largest_root_minimax
    (f a g c u v : ℝ → ℝ) (z : ℝ)
    (hu : Continuous u) (hv : Continuous v)
    (hmu : Antitone u) (hmv : Antitone v)
    (hbu : ∀ b : ℝ, ∃ s, b < u s) (hbv : ∀ b : ℝ, ∃ s, b < v s)
    (hfu : ∀ s : ℝ, IsGreatest {t : ℝ | f t + s * a t = 0} (u s))
    (hgv : ∀ s : ℝ, IsGreatest {t : ℝ | g t + s * c t = 0} (v s)) :
    ∃ s : ℝ, u s = v (z - s) ∧
      IsGreatest {t : ℝ | z * a t * c t + f t * c t + a t * g t = 0} (u s) ∧
      IsLeast (Set.range (fun r : ℝ => max (u r) (v (z - r)))) (u s) := by
  have earlier (F A U : ℝ → ℝ) (hU : Continuous U) (hm : Antitone U)
      (hb : ∀ b : ℝ, ∃ r, b < U r)
      (hG : ∀ r : ℝ, IsGreatest {t : ℝ | F t + r * A t = 0} (U r))
      (s t : ℝ) (ht : U s < t) :
      ∃ r : ℝ, r < s ∧ F t + r * A t = 0 ∧ A t ≠ 0 := by
    obtain ⟨l, hl⟩ := hb t
    have hls : l < s := lt_of_not_ge fun h => (ht.trans hl).not_ge (hm h)
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hls.le hU.continuousOn
      (show t ∈ Set.Icc (U s) (U l) from ⟨ht.le, hl.le⟩)
    have hfr : F (U r) + r * A (U r) = 0 := (hG r).1
    rw [he] at hfr
    refine ⟨r, lt_of_le_of_ne hr.2 (fun hrs => ht.ne (hrs ▸ he)), hfr, ?_⟩
    intro hA
    have hF : F t = 0 := by simpa [hA] using hfr
    exact ht.not_ge ((hG s).2 (show t ∈ {y : ℝ | F y + s * A y = 0} by
      change F t + s * A t = 0
      simp [hF, hA]))
  obtain ⟨l, hl⟩ := hbu (v z)
  obtain ⟨r, hr⟩ := hbv (u 0)
  let L : ℝ := min l 0
  let R : ℝ := max (z - r) 0
  have hL0 : L ≤ 0 := min_le_right _ _
  have h0R : 0 ≤ R := le_max_right _ _
  have hL : v (z - L) ≤ u L := calc
    v (z - L) ≤ v z := hmv (by linarith)
    _ ≤ u l := hl.le
    _ ≤ u L := hmu (min_le_left _ _)
  have hRr : z - r ≤ R := le_max_left _ _
  have hR : u R ≤ v (z - R) := calc
    u R ≤ u 0 := hmu h0R
    _ ≤ v r := hr.le
    _ ≤ v (z - R) := hmv (by linarith)
  let D : ℝ → ℝ := fun s => v (z - s) - u s
  have hD : Continuous D := (hv.comp (continuous_const.sub continuous_id)).sub hu
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (hL0.trans h0R) hD.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (D L) (D R) from ⟨sub_nonpos.mpr hL, sub_nonneg.mpr hR⟩)
  have he : u s = v (z - s) := (sub_eq_zero.mp hs).symm
  refine ⟨s, he, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h₁ : f (u s) + s * a (u s) = 0 := (hfu s).1
    have h₂ : g (u s) + (z - s) * c (u s) = 0 := by
      rw [he]
      exact (hgv (z - s)).1
    change z * a (u s) * c (u s) + f (u s) * c (u s) + a (u s) * g (u s) = 0
    linear_combination c (u s) * h₁ + a (u s) * h₂
  · intro t hzero
    change z * a t * c t + f t * c t + a t * g t = 0 at hzero
    by_contra! ht
    obtain ⟨i, hi, hfi, ha⟩ := earlier f a u hu hmu hbu hfu s t ht
    obtain ⟨j, hj, hgj, hc⟩ := earlier g c v hv hmv hbv hgv (z - s) t (he ▸ ht)
    have hp : 0 < z - i - j := by linarith
    apply mul_ne_zero (mul_ne_zero hp.ne' ha) hc
    linear_combination hzero - c t * hfi - a t * hgj
  · exact ⟨s, max_eq_left he.ge⟩
  · rintro _ ⟨k, rfl⟩
    rcases le_total k s with h | h
    · exact (hmu h).trans (le_max_left _ _)
    · exact he.le.trans ((hmv (show z - k ≤ z - s by linarith)).trans (le_max_right _ _))

open scoped Kronecker in
theorem marked_glue_ray_psd_iff {n m : Type*} [Fintype n] [Fintype m]
    (H A : Matrix n n ℝ) (J C : Matrix m m ℝ)
    (hH : H.IsSymm) (hJ : J.IsSymm) (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hnA : A ≠ 0) (hnC : C ≠ 0)
    (f a g c u v : ℝ → ℝ) (z : ℝ)
    (hu : Continuous u) (hv : Continuous v)
    (hmu : Antitone u) (hmv : Antitone v)
    (hbu : ∀ b : ℝ, ∃ s, b < u s) (hbv : ∀ b : ℝ, ∃ s, b < v s)
    (hfu : ∀ s : ℝ, IsGreatest {t : ℝ | f t + s * a t = 0} (u s))
    (hgv : ∀ s : ℝ, IsGreatest {t : ℝ | g t + s * c t = 0} (v s))
    (hsectionF : ∀ s : ℝ, u s ≤ 0 ↔ (H + s • A).PosSemidef)
    (hsectionG : ∀ s : ℝ, v s ≤ 0 ↔ (J + s • C).PosSemidef) :
    (∀ t : ℝ, z * a t * c t + f t * c t + a t * g t = 0 → t ≤ 0) ↔
      ((H ⊗ₖ C) + (A ⊗ₖ J) + z • (A ⊗ₖ C)).PosSemidef := by
  obtain ⟨s, he, hmax, hmin⟩ := marked_glue_largest_root_minimax f a g c u v z
    hu hv hmu hmv hbu hbv hfu hgv
  rw [marked_kronecker_psd_iff H A J C z hH hJ hA hC hnA hnC]
  constructor
  · intro h
    have hs : u s ≤ 0 := h _ hmax.1
    exact ⟨s, z - s, by ring, (hsectionF s).mp hs, (hsectionG _).mp (he ▸ hs)⟩
  · rintro ⟨i, j, hij, hi, hj⟩ t ht
    have hm : u s ≤ max (u i) (v (z - i)) :=
      hmin.2 ⟨i, rfl⟩
    rw [show z - i = j by linarith] at hm
    exact (hmax.2 ht).trans (hm.trans (max_le ((hsectionF i).mpr hi) ((hsectionG j).mpr hj)))
```
