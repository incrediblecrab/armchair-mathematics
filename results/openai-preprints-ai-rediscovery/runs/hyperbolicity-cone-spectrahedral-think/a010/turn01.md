```lean
open scoped Kronecker

theorem marked_glue_ray_of_pencil_sections
    {n m : Type} [Fintype n] [Fintype m]
    (H A E : Matrix n n ℝ) (J C D : Matrix m m ℝ)
    (hH : H.IsSymm) (hJ : J.IsSymm)
    (hA : A.PosSemidef) (hC : C.PosSemidef)
    (hEA : (E - A).PosSemidef) (hDC : (D - C).PosSemidef)
    (hnA : A ≠ 0) (hnC : C ≠ 0)
    (a b c d : ℝ → ℝ)
    (hF : ∀ s : ℝ, ∃ u : ℝ, IsGreatest {r : ℝ | b r + s * a r = 0} u ∧
      ∀ r : ℝ, (H + s • A + r • E).PosSemidef ↔ u ≤ r)
    (hG : ∀ t : ℝ, ∃ u : ℝ, IsGreatest {r : ℝ | d r + t * c r = 0} u ∧
      ∀ r : ℝ, (J + t • C + r • D).PosSemidef ↔ u ≤ r)
    (z : ℝ) :
    ((H ⊗ₖ C) + (A ⊗ₖ J) + z • (A ⊗ₖ C)).PosSemidef ↔
      ∀ r : ℝ, z * a r * c r + b r * c r + a r * d r = 0 → r ≤ 0 := by
  classical
  choose f hfr hf using hF
  choose g hgr hg using hG
  have regular (k : Type) [Fintype k] (M U V : Matrix k k ℝ) (u : ℝ → ℝ)
      (hU : U.PosSemidef) (hVU : (V - U).PosSemidef) (hn : U ≠ 0)
      (he : ∀ s r : ℝ, (M + s • U + r • V).PosSemidef ↔ u s ≤ r) :
      Antitone u ∧ Continuous u ∧ ∀ r : ℝ, ∃ s : ℝ, r ≤ u s := by
    have sm (B : Matrix k k ℝ) (hB : B.PosSemidef) {q : ℝ} (hq : 0 ≤ q) :
        (q • B).PosSemidef := by
      simpa only [zero_add] using
        (glue_shift_psd (H := (0 : Matrix k k ℝ)) (by rfl) hB q (fun v => by
          have hv : 0 ≤ glueQ B v := by
            rw [glueQ_eq]
            exact hB.dotProduct_mulVec_nonneg v
          simpa [glueQ] using mul_nonneg hq hv))
    have base (s : ℝ) : (M + s • U + u s • V).PosSemidef := (he s _).2 le_rfl
    have anti : Antitone u := by
      intro s t hst
      apply (he t _).1
      rw [show M + t • U + u s • V =
          M + s • U + u s • V + (t - s) • U by rw [sub_smul]; abel]
      exact (base s).add (sm U hU (sub_nonneg.mpr hst))
    have slope {s t : ℝ} (hst : s ≤ t) : u s ≤ u t + (t - s) := by
      apply (he s _).1
      rw [show M + s • U + (u t + (t - s)) • V =
          M + t • U + u t • V + (t - s) • (V - U) by
            simp only [add_smul, sub_smul, smul_sub]
            abel]
      exact (base t).add (sm (V - U) hVU (sub_nonneg.mpr hst))
    refine ⟨anti, ?_, ?_⟩
    · apply Metric.continuous_iff.mpr
      intro x ε hε
      refine ⟨ε, hε, ?_⟩
      intro y hy
      rw [Real.dist_eq, abs_lt] at hy ⊢
      rcases le_total x y with h | h <;>
        constructor <;> linarith only [anti h, slope h, hy.1, hy.2]
    · obtain ⟨v, hv⟩ := glueQ_exists_pos hU hn
      intro r
      let s := -(glueQ M v + r * glueQ V v + 1) / glueQ U v
      refine ⟨s, le_of_not_gt ?_⟩
      intro hlt
      have hp := ((he s r).2 hlt.le).dotProduct_mulVec_nonneg v
      simp only [← glueQ_eq, glueQ_add, glueQ_smul] at hp
      have hs : s * glueQ U v = -(glueQ M v + r * glueQ V v + 1) :=
        div_mul_cancel₀ _ hv.ne'
      linarith only [hp, hs]
  obtain ⟨af, cf, uf⟩ := regular n H A E f hA hEA hnA hf
  obtain ⟨ag, cg, ug⟩ := regular m J C D g hC hDC hnC hg
  have hit (k : ℝ → ℝ) (hk : Continuous k) (hm : Antitone k)
      (hu : ∀ y : ℝ, ∃ v : ℝ, y ≤ k v) (s r : ℝ) (hl : k s < r) :
      ∃ q : ℝ, q < s ∧ k q = r := by
    obtain ⟨v, hv⟩ := hu r
    have hvs : v < s := lt_of_not_ge (fun h => hl.not_ge (hv.trans (hm h)))
    have hi : -r ∈ Set.Icc (-k v) (-k s) := ⟨neg_le_neg hv, neg_le_neg hl.le⟩
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc hvs.le hk.neg.continuousOn hi
    have he' : k q = r := neg_inj.mp (show -(k q) = -r from he)
    exact ⟨q, lt_of_le_of_ne hq.2 (fun h => hl.ne (h ▸ he')), he'⟩
  rw [marked_kronecker_psd_iff H A J C z hH hJ hA hC hnA hnC]
  constructor
  · rintro ⟨s, t, hst, hs, ht⟩ r hroot
    by_contra! hr
    have hfs : f s < r := lt_of_le_of_lt ((hf s 0).1 (by simpa using hs)) hr
    have hgt : g t < r := lt_of_le_of_lt ((hg t 0).1 (by simpa using ht)) hr
    obtain ⟨q, hqs, hqr⟩ := hit f cf af uf s r hfs
    obtain ⟨v, hvt, hvr⟩ := hit g cg ag ug t r hgt
    have hb : b r + q * a r = 0 := by rw [← hqr]; exact (hfr q).1
    have hd : d r + v * c r = 0 := by rw [← hvr]; exact (hgr v).1
    have ha : a r ≠ 0 := by
      intro h
      apply hfs.not_ge
      apply (hfr s).2
      change b r + s * a r = 0
      simpa only [h, mul_zero, add_zero] using hb
    have hc : c r ≠ 0 := by
      intro h
      apply hgt.not_ge
      apply (hgr t).2
      change d r + t * c r = 0
      simpa only [h, mul_zero, add_zero] using hd
    have hne : z - q - v ≠ 0 := by linarith only [hst, hqs, hvt]
    apply mul_ne_zero (mul_ne_zero hne ha) hc
    linear_combination hroot - c r * hb - a r * hd
  · intro hroot
    obtain ⟨l, hl⟩ := uf (g z)
    obtain ⟨v, hv⟩ := ug (f 0)
    let L := min 0 l
    let R := max 0 (z - v)
    have hL : L ≤ 0 := min_le_left _ _
    have hR : 0 ≤ R := le_max_left _ _
    have hLl : L ≤ l := min_le_right _ _
    have hRv : z - R ≤ v := by
      have hh : z - v ≤ R := le_max_right _ _
      linarith
    have hLz : z ≤ z - L := by linarith
    have hlo : g (z - L) ≤ f L := (ag hLz).trans (hl.trans (af hLl))
    have hhi : f R ≤ g (z - R) := (af hR).trans (hv.trans (ag hRv))
    let k (s : ℝ) := g (z - s) - f s
    have hk : Continuous k := (cg.comp (continuous_const.sub continuous_id)).sub cf
    have hi : (0 : ℝ) ∈ Set.Icc (k L) (k R) := ⟨sub_nonpos.mpr hlo, sub_nonneg.mpr hhi⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (hL.trans hR) hk.continuousOn hi
    have he : g (z - s) = f s := sub_eq_zero.mp hs
    have hb : b (f s) + s * a (f s) = 0 := (hfr s).1
    have hd : d (f s) + (z - s) * c (f s) = 0 := by
      rw [← he]
      exact (hgr (z - s)).1
    have hle : f s ≤ 0 := hroot (f s) (by
      linear_combination c (f s) * hb + a (f s) * hd)
    refine ⟨s, z - s, by ring, ?_, ?_⟩
    · simpa only [zero_smul, add_zero] using (hf s 0).2 hle
    · simpa only [zero_smul, add_zero] using (hg (z - s) 0).2 (he.trans_le hle)
```
