```lean
open scoped ENNReal

private theorem sweep_absorb_line {S T U : Set ℝ} {d : ℝ}
    (hS : IsCompact S) (hd : 0 ≤ d)
    (hg : ∀ x ∈ S, ∀ t ∈ Icc 0 d, x + t ∈ T)
    (hloss : volume (T \ U) ≤ ENNReal.ofReal d) :
    volume S ≤ volume U := by
  classical
  rcases S.eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨v, hv, hm⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
  have hmax (x : ℝ) (hx : x ∈ S) : x ≤ v := by
    first
    | exact hm hx
    | exact hm x hx
    | exact (isMaxOn_iff.mp hm) x hx
  have hdis : Disjoint S (Ioc v (v+d)) :=
    Set.disjoint_left.mpr fun x hx hx' => (not_lt_of_ge (hmax x hx)) hx'.1
  have hsub : S ∪ Ioc v (v+d) ⊆ T := by
    intro x hx
    rcases hx with hx | hx
    · simpa using hg x hx 0 ⟨le_rfl, hd⟩
    · obtain ⟨hx₁, hx₂⟩ := hx
      simpa using hg v hv (x-v) ⟨by linarith, by linarith⟩
  have h₁ : volume S + ENNReal.ofReal d ≤ volume T := by
    simpa [measure_union hdis measurableSet_Ioc, Real.volume_Ioc] using
      (measure_mono (μ := volume) hsub)
  have hsub' : T ⊆ U ∪ (T \ U) := by
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  have H : volume S + ENNReal.ofReal d ≤ volume U + ENNReal.ofReal d :=
    h₁.trans ((measure_mono hsub').trans
      ((measure_union_le U (T \ U)).trans (add_le_add (le_refl (volume U)) hloss)))
  first
  | exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp H
  | exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top H
  | have ht := tsub_le_tsub_right H (ENNReal.ofReal d)
    simpa [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top] using ht
  | by_cases hu : volume U = ⊤
    · simp [hu]
    · have hf : volume U + ENNReal.ofReal d ≠ ⊤ := by simp [hu]
      have hf' : volume S + ENNReal.ofReal d ≠ ⊤ :=
        (lt_of_le_of_lt H (lt_top_iff_ne_top.mpr hf)).ne
      have hs : volume S ≠ ⊤ := fun he => hf' (by simp [he])
      have h := ENNReal.toReal_mono hf H
      rw [ENNReal.toReal_add hs ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hu ENNReal.ofReal_ne_top] at h
      exact (ENNReal.toReal_le_toReal hs hu).mp (by linarith)

private theorem sweep_compact_column {S : Set (ℝ × ℝ)} (hs : IsCompact S) (x : ℝ) :
    IsCompact (Prod.mk x ⁻¹' S) := by
  have hc : IsClosed {z : ℝ × ℝ | z.1 = x} := isClosed_eq continuous_fst continuous_const
  have he : Prod.snd '' (S ∩ {z : ℝ × ℝ | z.1 = x}) = Prod.mk x ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨⟨u,v⟩, ⟨hu, hux⟩, rfl⟩
      change u = x at hux
      subst u
      exact hu
    · intro hy
      exact ⟨(x,y), ⟨hy,rfl⟩,rfl⟩
  rw [← he]
  exact (hs.inter_right hc).image continuous_snd

/-- After discarding abscissae of total length at most `a`, and at most
`b` length from every remaining column, the repair set has at least the
area of the `(1-a-b)`-homothet of the section. The two unit chords need
not intersect. -/
theorem coordinate_sweep_borel_residual
    {K R : Set (ℝ × ℝ)} (hK : IsCompact K) (hc : Convex ℝ K)
    (p q : ℝ × ℝ) (hp : p ∈ K) (hp' : (p.1+1,p.2) ∈ K)
    (hq : q ∈ K) (hq' : (q.1,q.2+1) ∈ K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (A : Set ℝ) (hA : MeasurableSet A) (hsize : volume A ≤ ENNReal.ofReal a)
    (hR : MeasurableSet R)
    (hcut : ∀ x ∉ A, volume ((Prod.mk x ⁻¹' K) \ (Prod.mk x ⁻¹' R)) ≤
      ENNReal.ofReal b) :
    (volume.prod volume) ((fun z : ℝ × ℝ => (1-a-b) • z + a • p + b • q) '' K) ≤
      (volume.prod volume) R := by
  classical
  let v (z : ℝ × ℝ) := (1-a-b) • z + a • p + b • q
  let S := v '' K
  let G (e : (ℝ × ℝ) × ℝ) : ℝ × ℝ := ((v e.1).1 + e.2, (v e.1).2)
  let L := G '' (K ×ˢ Icc 0 a)
  let U := L ∩ {z : ℝ × ℝ | z.1 ∉ A}
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  have hS : IsCompact S := hK.image (by dsimp [v]; fun_prop)
  have hL : IsCompact L := (hK.prod isCompact_Icc).image (by dsimp [G,v]; fun_prop)
  have hU : MeasurableSet U := hL.measurableSet.inter (hA.compl.preimage measurable_fst)
  have fit (z : ℝ × ℝ) (hz : z ∈ K) (t u : ℝ) (ht : t ∈ Icc 0 a)
      (hu : u ∈ Icc 0 b) : ((v z).1+t,(v z).2+u) ∈ K := by
    let w : Fin 5 → ℝ := ![1-a-b, a-t, t, b-u, u]
    let k : Fin 5 → ℝ × ℝ := ![z, p, (p.1+1,p.2), q, (q.1,q.2+1)]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> norm_num [w] <;> linarith [ht.1,ht.2,hu.1,hu.2]
    have hsum : ∑ i, w i = 1 := by simp [w,Fin.sum_univ_succ]; ring
    have hk : ∀ i ∈ (Finset.univ : Finset (Fin 5)), k i ∈ K := by
      intro i _
      fin_cases i <;> simp [k,hz,hp,hp',hq,hq']
    have H : (∑ i, w i • k i) ∈ K := hc.sum_mem hw hsum hk
    have he : (∑ i, w i • k i) = ((v z).1+t,(v z).2+u) := by
      apply Prod.ext <;> norm_num [w,k,v,Fin.sum_univ_succ,smul_eq_mul] <;> ring
    rwa [he] at H
  have horiz (z : ℝ × ℝ) (hz : z ∈ S) (t : ℝ) (ht : t ∈ Icc 0 a) :
      (z.1+t,z.2) ∈ L := by
    obtain ⟨k,hk,rfl⟩ := hz
    exact ⟨(k,t), ⟨hk,ht⟩, rfl⟩
  have vert (z : ℝ × ℝ) (hz : z ∈ L) (u : ℝ) (hu : u ∈ Icc 0 b) :
      (z.1,z.2+u) ∈ K := by
    obtain ⟨⟨k,t⟩, ⟨hk,ht⟩, rfl⟩ := hz
    exact fit k hk t u ht hu
  have row {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) :
      μ W = ∫⁻ y : ℝ, volume ((fun x : ℝ => (x,y)) ⁻¹' W) := by
    first
    | exact Measure.prod_apply_symm hW
    | have hswap : MeasurePreserving Prod.swap μ μ := by
        dsimp [μ]
        first
        | exact Measure.measurePreserving_swap
        | exact Measure.measurePreserving_swap _ _
        | exact measurePreserving_swap
        | exact measurePreserving_swap _ _
      calc
        μ W = μ (Prod.swap ⁻¹' W) := (hswap.measure_preimage hW.nullMeasurableSet).symm
        _ = _ := Measure.prod_apply (hW.preimage hswap.measurable)
  have hSU : μ S ≤ μ U := by
    rw [row hS.measurableSet, row hU]
    apply lintegral_mono
    intro y
    have hswap : IsCompact (Prod.swap ⁻¹' S) := by
      have he : Prod.swap ⁻¹' S = Prod.swap '' S := by
        ext z
        constructor
        · intro hz
          exact ⟨z.swap,hz,rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact hw
      rw [he]
      exact hS.image (by fun_prop)
    apply sweep_absorb_line (T := (fun x : ℝ => (x,y)) ⁻¹' L)
      (sweep_compact_column hswap y) ha
    · intro x hx t ht
      exact horiz (x,y) hx t ht
    · apply le_trans (measure_mono (t := A) ?_) hsize
      intro x hx
      by_contra hn
      exact hx.2 (show (x,y) ∈ U from ⟨hx.1,hn⟩)
  have hUR : μ U ≤ μ R := by
    change (volume.prod volume) U ≤ (volume.prod volume) R
    rw [Measure.prod_apply hU, Measure.prod_apply hR]
    apply lintegral_mono
    intro x
    change volume (Prod.mk x ⁻¹' U) ≤ volume (Prod.mk x ⁻¹' R)
    by_cases hx : x ∈ A
    · have he : Prod.mk x ⁻¹' U = ∅ := by
        ext y
        change ((x,y) ∈ L ∧ x ∉ A) ↔ False
        simp [hx]
      simp [he]
    · have he : Prod.mk x ⁻¹' U = Prod.mk x ⁻¹' L := by
        ext y
        change ((x,y) ∈ L ∧ x ∉ A) ↔ (x,y) ∈ L
        simp [hx]
      rw [he]
      exact sweep_absorb_line (sweep_compact_column hL x) hb
        (fun y hy u hu => vert (x,y) hy u hu) (hcut x hx)
  exact hSU.trans hUR
```
