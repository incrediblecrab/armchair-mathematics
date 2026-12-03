```lean
theorem netGraph_count_fibers {I K : Type*} (A : Finset I) (keys : Finset K)
    (key : I → K) (N : ℕ) (hkey : ∀ i ∈ A, key i ∈ keys)
    (hf : ∀ k ∈ keys, ∀ B : Finset I, B ⊆ A →
      (∀ i ∈ B, key i = k) → B.card ≤ N) :
    A.card ≤ keys.card * N := by
  classical
  let F (k : K) := A.filter (fun i => key i = k)
  have hc : A ⊆ keys.biUnion F := by
    intro i hi
    exact Finset.mem_biUnion.mpr
      ⟨key i, hkey i hi, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  calc
    A.card ≤ (keys.biUnion F).card := Finset.card_le_card hc
    _ ≤ ∑ k ∈ keys, (F k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ keys, N := by
      apply Finset.sum_le_sum
      intro k hk
      apply hf k hk
      · exact Finset.filter_subset _ _
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
    _ = _ := by simp

theorem netGraph_coarse_sites {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {X I : Type*} [PseudoMetricSpace X] (base : S → X)
    (hbase : ∀ u v, dist (base u) (base v) = dist u v)
    (A : Finset I) (site : I → S) (x : X) (h : ℝ) (hh : 0 < h)
    (hball : ∀ i ∈ A, dist (base (site i)) x < 256*h)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, site i ≠ site j → h ≤ dist (site i) (site j)) :
    ∃ U : Finset S, U.card ≤ b^10 ∧ ∀ i ∈ A, site i ∈ U := by
  classical
  let U := A.image site
  refine ⟨U, ?_, fun i hi => Finset.mem_image_of_mem site hi⟩
  by_cases hem : U = ∅
  · simp [hem]
  obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.mpr hem
  have hud (u : S) (hu : u ∈ U) : dist (base u) x < 256*h := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact hball i hi
  apply prism_pack_labels hb id (h/2) (by positivity) 10 o U
  · intro u hu
    change dist u o < _
    rw [← hbase]
    have T := dist_triangle (base u) x (base o)
    rw [dist_comm x (base o)] at T
    linarith only [T, hud u hu, hud o ho]
  · intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    change 2*(h/2) ≤ dist (site i) (site j)
    linarith only [hsep i hi j hj huv]

theorem netGraph_coarse_layer_pack {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {X I : Type*} [PseudoMetricSpace X] (base : S → X)
    (hbase : ∀ u v, dist (base u) (base v) = dist u v)
    (A : Finset I) (u v : I → S) (tag : I → Fin 3) (x : X) (h : ℝ) (hh : 0 < h)
    (hu : ∀ i ∈ A, dist (base (u i)) x < 256*h)
    (hv : ∀ i ∈ A, dist (base (v i)) x < 256*h)
    (hsu : ∀ i ∈ A, ∀ j ∈ A, u i ≠ u j → h ≤ dist (u i) (u j))
    (hsv : ∀ i ∈ A, ∀ j ∈ A, v i ≠ v j → h ≤ dist (v i) (v j))
    (hedge : ∀ a c : S, ∀ t : Fin 3, ∀ B : Finset I, B ⊆ A →
      (∀ i ∈ B, u i = a ∧ v i = c ∧ tag i = t) → B.card ≤ 12) :
    A.card ≤ (b^10*b^10*3)*12 := by
  classical
  obtain ⟨U, hU, hmemU⟩ := netGraph_coarse_sites hb base hbase A u x h hh hu hsu
  obtain ⟨V, hV, hmemV⟩ := netGraph_coarse_sites hb base hbase A v x h hh hv hsv
  let keys := (U ×ˢ V) ×ˢ (Finset.univ : Finset (Fin 3))
  have hk : A.card ≤ keys.card * 12 := by
    apply netGraph_count_fibers A keys (fun i => ((u i, v i), tag i)) 12
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨hmemU i hi, hmemV i hi⟩, Finset.mem_univ _⟩
    · rintro ⟨⟨a,c⟩,t⟩ _ B hB hs
      apply hedge a c t B hB
      intro i hi
      have he := hs i hi
      exact ⟨congrArg (fun z : (S × S) × Fin 3 => z.1.1) he,
        congrArg (fun z : (S × S) × Fin 3 => z.1.2) he,
        congrArg Prod.snd he⟩
  apply hk.trans
  simpa [keys] using Nat.mul_le_mul_right 12
    (Nat.mul_le_mul_right 3 (Nat.mul_le_mul hU hV))

theorem netGraph_coarse_level_count (J : Finset ℕ) (h : ℕ → ℝ) (z r : ℝ)
    (growth : ∀ i j, i+9 ≤ j → 512*h i ≤ h j)
    (hlarge : ∀ i ∈ J, r < 128*h i)
    (hpos : ∀ i ∈ J, 0 < h i)
    (hlo : ∀ i ∈ J, i ≠ 0 → h i < z+r)
    (hhi : ∀ i ∈ J, z-r < 2*h i) :
    J.card ≤ 9 := by
  classical
  by_cases he : J = ∅
  · simp [he]
  let i := J.min' (Finset.nonempty_iff_ne_empty.mpr he)
  have hi : i ∈ J := Finset.min'_mem _ _
  have sub : J ⊆ Finset.Ico i (i+9) := by
    intro j hj
    apply Finset.mem_Ico.mpr
    refine ⟨Finset.min'_le _ _ hj, ?_⟩
    by_contra! h
    have H := hlo j hj (by omega)
    linarith only [H, hhi i hi, hlarge i hi, growth i j h, hpos i hi]
  simpa using Finset.card_le_card sub
```
