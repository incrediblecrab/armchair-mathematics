```lean
/-- Quantitative plank bound for slicing a cylinder cover. If plank `i` uses
a fraction `w i` of a parallel chord `[p i, q i]`, the region missed by all
the open planks has at least the measure of the `(1 - ∑ i, w i)`-scaled body.
Thus this also bounds the area that the transverse cylinders must cover in
a slice; it does not require the planks alone to cover the slice. -/
theorem plank_residual_homothet_measure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E)
    (htrans : ∀ v : E, MeasurePreserving (fun x : E => x + v) μ μ)
    {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    {m : ℕ} (p q : Fin m → E) (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K)
    (w b : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) ≤ 1) :
    let d := fun i => w i • (q i - p i)
    μ ((fun x : E => (1 - ∑ i, w i) • x) '' K) ≤
      μ {z ∈ K | ∀ i, ‖d i‖ ^ 2 / 2 ≤ |inner ℝ (d i) z - b i|} := by
  classical
  intro d
  let τ : ℝ := 1 - ∑ i, w i
  let A : Set E := (fun x : E => τ • x) '' K
  have hA : MeasurableSet A :=
    (hK.image (continuous_const.smul continuous_id)).measurableSet
  let Y (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then q i else p i
  let V (s : Finset (Fin m)) := ∑ i, w i • Y s i
  have hfit (x : E) (hx : x ∈ A) (s : Finset (Fin m)) : x + V s ∈ K := by
    obtain ⟨z, hz, rfl⟩ := hx
    let a : Fin (m + 1) → ℝ := Fin.cons τ w
    let k : Fin (m + 1) → E := Fin.cons z (Y s)
    have ha : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ a j := by
      intro j _
      refine Fin.cases (motive := fun l => 0 ≤ a l) ?_ (fun i => ?_) j
      · simpa [a, τ] using sub_nonneg.mpr hsum
      · simpa [a] using hw i
    have hb : (∑ j, a j) = 1 := by simp [a, τ, Fin.sum_univ_succ]
    have hk : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), k j ∈ K := by
      intro j _
      refine Fin.cases (motive := fun l => k l ∈ K) ?_ (fun i => ?_) j
      · simpa [k] using hz
      · by_cases hi : i ∈ s
        · simpa [k, Y, hi] using hq i
        · simpa [k, Y, hi] using hp i
    have H : (∑ j, a j • k j) ∈ K := by
      first
      | exact hc.sum_mem ha hb hk
      | exact hc.sum_mem Finset.univ ha hb hk
    simpa [a, k, V, Fin.sum_univ_succ] using H
  have vins (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) :
      V (insert i s) = d i + V s := by
    apply sub_eq_iff_eq_add.mp
    change (∑ j, w j • Y (insert i s) j) - (∑ j, w j • Y s j) = d i
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [Y, hi, d, smul_sub]
    · intro j _ hji
      simp [Y, hji]
    · simp
  let F (x : E) (s : Finset (Fin m)) :=
    inner ℝ (V s) x + ‖V s‖ ^ 2 / 2 - ∑ i ∈ s, b i
  let Wins (x : E) (s : Finset (Fin m)) := ∀ t, F x t ≤ F x s
  have exists_win (x : E) : ∃ s, Wins x s := by
    obtain ⟨s, _, hs⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Finset (Fin m))) (F x) Finset.univ_nonempty
    exact ⟨s, fun t => hs t (Finset.mem_univ _)⟩
  have step (x : E) (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) :
      F x (insert i s) = F x s + (inner ℝ (d i) (x + V s) - b i) +
        ‖d i‖ ^ 2 / 2 := by
    simp only [F, vins s i hi, Finset.sum_insert hi, norm_add_sq_real,
      inner_add_left, inner_add_right]
    ring
  have safe (x : E) (s : Finset (Fin m)) (hs : Wins x s) (i : Fin m) :
      ‖d i‖ ^ 2 / 2 ≤ |inner ℝ (d i) (x + V s) - b i| := by
    by_cases hi : i ∈ s
    · let t := s.erase i
      have hn : i ∉ t := by simp [t]
      have he : insert i t = s := Finset.insert_erase hi
      have hv : V s = d i + V t := (congrArg V he.symm).trans (vins t i hn)
      have hh := step x t i hn
      rw [he] at hh
      have hm := hs t
      refine le_trans ?_ (le_abs_self _)
      rw [hv]
      simp only [inner_add_right, real_inner_self_eq_norm_sq] at hh ⊢
      linarith only [hm, hh]
    · have hh := hs (insert i s)
      rw [step x s i hi] at hh
      refine le_trans ?_ (neg_le_abs _)
      linarith only [hh]
  have mono {x y : E} {s t : Finset (Fin m)} (hs : Wins x s) (ht : Wins y t) :
      0 ≤ inner ℝ (V s - V t) (x - y) := by
    have h₁ := hs t
    have h₂ := ht s
    dsimp only [F] at h₁ h₂
    simp only [inner_sub_left, inner_sub_right]
    linarith only [h₁, h₂]
  let J : Finset E := Finset.univ.image V
  let W (v : ↥J) : Set E :=
    {z | z - v.1 ∈ A} ∩
      ⋃ s : {s : Finset (Fin m) // V s = v.1},
        ⋂ t : Finset (Fin m), {z : E | F (z - v.1) t ≤ F (z - v.1) s.1}
  have memW (v : ↥J) (z : E) :
      z ∈ W v ↔ z - v.1 ∈ A ∧ ∃ s, V s = v.1 ∧ Wins (z - v.1) s := by
    constructor
    · intro hz
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hz.2
      exact ⟨hz.1, s.1, s.2, Set.mem_iInter.mp hs⟩
    · rintro ⟨hz, s, hv, hs⟩
      exact ⟨hz, Set.mem_iUnion.mpr ⟨⟨s, hv⟩, Set.mem_iInter.mpr hs⟩⟩
  have meas (v : ↥J) : MeasurableSet (W v) := by
    apply MeasurableSet.inter
    · exact hA.preimage (continuous_id.sub continuous_const).measurable
    · apply MeasurableSet.iUnion
      intro s
      apply MeasurableSet.iInter
      intro t
      apply IsClosed.measurableSet
      apply isClosed_le <;> dsimp only [F] <;> fun_prop
  have disj : Pairwise (fun v v' : ↥J => Disjoint (W v) (W v')) := by
    intro v v' hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_, s, hs, hwin⟩ := (memW v z).mp hz
    obtain ⟨_, t, ht, hwin'⟩ := (memW v' z).mp hz'
    have hm := mono hwin hwin'
    rw [hs, ht] at hm
    have he : (z - v.1) - (z - v'.1) = -(v.1 - v'.1) := by abel
    rw [he, inner_neg_right, real_inner_self_eq_norm_sq] at hm
    have hn : ‖v.1 - v'.1‖ ^ 2 = 0 :=
      le_antisymm (by linarith only [hm]) (sq_nonneg _)
    apply hne
    apply Subtype.ext
    simpa using hn
  have coverA : A ⊆ ⋃ v : ↥J, (fun x : E => x + v.1) ⁻¹' W v := by
    intro x hx
    obtain ⟨s, hs⟩ := exists_win x
    let v : ↥J := ⟨V s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨v, ?_⟩
    change x + v.1 ∈ W v
    apply (memW v _).mpr
    rw [show x + v.1 - v.1 = x by abel]
    exact ⟨hx, s, rfl, hs⟩
  have inside : (⋃ v : ↥J, W v) ⊆
      {z ∈ K | ∀ i, ‖d i‖ ^ 2 / 2 ≤ |inner ℝ (d i) z - b i|} := by
    intro z hz
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hx, s, hs, hwin⟩ := (memW v z).mp hv
    have he : z - v.1 + V s = z := by rw [hs, sub_add_cancel]
    exact ⟨he ▸ hfit _ hx s, fun i => he ▸ safe _ s hwin i⟩
  calc
    μ A ≤ μ (⋃ v : ↥J, (fun x : E => x + v.1) ⁻¹' W v) := measure_mono coverA
    _ ≤ ∑' v : ↥J, μ ((fun x : E => x + v.1) ⁻¹' W v) := measure_iUnion_le _
    _ = ∑' v : ↥J, μ (W v) := by
      apply tsum_congr
      intro v
      rw [← Measure.map_apply (htrans v.1).measurable (meas v), (htrans v.1).map_eq]
    _ = μ (⋃ v : ↥J, W v) := (measure_iUnion disj meas).symm
    _ ≤ _ := measure_mono inside
```
