```lean
open MeasureTheory Set
open scoped ENNReal

namespace ProductGrid

noncomputable def spend {Ω E L : Type*} [Fintype L]
    (B : Set E) (obs : L → Ω → E) (w : L → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑ l, (obs l ⁻¹' B).indicator (fun _ => w l) ω

theorem measurable_spend {Ω E L : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype L] {B : Set E} (hB : MeasurableSet B) (obs : L → Ω → E)
    (ho : ∀ l, Measurable (obs l)) (w : L → ℝ≥0∞) :
    Measurable (spend B obs w) := by
  unfold spend
  fun_prop (disch := exact hB.preimage (ho _))

theorem spend_as {Ω E L : Type*} [Fintype L]
    (B : Set E) (obs : L → Ω → E) (w : L → ℝ≥0∞) (ω : Ω) :
    spend B obs w ω = ∑ l, ((fun i => obs i ω) ⁻¹' B).indicator w l := by
  classical
  unfold spend
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : obs l ω ∈ B <;> simp [Set.indicator, Set.mem_preimage, h]

theorem integral_spend_le {Ω E L : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype L] (μ : Measure Ω) (ν : Measure E)
    (B : Set E) (hB : MeasurableSet B) (R : L → Set E)
    (hR : ∀ l, MeasurableSet (R l)) (hd : Pairwise (fun i j => Disjoint (R i) (R j)))
    (obs : L → Ω → E) (ho : ∀ l, Measurable (obs l)) (w : L → ℝ≥0∞)
    (hlaw : ∀ l, w l • μ.map (obs l) = ν.restrict (R l)) :
    (∫⁻ ω, spend B obs w ω ∂μ) ≤ ν B := by
  classical
  let D := fun l => B ∩ R l
  have he (l : L) : (∫⁻ ω, (obs l ⁻¹' B).indicator (fun _ => w l) ω ∂μ) = ν (D l) := by
    rw [lintegral_indicator (hB.preimage (ho l)), lintegral_const, Measure.restrict_apply_univ]
    change w l * μ (obs l ⁻¹' B) = ν (B ∩ R l)
    rw [← Measure.map_apply (ho l) hB, ← Measure.restrict_apply hB, ← hlaw l]
    rfl
  have hd' : ((Finset.univ : Finset L) : Set L).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (hd hij).mono inter_subset_right inter_subset_right
  calc
    _ = ∑ l, ν (D l) := by
      unfold spend
      rw [lintegral_finsetSum _ (fun l _ => measurable_const.indicator (hB.preimage (ho l)))]
      simp only [he]
    _ = ν (⋃ l ∈ (Finset.univ : Finset L), D l) :=
      (measure_biUnion_finset hd' (fun l _ => hB.inter (hR l))).symm
    _ ≤ _ := measure_mono (by
      simp only [iUnion_subset_iff]
      intro l _
      exact inter_subset_left)

structure Axis (I : Type*) where
  cell : I → Set ℝ
  meas : ∀ i, MeasurableSet (cell i)
  sep : Pairwise (fun i j => Disjoint (cell i) (cell j))
  pos : ∀ i, volume (cell i) ≠ 0
  fin : ∀ i, volume (cell i) ≠ ⊤

variable {I J K Ω : Type*} [Fintype I] [Fintype J] [Fintype K]

noncomputable def Axis.marginal (G : Axis I) (i : I) : Measure ℝ :=
  (volume (G.cell i))⁻¹ • volume.restrict (G.cell i)

instance (G : Axis I) (i : I) : IsProbabilityMeasure (G.marginal i) := by
  constructor
  simp [Axis.marginal, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (G.pos i) (G.fin i)]

theorem Axis.cancel (G : Axis I) (i : I) :
    volume (G.cell i) • G.marginal i = volume.restrict (G.cell i) := by
  simp [Axis.marginal, smul_smul, ENNReal.mul_inv_cancel (G.pos i) (G.fin i)]

noncomputable def Axis.samples (G : Axis I) := Measure.pi G.marginal

instance (G : Axis I) : IsProbabilityMeasure G.samples := by
  unfold Axis.samples
  infer_instance

theorem Axis.evalLaw (G : Axis I) (i : I) :
    MeasurePreserving (Function.eval i) G.samples (G.marginal i) :=
  measurePreserving_eval _ _

theorem Axis.support_of [MeasurableSpace Ω] (G : Axis I)
    {μ : Measure Ω} {F : Ω → I → ℝ} (hF : MeasurePreserving F μ G.samples) :
    ∀ᵐ ω ∂μ, ∀ i, F ω i ∈ G.cell i := by
  apply ae_all_iff.mpr
  intro i
  have he : MeasurePreserving (fun ω => F ω i) μ (G.marginal i) := (G.evalLaw i).comp hF
  rw [ae_iff]
  change μ ((fun ω => F ω i) ⁻¹' (G.cell i)ᶜ) = 0
  rw [he.measure_preimage (G.meas i).compl.nullMeasurableSet]
  simp [Axis.marginal, smul_apply, smul_eq_mul, Measure.restrict_apply (G.meas i).compl]

noncomputable def weight (G : Axis I) (H : Axis J) (p : I × J) : ℝ≥0∞ :=
  volume (G.cell p.1) * volume (H.cell p.2)

theorem pair_spend_le [MeasurableSpace Ω] (G : Axis I) (H : Axis J)
    (μ : Measure Ω) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (obs : I × J → Ω → ℝ × ℝ)
    (hp : ∀ p : I × J, MeasurePreserving (obs p) μ
      ((G.marginal p.1).prod (H.marginal p.2))) :
    (∫⁻ ω, spend B obs (weight G H) ω ∂μ) ≤ volume B := by
  refine integral_spend_le μ volume B hB (fun p : I × J => G.cell p.1 ×ˢ H.cell p.2)
    (fun p => (G.meas p.1).prod (H.meas p.2)) ?_ obs (fun p => (hp p).measurable)
    (weight G H) ?_
  · intro p q hpq
    by_cases h : p.1 = q.1
    · exact Set.disjoint_prod.mpr (Or.inr (H.sep (fun he => hpq (Prod.ext h he))))
    · exact Set.disjoint_prod.mpr (Or.inl (G.sep h))
  · intro p
    calc
      weight G H p • μ.map (obs p) =
          volume (G.cell p.1) • (volume (H.cell p.2) •
            (G.marginal p.1).prod (H.marginal p.2)) := by
              rw [weight, (hp p).map_eq, smul_smul]
      _ = volume (G.cell p.1) • (G.marginal p.1).prod (volume.restrict (H.cell p.2)) := by
            rw [← Measure.prod_smul_right, H.cancel]
      _ = (volume.restrict (G.cell p.1)).prod (volume.restrict (H.cell p.2)) := by
            rw [← Measure.prod_smul_left, G.cancel]
      _ = volume.restrict (G.cell p.1 ×ˢ H.cell p.2) := Measure.prod_restrict _ _

noncomputable def price {L : Type*} [Fintype L] (w : L → ℝ≥0∞) (A : Set L) :=
  ∑ p, A.indicator w p

theorem compress (G : Axis I) (H : Axis J) (V : Axis K)
    (T : Set (I × J × K)) (D : ℝ≥0∞)
    (cut : ∀ (A : Set (I × J)) (B : Set (I × K)) (C : Set (J × K)),
      (∀ i j k, (i,j,k) ∈ T → (i,j) ∈ A ∨ (i,k) ∈ B ∨ (j,k) ∈ C) →
      D ≤ price (weight G H) A + price (weight G V) B + price (weight H V) C)
    (A B C : Set (ℝ × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C)
    (cover : ∀ i j k, (i,j,k) ∈ T → ∀ x ∈ G.cell i, ∀ y ∈ H.cell j,
      ∀ z ∈ V.cell k, (x,y) ∈ A ∨ (x,z) ∈ B ∨ (y,z) ∈ C) :
    D ≤ volume A + volume B + volume C := by
  let S := (I → ℝ) × (J → ℝ) × (K → ℝ)
  let μ : Measure S := G.samples.prod (H.samples.prod V.samples)
  have ex : MeasurePreserving (fun ω : S => ω.1) μ G.samples := measurePreserving_fst
  have eyz : MeasurePreserving (fun ω : S => ω.2) μ (H.samples.prod V.samples) :=
    measurePreserving_snd
  have ey : MeasurePreserving (fun ω : S => ω.2.1) μ H.samples := measurePreserving_fst.comp eyz
  have ez : MeasurePreserving (fun ω : S => ω.2.2) μ V.samples := measurePreserving_snd.comp eyz
  let xy (p : I × J) (ω : S) := (ω.1 p.1, ω.2.1 p.2)
  let xz (p : I × K) (ω : S) := (ω.1 p.1, ω.2.2 p.2)
  let yz (p : J × K) (ω : S) := (ω.2.1 p.1, ω.2.2 p.2)
  have hxy (p : I × J) : MeasurePreserving (xy p) μ ((G.marginal p.1).prod (H.marginal p.2)) :=
    (G.evalLaw p.1).prod ((H.evalLaw p.2).comp measurePreserving_fst)
  have hxz (p : I × K) : MeasurePreserving (xz p) μ ((G.marginal p.1).prod (V.marginal p.2)) :=
    (G.evalLaw p.1).prod ((V.evalLaw p.2).comp measurePreserving_snd)
  have hyz (p : J × K) : MeasurePreserving (yz p) μ ((H.marginal p.1).prod (V.marginal p.2)) :=
    ((H.evalLaw p.1).prod (V.evalLaw p.2)).comp eyz
  let f := spend A xy (weight G H)
  let g := spend B xz (weight G V)
  let h := spend C yz (weight H V)
  have hf : Measurable f := measurable_spend hA _ (fun p => (hxy p).measurable) _
  have hg : Measurable g := measurable_spend hB _ (fun p => (hxz p).measurable) _
  have hbound : ∀ᵐ ω ∂μ, D ≤ f ω + g ω + h ω := by
    filter_upwards [G.support_of ex, H.support_of ey, V.support_of ez] with ω hu hv hw
    simpa only [f,g,h,spend_as,price] using
      cut ((fun p => xy p ω) ⁻¹' A) ((fun p => xz p ω) ⁻¹' B) ((fun p => yz p ω) ⁻¹' C)
        (fun i j k ht => cover i j k ht _ (hu i) _ (hv j) _ (hw k))
  calc
    D = ∫⁻ _ : S, D ∂μ := by simp [μ]
    _ ≤ ∫⁻ ω, f ω + g ω + h ω ∂μ := lintegral_mono_ae hbound
    _ = (∫⁻ ω, f ω ∂μ) + (∫⁻ ω, g ω ∂μ) + ∫⁻ ω, h ω ∂μ := by
      rw [lintegral_add_left (μ := μ) (f := fun ω => f ω + g ω) (hf.add hg) h,
        lintegral_add_left (μ := μ) hf g]
    _ ≤ _ := add_le_add (add_le_add (pair_spend_le G H μ A hA xy hxy)
      (pair_spend_le G V μ B hB xz hxz)) (pair_spend_le H V μ C hC yz hyz)

theorem realize_pairs (G : Axis I) (H : Axis J) (A : Set (I × J)) :
    ∃ B : Set (ℝ × ℝ), MeasurableSet B ∧ volume B ≤ price (weight G H) A ∧
      ∀ i j, (i,j) ∈ A → G.cell i ×ˢ H.cell j ⊆ B := by
  classical
  let R (p : I × J) : Set (ℝ × ℝ) :=
    if p ∈ A then G.cell p.1 ×ˢ H.cell p.2 else ∅
  refine ⟨⋃ p, R p, MeasurableSet.iUnion (fun p => ?_), ?_, ?_⟩
  · by_cases hp : p ∈ A <;> simp [R, hp, (G.meas p.1).prod (H.meas p.2)]
  · calc
      volume (⋃ p, R p) ≤ ∑ p, volume (R p) := measure_iUnion_fintype_le volume R
      _ = price (weight G H) A := by
        unfold price
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p ∈ A
        · simp only [R, if_pos hp, indicator_of_mem hp, weight, Measure.volume_eq_prod ℝ ℝ,
            Measure.prod_prod]
        · simp [R, hp]
  · intro i j hp
    have hs : R (i,j) ⊆ ⋃ p, R p := subset_iUnion R (i,j)
    simpa [R, hp] using hs

theorem compression_exact (G : Axis I) (H : Axis J) (V : Axis K)
    (T : Set (I × J × K)) (D : ℝ≥0∞) :
    (∀ (A : Set (I × J)) (B : Set (I × K)) (C : Set (J × K)),
      (∀ i j k, (i,j,k) ∈ T → (i,j) ∈ A ∨ (i,k) ∈ B ∨ (j,k) ∈ C) →
      D ≤ price (weight G H) A + price (weight G V) B + price (weight H V) C) ↔
    (∀ (A B C : Set (ℝ × ℝ)), MeasurableSet A → MeasurableSet B → MeasurableSet C →
      (∀ i j k, (i,j,k) ∈ T → ∀ x ∈ G.cell i, ∀ y ∈ H.cell j, ∀ z ∈ V.cell k,
        (x,y) ∈ A ∨ (x,z) ∈ B ∨ (y,z) ∈ C) → D ≤ volume A + volume B + volume C) := by
  constructor
  · exact compress G H V T D
  · intro borel A B C cover
    obtain ⟨a, ma, va, sa⟩ := realize_pairs G H A
    obtain ⟨b, mb, vb, sb⟩ := realize_pairs G V B
    obtain ⟨c, mc, vc, sc⟩ := realize_pairs H V C
    refine le_trans (borel a b c ma mb mc ?_) (add_le_add (add_le_add va vb) vc)
    intro i j k ht x hx y hy z hz
    rcases cover i j k ht with h | h | h
    · exact Or.inl (sa i j h ⟨hx,hy⟩)
    · exact Or.inr (Or.inl (sb i k h ⟨hx,hz⟩))
    · exact Or.inr (Or.inr (sc j k h ⟨hy,hz⟩))

end ProductGrid
```
