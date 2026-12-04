```lean
open Set MeasureTheory
open scoped ENNReal

namespace Shift13Measure
noncomputable section

abbrev Z2 := Fin 2 → ℤ
abbrev Z3 := Fin 3 → ℤ
abbrev Cube := Fin 3 → ℝ
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev basis2 := Pi.basisFun ℝ (Fin 2)
abbrev Lattice := ↥(Submodule.span ℤ (range ⇑basis2))
def square := ZSpan.fundamentalDomain basis2
def uniform := (volume : Measure ℝ).restrict (Ico 0 1)
def cubeLaw := Measure.pi (fun _ : Fin 3 => uniform)

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ico]

instance : IsProbabilityMeasure cubeLaw := by
  unfold cubeLaw
  infer_instance

theorem split_law (i : Fin 3) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i)
      cubeLaw (uniform.prod (volume.restrict square)) := by
  have hs : square = Set.pi univ (fun _ : Fin 2 => Ico (0 : ℝ) 1) := by
    ext x
    simp [square, ZSpan.fundamentalDomain, Set.mem_pi]
  have he : (volume : Measure VoxelPlane).restrict square =
      Measure.pi (fun _ : Fin 2 => uniform) := by
    rw [hs]
    exact Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) _
  rw [he]
  exact measurePreserving_piFinSuccAbove (fun _ : Fin 3 => uniform) i

local instance lattice_invariant : VAddInvariantMeasure Lattice VoxelPlane volume := by
  constructor
  intro g S hS
  exact (measurePreserving_add_left (volume : Measure VoxelPlane) (g : VoxelPlane)).measure_preimage
    hS.nullMeasurableSet

def count (B : Set VoxelPlane) (a y : VoxelPlane) : ℝ≥0∞ :=
  ∑' g : Lattice, B.indicator (fun _ => (1 : ℝ≥0∞)) ((-g +ᵥ y) + a)

theorem translated_count (a : VoxelPlane) (B : Set VoxelPlane) (hB : MeasurableSet B) :
    (∫⁻ y in square, count B a y) = volume B := by
  classical
  let T := fun y : VoxelPlane => y + a
  let one : VoxelPlane → ℝ≥0∞ := fun _ => 1
  have ht : MeasurePreserving T volume volume := measurePreserving_add_right volume a
  have he := latticeShift_periodized_count (ZSpan.isAddFundamentalDomain basis2 volume)
    (hB.preimage ht.measurable) (MeasurePreserving.id (volume.restrict square))
  have hind (x : VoxelPlane) : (T ⁻¹' B).indicator one x = B.indicator one (x+a) := by
    by_cases h : x+a ∈ B
    · exact (indicator_of_mem (show x ∈ T ⁻¹' B from h) one).trans (indicator_of_mem h one).symm
    · exact (indicator_of_notMem (show x ∉ T ⁻¹' B from h) one).trans
        (indicator_of_notMem h one).symm
  calc
    _ = volume (T ⁻¹' B) := by
      change (∫⁻ y in square, ∑' g : Lattice, B.indicator one ((-g +ᵥ y) + a)) = _
      change (∫⁻ y in square, ∑' g : Lattice, (T ⁻¹' B).indicator one (-g +ᵥ y)) = _ at he
      simpa only [hind] using he
    _ = volume B := ht.measure_preimage hB.nullMeasurableSet

theorem cube_count (i : Fin 3) (a : ℝ → VoxelPlane) (ha : Measurable a)
    (B : Set VoxelPlane) (hB : MeasurableSet B) :
    (∫⁻ ω, count B (a (ω i)) (fun j => ω (i.succAbove j)) ∂cubeLaw) = volume B := by
  let f (z : ℝ × VoxelPlane) := count B (a z.1) z.2
  have hm : Measurable f := by
    apply Measurable.tsum
    intro g
    apply (measurable_const.indicator hB).comp
    exact ((measurable_const_vadd (-g)).comp measurable_snd).add (ha.comp measurable_fst)
  calc
    _ = ∫⁻ z, f z ∂uniform.prod (volume.restrict square) := (split_law i).lintegral_comp hm
    _ = ∫⁻ _ : ℝ, volume B ∂uniform := by
      rw [lintegral_prod _ hm.aemeasurable]
      exact lintegral_congr fun t => translated_count (a t) B hB
    _ = _ := by simp

theorem physical_count (i : Fin 3) (a : ℝ → VoxelPlane) (ha : Measurable a)
    (J : E2 → Space) (hJ : Isometry J) (M : Matrix (Fin 2) (Fin 2) ℝ) (hd : M.det ≠ 0)
    (B : Set Space) (hB : MeasurableSet B) (hsub : B ⊆ range J) :
    let S := M.toLin' ⁻¹' ((WithLp.toLp 2 : VoxelPlane → E2) ⁻¹' (J ⁻¹' B))
    (∫⁻ ω, count S (a (ω i)) (fun j => ω (i.succAbove j)) ∂cubeLaw) =
      ENNReal.ofReal |M.det⁻¹| * Measure.euclideanHausdorffMeasure 2 B := by
  let p := (WithLp.toLp 2 : VoxelPlane → E2)
  have hp : MeasurePreserving p volume volume := PiLp.volume_preserving_toLp (Fin 2)
  let S := p ⁻¹' (J ⁻¹' B)
  have hm := hB.preimage hJ.continuous.measurable
  have hS : MeasurableSet S := hm.preimage hp.measurable
  refine (cube_count i a ha (M.toLin' ⁻¹' S)
    (hS.preimage M.toLin'.continuous_of_finiteDimensional.measurable)).trans ?_
  rw [← Measure.map_apply M.toLin'.continuous_of_finiteDimensional.measurable hS,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hd, smul_apply, smul_eq_mul]
  congr 1
  calc
    volume S = volume (J ⁻¹' B) := hp.measure_preimage hm.nullMeasurableSet
    _ = Measure.euclideanHausdorffMeasure 2 (J ⁻¹' B) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ = Measure.euclideanHausdorffMeasure 2 (J '' (J ⁻¹' B)) :=
      (hJ.euclideanHausdorffMeasure_image _).symm
    _ = _ := by rw [image_preimage_eq_of_subset hsub]

def embed (g : Z2) : Lattice :=
  ⟨∑ j, (-g j) • basis2 j, Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))⟩

theorem embed_coord (g : Z2) (j : Fin 2) : (embed g : VoxelPlane) j = -(g j : ℝ) := by
  fin_cases j <;> simp [embed, Fin.sum_univ_two, Pi.basisFun_apply]

theorem embed_injective : Function.Injective embed := by
  intro g h he
  funext j
  have hj := congrArg (fun t : Lattice => (t : VoxelPlane) j) he
  simp only [embed_coord, neg_inj] at hj
  exact_mod_cast hj

theorem count_ge_card (T : Finset Z2) (B : Set VoxelPlane) (a y : VoxelPlane)
    (hT : ∀ t ∈ T, (fun j => (t j : ℝ) + y j + a j) ∈ B) :
    (T.card : ℝ≥0∞) ≤ count B a y := by
  classical
  let f (g : Lattice) := B.indicator (fun _ => (1 : ℝ≥0∞)) ((-g +ᵥ y) + a)
  have he (t : Z2) : ((-(embed t) +ᵥ y) + a) = fun j => (t j : ℝ) + y j + a j := by
    funext j
    change -((embed t : VoxelPlane) j) + y j + a j = _
    rw [embed_coord, neg_neg]
  have hsum : ∑ g ∈ T.image embed, f g = (T.card : ℝ≥0∞) := by
    rw [Finset.sum_image (fun _ _ _ _ h => embed_injective h)]
    calc
      _ = ∑ _t ∈ T, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact indicator_of_mem (he t ▸ hT t ht) _
      _ = _ := by simp
  rw [← hsum]
  change ∑ g ∈ T.image embed, f g ≤ ∑' g, f g
  first
  | exact ENNReal.summable.sum_le_tsum _ (fun _ _ => zero_le)
  | exact ENNReal.sum_le_tsum _
  | rw [ENNReal.tsum_eq_iSup_sum]; exact le_iSup _ (T.image embed)
  | exact?

def label (i : Fin 3) (d x : Z3) : Z2 :=
  fun j => x (i.succAbove j) - x i * d (i.succAbove j)

def drift (i : Fin 3) (d : Z3) (t : ℝ) : VoxelPlane :=
  fun j => -t * (d (i.succAbove j) : ℝ)

def transverse (i : Fin 3) (d : Z3) (x : Cube) : VoxelPlane :=
  fun j => x (i.succAbove j) - x i * (d (i.succAbove j) : ℝ)

theorem transverse_shift (i : Fin 3) (d x : Z3) (ω : Cube) :
    transverse i d (fun j => (x j : ℝ) + ω j) =
      fun j => (label i d x j : ℝ) + ω (i.succAbove j) + drift i d (ω i) j := by
  funext j
  simp [transverse, label, drift]
  ring

theorem transfer_cut {X : Type*} [Fintype X] (m D : ℕ) (site : X → Z3)
    (i : Fin m → Fin 3) (d : Fin m → Z3) (rate : Fin m → ℕ)
    (cut : ∀ T : Fin m → Finset Z2,
      (∀ x, ∃ l, label (i l) (d l) (site x) ∈ T l) →
      D ≤ ∑ l, rate l * (T l).card)
    (B : Fin m → Set VoxelPlane) (ω : Cube)
    (cover : ∀ x, ∃ l, transverse (i l) (d l) (fun j => (site x j : ℝ) + ω j) ∈ B l) :
    (D : ℝ≥0∞) ≤ ∑ l, (rate l : ℝ≥0∞) *
      count (B l) (drift (i l) (d l) (ω (i l))) (fun j => ω ((i l).succAbove j)) := by
  classical
  choose pick hp using cover
  let T (l : Fin m) :=
    (Finset.univ.filter (fun x : X => pick x = l)).image (fun x => label (i l) (d l) (site x))
  have hc : ∀ x, ∃ l, label (i l) (d l) (site x) ∈ T l := by
    intro x
    exact ⟨pick x, Finset.mem_image.mpr ⟨x, by simp, rfl⟩⟩
  have ht (l : Fin m) : ((T l).card : ℝ≥0∞) ≤
      count (B l) (drift (i l) (d l) (ω (i l))) (fun j => ω ((i l).succAbove j)) := by
    apply count_ge_card
    intro t h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have hg : pick x = l := (Finset.mem_filter.mp hx).2
    simpa only [hg, transverse_shift] using hp x
  calc
    (D : ℝ≥0∞) ≤ ∑ l, (rate l : ℝ≥0∞) * ((T l).card : ℝ≥0∞) := by exact_mod_cast cut T hc
    _ ≤ _ := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ht l) (by positivity)

def threshold (x y z : ℝ) : ℕ :=
  110 * (12 - (if x < y then 1 else 0) - (if y < z then 1 else 0))

theorem paired_threshold (x y z : ℝ) : 2420 ≤ threshold x y z + threshold z y x := by
  unfold threshold
  split_ifs <;> norm_num <;> linarith

def reverse : Cube ≃ᵐ Cube :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap (0 : Fin 3) 2)

theorem reverse_law : MeasurePreserving reverse cubeLaw cubeLaw :=
  measurePreserving_piCongrLeft (fun _ : Fin 3 => uniform) (Equiv.swap (0 : Fin 3) 2)

theorem reversed_average (price : Cube → ℝ≥0∞) (hm : Measurable price)
    (cut : ∀ᵐ ω ∂cubeLaw, 2420 ≤ price ω + price (reverse ω)) :
    1210 ≤ ∫⁻ ω, price ω ∂cubeLaw := by
  let A := ∫⁻ ω, price ω ∂cubeLaw
  have hh : (2420 : ℝ≥0∞) ≤ A + A := by
    calc
      (2420 : ℝ≥0∞) = ∫⁻ _ : Cube, 2420 ∂cubeLaw := by simp
      _ ≤ ∫⁻ ω, price ω + price (reverse ω) ∂cubeLaw := lintegral_mono_ae cut
      _ = A + A := by rw [lintegral_add_left hm _, reverse_law.lintegral_comp hm]
  change 1210 ≤ A
  by_contra! h
  have hA : A ≠ ⊤ := ne_top_of_lt h
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA,hA⟩) hh
  have hl := (ENNReal.toReal_lt_toReal hA (by norm_num : (1210 : ℝ≥0∞) ≠ ⊤)).mpr h
  rw [ENNReal.toReal_add hA hA] at hr
  norm_num at hr hl
  linarith

end
end Shift13Measure
```
