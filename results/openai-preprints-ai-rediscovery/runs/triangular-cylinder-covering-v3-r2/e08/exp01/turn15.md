```lean
open Set MeasureTheory
open scoped ENNReal

namespace Shift13Labels
noncomputable section

abbrev Z2 := Fin 2 → ℤ
abbrev Z3 := Fin 3 → ℤ
abbrev stdBasis := Pi.basisFun ℝ (Fin 2)
abbrev Lattice := ↥(Submodule.span ℤ (range ⇑stdBasis))

def embed (g : Z2) : Lattice :=
  ⟨∑ j, (-g j) • stdBasis j, Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))⟩

theorem embed_coord (g : Z2) (j : Fin 2) : (embed g : VoxelPlane) j = -(g j : ℝ) := by
  fin_cases j <;> simp [embed, Fin.sum_univ_two, Pi.basisFun_apply, Pi.single_apply]

theorem embed_injective : Function.Injective embed := by
  intro g h he
  funext j
  have hj := congrArg (fun t : Lattice => (t : VoxelPlane) j) he
  simp only [embed_coord, neg_inj] at hj
  exact_mod_cast hj

def count (B : Set VoxelPlane) (a y : VoxelPlane) : ℝ≥0∞ :=
  ∑' g : Lattice, B.indicator (fun _ => (1 : ℝ≥0∞)) ((-g +ᵥ y) + a)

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
  exact (T.image embed).sum_le_tsum (fun _ _ => zero_le _) ENNReal.summable

def label (i : Fin 3) (d x : Z3) : Z2 :=
  fun j => x (i.succAbove j) - x i * d (i.succAbove j)

def drift (i : Fin 3) (d : Z3) (t : ℝ) : VoxelPlane :=
  fun j => -t * (d (i.succAbove j) : ℝ)

def transverse (i : Fin 3) (d : Z3) (x : Fin 3 → ℝ) : VoxelPlane :=
  fun j => x (i.succAbove j) - x i * (d (i.succAbove j) : ℝ)

theorem transverse_shift (i : Fin 3) (d x : Z3) (ω : Fin 3 → ℝ) :
    transverse i d (fun j => (x j : ℝ) + ω j) =
      fun j => (label i d x j : ℝ) + ω (i.succAbove j) + drift i d (ω i) j := by
  funext j
  simp [transverse, label, drift]
  ring

-- The finite cut need only test lines hitting a sample site, even when a Borel
-- base contains infinitely many other lines of an exceptional shifted lattice.
theorem transfer_cut {X : Type*} [Fintype X] (m D : ℕ) (site : X → Z3)
    (i : Fin m → Fin 3) (d : Fin m → Z3) (rate : Fin m → ℕ)
    (cut : ∀ T : Fin m → Finset Z2,
      (∀ x, ∃ l, label (i l) (d l) (site x) ∈ T l) →
      D ≤ ∑ l, rate l * (T l).card)
    (B : Fin m → Set VoxelPlane) (ω : Fin 3 → ℝ)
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
    _ ≤ _ := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (ht l) (zero_le _)

end
end Shift13Labels
```
