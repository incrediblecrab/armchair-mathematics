import Mathlib

namespace Problem

open ContDiff Set MeasureTheory

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cinf : ContDiff ℝ ∞ u₀
  solenoidal : ∀ x, divR u₀ x = 0
  rapid_decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure EulerGlobalSol
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    AdmissibleInit u₀ → ∃ v p, EulerGlobalSol u₀ v p


namespace EulerPatch

open ContDiff Set MeasureTheory Filter
open scoped Topology

abbrev X := EuclideanSpace ℝ (Fin 3)

def horizon (n : ℕ) : Set ℝ := Ici 0 ∩ Iio ((n : ℝ) + 1)

theorem covered {t : ℝ} (ht : 0 ≤ t) : t ∈ horizon ⌈t⌉₊ := by
  refine ⟨ht, ?_⟩
  change t < (⌈t⌉₊ : ℝ) + 1
  linarith [Nat.le_ceil t]

theorem horizon_germ {n : ℕ} {t : ℝ} (ht : t ∈ horizon n) :
    horizon n =ᶠ[𝓝 t] Ici 0 := by
  filter_upwards [Iio_mem_nhds ht.2] with s hs
  apply propext
  exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩

theorem strip_germ {n : ℕ} {z : X × ℝ} (ht : z.2 ∈ horizon n) :
    ((univ : Set X) ×ˢ horizon n) =ᶠ[𝓝 z] ((univ : Set X) ×ˢ Ici 0) := by
  have h : {w : X × ℝ | w.2 < (n : ℝ) + 1} ∈ 𝓝 z :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds ht.2
  filter_upwards [h] with w hw
  apply propext
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hw⟩⟩

structure OnHorizon (u₀ : X → X) (n : ℕ) (E : ℝ)
    (v : X → ℝ → X) (p : X → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ∈ horizon n,
    derivWithin (v x ·) (horizon n) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ∈ horizon n, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ horizon n)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ horizon n)
  square_integrable : ∀ t ∈ horizon n, MemLp (‖v · t‖) 2
  bounded_energy : ∀ t ∈ horizon n, (∫ x : X, ‖v x t‖ ^ 2) < E

def CompatibleFamily (u₀ : X → X) : Prop :=
  ∃ (E : ℝ) (v : ℕ → X → ℝ → X) (p : ℕ → X → ℝ → ℝ),
    (∀ n, OnHorizon u₀ n E (v n) (p n)) ∧
    ∀ (i j : ℕ) (t : ℝ), t ∈ horizon i → t ∈ horizon j → ∀ x : X,
      v i x t = v j x t ∧ p i x t = p j x t

theorem smooth_glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → ℝ → F) (fs : ℕ → X → ℝ → F)
    (hs : ∀ n, ContDiffOn ℝ ∞ (↿(fs n)) ((univ : Set X) ×ˢ horizon n))
    (ha : ∀ n t, t ∈ horizon n → ∀ x, f x t = fs n x t) :
    ContDiffOn ℝ ∞ (↿f) ((univ : Set X) ×ˢ Ici 0) := by
  intro z hz
  let n : ℕ := ⌈z.2⌉₊
  have ht : z.2 ∈ horizon n := covered hz.2
  have h : ContDiffOn ℝ ∞ (↿f) ((univ : Set X) ×ˢ horizon n) :=
    (hs n).congr (fun w hw => ha n w.2 hw.2 w.1)
  exact (h z ⟨hz.1, ht⟩).congr_set (strip_germ ht)

theorem global_iff_compatible (u₀ : X → X) :
    (∃ v p, EulerGlobalSol u₀ v p) ↔ CompatibleFamily u₀ := by
  constructor
  · rintro ⟨v, p, g⟩
    obtain ⟨E, hE⟩ := g.bounded_energy
    refine ⟨E, fun _ => v, fun _ => p, ?_, ?_⟩
    · intro n
      refine ⟨?_, ?_, g.init, ?_, ?_, ?_, ?_⟩
      · intro x t ht
        rw [derivWithin_congr_set (horizon_germ ht)]
        exact g.equation x t ht.1
      · exact fun x t ht => g.incompressible x t ht.1
      · exact g.v_smooth.mono (fun z hz => ⟨hz.1, hz.2.1⟩)
      · exact g.p_smooth.mono (fun z hz => ⟨hz.1, hz.2.1⟩)
      · exact fun t ht => g.square_integrable t ht.1
      · exact fun t ht => hE t ht.1
    · exact fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  · rintro ⟨E, vs, ps, h, compat⟩
    let v : X → ℝ → X := fun x t => vs ⌈t⌉₊ x t
    let p : X → ℝ → ℝ := fun x t => ps ⌈t⌉₊ x t
    have ha (n : ℕ) {t : ℝ} (ht : t ∈ horizon n) (x : X) :
        v x t = vs n x t ∧ p x t = ps n x t :=
      compat ⌈t⌉₊ n t (covered ht.1) ht x
    refine ⟨v, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t ht
      let n : ℕ := ⌈t⌉₊
      have ht' : t ∈ horizon n := covered ht
      have hd : derivWithin (v x ·) (Ici 0) t =
          derivWithin (vs n x ·) (horizon n) t := by
        calc
          _ = derivWithin (v x ·) (horizon n) t :=
            (derivWithin_congr_set (horizon_germ ht')).symm
          _ = _ := derivWithin_congr (fun s hs => (ha n hs x).1) (ha n ht' x).1
      rw [hd]
      exact (h n).equation x t ht'
    · exact fun x t ht => (h ⌈t⌉₊).incompressible x t (covered ht)
    · exact fun x => (h ⌈(0 : ℝ)⌉₊).init x
    · exact smooth_glue v vs (fun n => (h n).v_smooth)
        (fun n _ ht x => (ha n ht x).1)
    · exact smooth_glue p ps (fun n => (h n).p_smooth)
        (fun n _ ht x => (ha n ht x).2)
    · exact fun t ht => (h ⌈t⌉₊).square_integrable t (covered ht)
    · exact ⟨E, fun t ht => (h ⌈t⌉₊).bounded_energy t (covered ht)⟩

end EulerPatch



end Problem
