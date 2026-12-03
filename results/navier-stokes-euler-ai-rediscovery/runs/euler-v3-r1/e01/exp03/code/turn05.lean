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

def VelocityFamily (u₀ : X → X) : Prop :=
  ∃ (E : ℝ) (v : ℕ → X → ℝ → X) (p : ℕ → X → ℝ → ℝ),
    (∀ n, OnHorizon u₀ n E (v n) (p n)) ∧
    ∀ (i j : ℕ) (t : ℝ), t ∈ horizon i → t ∈ horizon j → ∀ x : X,
      v i x t = v j x t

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

theorem normalized_smooth {s : Set ℝ} (p : X → ℝ → ℝ)
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (↿(fun (x : X) (t : ℝ) => p x t - p 0 t)) (univ ×ˢ s) := by
  have hc : ContDiff ℝ ∞ (fun w : X × ℝ => ((0 : X), w.2)) :=
    contDiff_const.prodMk contDiff_snd
  exact hp.sub (hp.comp hc.contDiffOn (fun w hw => ⟨mem_univ _, hw.2⟩))

theorem spatial_diff {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (p : X → ℝ → ℝ)
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ s)) : Differentiable ℝ (p · t) := by
  have hc : ContDiff ℝ ∞ (fun x : X => (x, t)) := contDiff_id.prodMk contDiff_const
  have h : ContDiffOn ℝ ∞ (p · t) univ :=
    hp.comp hc.contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact (contDiffOn_univ.mp h).differentiable (by simp)

theorem normalized_fderiv (p : X → ℝ) (c : ℝ) (x : X) (hp : Differentiable ℝ p) :
    fderiv ℝ (fun y => p y - c) x = fderiv ℝ p x := by
  first
  | exact ((hp x).hasFDerivAt.sub_const c).fderiv
  | have hc : HasFDerivAt (fun _ : X => c) (0 : X →L[ℝ] ℝ) x :=
      hasFDerivAt_const _ _
    simpa only [sub_zero] using ((hp x).hasFDerivAt.sub hc).fderiv
  | have hc : fderiv ℝ (fun _ : X => c) x = 0 := by simp
    simpa only [hc, sub_zero] using (fderiv_sub (hp x) (differentiableAt_const c))

theorem normalized_gradient (p : X → ℝ) (c : ℝ) (x : X) (hp : Differentiable ℝ p) :
    gradient (fun y => p y - c) x = gradient p x := by
  simp only [gradient, normalized_fderiv p c x hp]

theorem normalized_eq {p q : X → ℝ} (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (hg : ∀ x, gradient p x = gradient q x) :
    (fun x => p x - p 0) = (fun x => q x - q 0) := by
  have hd (x : X) : fderiv ℝ (fun y => p y - p 0) x =
      fderiv ℝ (fun y => q y - q 0) x := by
    rw [normalized_fderiv p _ _ hp, normalized_fderiv q _ _ hq]
    simpa [gradient] using congrArg (InnerProductSpace.toDual ℝ X) (hg x)
  exact eq_of_fderiv_eq (hp.sub (differentiable_const _))
    (hq.sub (differentiable_const _)) hd 0 (by simp)

theorem compatible_iff_velocity (u₀ : X → X) :
    CompatibleFamily u₀ ↔ VelocityFamily u₀ := by
  constructor
  · rintro ⟨E, v, p, h, c⟩
    exact ⟨E, v, p, h, fun i j t hi hj x => (c i j t hi hj x).1⟩
  · rintro ⟨E, vs, ps, h, c⟩
    let V : X → ℝ → X := fun x t => vs ⌈t⌉₊ x t
    have hv (i : ℕ) {t : ℝ} (ht : t ∈ horizon i) (x : X) : V x t = vs i x t :=
      c ⌈t⌉₊ i t (covered ht.1) ht x
    have he (i : ℕ) {t : ℝ} (ht : t ∈ horizon i) (x : X) :
        derivWithin (V x ·) (Ici 0) t + fderiv ℝ (V · t) x (V x t) =
          -gradient (ps i · t) x := by
      have hd : derivWithin (V x ·) (Ici 0) t = derivWithin (vs i x ·) (horizon i) t := by
        calc
          _ = derivWithin (V x ·) (horizon i) t :=
            (derivWithin_congr_set (horizon_germ ht)).symm
          _ = _ := derivWithin_congr (fun s hs => hv i hs x) (hv i ht x)
      have hs : (V · t) = (vs i · t) := funext (hv i ht)
      exact (congrArg₂ (· + ·) hd
        (congrArg₂ (fun (f : X → X) (a : X) => fderiv ℝ f x a) hs (hv i ht x))).trans
        ((h i).equation x t ht)
    let qs : ℕ → X → ℝ → ℝ := fun i x t => ps i x t - ps i 0 t
    refine ⟨E, vs, qs, ?_, ?_⟩
    · intro i
      refine ⟨?_, (h i).incompressible, (h i).init, (h i).v_smooth,
        normalized_smooth _ (h i).p_smooth, (h i).square_integrable, (h i).bounded_energy⟩
      intro x t ht
      change _ = -gradient (fun y => ps i y t - ps i 0 t) x
      rw [normalized_gradient (ps i · t) (ps i 0 t) x (spatial_diff ht _ (h i).p_smooth)]
      exact (h i).equation x t ht
    · intro i j t hi hj x
      refine ⟨c i j t hi hj x, ?_⟩
      have hg (y : X) : gradient (ps i · t) y = gradient (ps j · t) y := by
        simpa using (he i hi y).symm.trans (he j hj y)
      exact congrFun (normalized_eq (spatial_diff hi _ (h i).p_smooth)
        (spatial_diff hj _ (h j).p_smooth) hg) x

theorem global_iff_velocity (u₀ : X → X) :
    (∃ v p, EulerGlobalSol u₀ v p) ↔ VelocityFamily u₀ :=
  (global_iff_compatible u₀).trans (compatible_iff_velocity u₀)

theorem P_iff_velocity_families :
    P ↔ ∀ u₀ : X → X, AdmissibleInit u₀ → VelocityFamily u₀ := by
  constructor
  · exact fun h u₀ hu₀ => (global_iff_velocity u₀).mp (h u₀ hu₀)
  · exact fun h u₀ hu₀ => (global_iff_velocity u₀).mpr (h u₀ hu₀)

end EulerPatch



end Problem
