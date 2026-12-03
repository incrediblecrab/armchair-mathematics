import Mathlib

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Problem

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def simplex (d : ℕ) : Set (E d) :=
  convexHull ℝ (insert 0 (range fun i : Fin d => EuclideanSpace.single i (1 : ℝ)))

def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def project {d : ℕ} (u : E d) : E d →L[ℝ] E d :=
  (ℝ ∙ u)ᗮ.starProjection

noncomputable def projectionVolume {d : ℕ} (K : Set (E d)) (u : E d) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1) (project u '' K)).toReal

def projectionBody {d : ℕ} (K : Set (E d)) : Set (E d) :=
  {x | ∀ u : E d, ‖u‖ = 1 → ⟪u, x⟫ ≤ projectionVolume K u}

noncomputable def bodyVolume {d : ℕ} (K : Set (E d)) : ℝ := (volume K).toReal

noncomputable def ratio {d : ℕ} (K : Set (E d)) : ℝ :=
  bodyVolume (projectionBody K) / bodyVolume K ^ (d - 1)

def P : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsConvexBody K → ratio K ≤ ratio (simplex d)


open scoped ENNReal

def verticalSweep {m : ℕ} (K : Set (E m × ℝ)) (t : ℝ) : Set (E m × ℝ) :=
  (fun p : (E m × ℝ) × ℝ => (p.1.1, p.1.2 + p.2)) '' (K ×ˢ Icc 0 t)

theorem mem_verticalSweep {m : ℕ} {K : Set (E m × ℝ)} {t y : ℝ} {x : E m} :
    (x,y) ∈ verticalSweep K t ↔ ∃ z, (x,z) ∈ K ∧ ∃ s ∈ Icc 0 t, z + s = y := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,r⟩, ⟨hab,hr⟩, h⟩
    have e : (a, b+r) = (x,y) := h
    cases e
    exact ⟨b,hab,r,hr,rfl⟩
  · rintro ⟨z,hz,s,hs,rfl⟩
    exact ⟨((x,z),s), ⟨hz,hs⟩, rfl⟩

theorem verticalFiber_Icc {m : ℕ} {K : Set (E m × ℝ)}
    (hk : IsCompact K) (hc : Convex ℝ K) {x : E m} (hx : x ∈ Prod.fst '' K) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.mk x ⁻¹' K = Icc a b := by
  let F := Prod.mk x ⁻¹' K
  have hn : F.Nonempty := by
    obtain ⟨⟨u,y⟩, hy, rfl⟩ := hx
    exact ⟨y,hy⟩
  have hf : IsCompact F := (hk.image continuous_snd).of_isClosed_subset
    (hk.isClosed.preimage (continuous_const.prodMk continuous_id))
    (fun y hy => ⟨(x,y),hy,rfl⟩)
  obtain ⟨a,ha,hmin⟩ := hf.exists_isLeast hn
  obtain ⟨b,hb,hmax⟩ := hf.exists_isGreatest hn
  have cf : Convex ℝ F := by
    intro p hp q hq c d h₁ h₂ h₃
    have h := hc (show (x,p) ∈ K from hp) (show (x,q) ∈ K from hq) h₁ h₂ h₃
    change (c • x + d • x, c • p + d • q) ∈ K at h
    change (x, c • p + d • q) ∈ K
    simpa only [← add_smul, h₃, one_smul] using h
  exact ⟨a,b,hmin hb, Set.Subset.antisymm (fun y hy => ⟨hmin hy,hmax hy⟩)
    (cf.ordConnected.out ha hb)⟩

theorem verticalSweep_fiber {m : ℕ} {K : Set (E m × ℝ)} {x : E m} {a b t : ℝ}
    (ht : 0 ≤ t) (hab : a ≤ b) (hf : Prod.mk x ⁻¹' K = Icc a b) :
    Prod.mk x ⁻¹' verticalSweep K t = Icc a (b+t) := by
  have hz (z : ℝ) : (x,z) ∈ K ↔ a ≤ z ∧ z ≤ b := Set.ext_iff.mp hf z
  ext y
  change (x,y) ∈ verticalSweep K t ↔ a ≤ y ∧ y ≤ b+t
  rw [mem_verticalSweep]
  constructor
  · rintro ⟨z,h,s,⟨hs,hs'⟩,rfl⟩
    obtain ⟨ha,hb⟩ := (hz z).mp h
    exact ⟨by linarith, add_le_add hb hs'⟩
  · rintro ⟨ha,hy⟩
    by_cases h : y ≤ b
    · exact ⟨y,(hz _).mpr ⟨ha,h⟩,0,⟨le_rfl,ht⟩,add_zero _⟩
    · exact ⟨b,(hz _).mpr ⟨hab,le_rfl⟩,y-b,⟨by linarith,by linarith⟩,by ring⟩

theorem volume_verticalSweep {m : ℕ} {K : Set (E m × ℝ)}
    (hk : IsCompact K) (hc : Convex ℝ K) {t : ℝ} (ht : 0 ≤ t) :
    volume (verticalSweep K t) = ENNReal.ofReal t * volume (Prod.fst '' K) + volume K := by
  classical
  let A := Prod.fst '' K
  have hA : MeasurableSet A := (hk.image continuous_fst).measurableSet
  have hS : IsCompact (verticalSweep K t) :=
    (hk.prod isCompact_Icc).image
      (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))
  let g : E m → ℝ≥0∞ := A.indicator (fun _ => ENNReal.ofReal t)
  have hg : Measurable g := measurable_const.indicator hA
  have hsec (x : E m) : volume (Prod.mk x ⁻¹' verticalSweep K t) =
      g x + volume (Prod.mk x ⁻¹' K) := by
    by_cases hx : x ∈ A
    · obtain ⟨a,b,hab,hf⟩ := verticalFiber_Icc hk hc hx
      rw [verticalSweep_fiber ht hab hf, hf, Real.volume_Icc, Real.volume_Icc]
      simp only [g, Set.indicator_of_mem hx]
      rw [show b+t-a = t+(b-a) by ring, ENNReal.ofReal_add ht (sub_nonneg.mpr hab)]
    · have h₀ : Prod.mk x ⁻¹' K = ∅ := by
        ext y
        exact iff_false_intro (fun h => hx ⟨(x,y),h,rfl⟩)
      have h₁ : Prod.mk x ⁻¹' verticalSweep K t = ∅ := by
        ext y
        apply iff_false_intro
        intro h
        obtain ⟨z,hz,_⟩ := mem_verticalSweep.mp h
        exact hx ⟨(x,z),hz,rfl⟩
      simp [g, hx, h₀, h₁]
  change (volume.prod volume) (verticalSweep K t) =
    ENNReal.ofReal t * volume A + (volume.prod volume) K
  rw [Measure.prod_apply hS.measurableSet, Measure.prod_apply hk.measurableSet]
  simp_rw [hsec]
  rw [lintegral_add_left hg]
  simp [g, lintegral_indicator hA]



end Problem
