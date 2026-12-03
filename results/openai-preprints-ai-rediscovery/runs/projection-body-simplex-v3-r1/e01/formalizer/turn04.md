```lean
open scoped Pointwise Topology
open Filter

theorem upper_slope' (n : ℕ) (V a p : ℝ)
    (h : ∀ t : ℝ, 0 < t → V + t*p ≤ (1+t*a)^n * V) :
    p ≤ (n : ℝ)*V*a := by
  have hd : HasDerivAt (fun t : ℝ => (1+t*a)^n * V) ((n : ℝ)*V*a) 0 := by
    convert (((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).pow n).mul_const V) using 1 <;>
      first | rfl | (try simp [id]; ring)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [zero_add, zero_mul, add_zero, one_pow, one_mul, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  linarith only [h t ht]

theorem lower_slope' (n : ℕ) (V a b p : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, V - V*(1-t*a)^n*(1-t*b)^n ≤ t*p) :
    (n : ℝ)*V*(a+b) ≤ p := by
  have ha := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const a)).pow n
  have hb := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const b)).pow n
  have hd : HasDerivAt (fun t : ℝ => V - V*(1-t*a)^n*(1-t*b)^n)
      ((n : ℝ)*V*(a+b)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) V).sub ((ha.const_mul V).mul hb) using 1 <;>
      first | rfl | (try simp [id]; ring)
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, h] with t ht he
  change 0 < t at ht
  simp only [zero_add, zero_mul, sub_zero, one_pow, mul_one, sub_self, smul_eq_mul]
  rw [← div_eq_inv_mul, div_le_iff₀ ht]
  linarith only [he]

def box' (n : ℕ) (l h : ℝ) : Set (E n) := {x | ∀ i, x i ∈ Icc l h}

theorem box_compact' (n : ℕ) (l h : ℝ) : IsCompact (box' n l h) := by
  let B := Set.univ.pi (fun _ : Fin n => Icc l h)
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have he : e '' B = box' n l h := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      exact hy i (mem_univ i)
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
  rw [← he]
  exact hB.image e.toLinearMap.continuous_of_finiteDimensional

theorem box_volume' (n : ℕ) {l h : ℝ} (hlh : l ≤ h) :
    bodyVolume (box' n l h) = (h-l)^n := by
  let B := Set.univ.pi (fun _ : Fin n => Icc l h)
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have he : box' n l h = (WithLp.ofLp : E n → Fin n → ℝ) ⁻¹' B := by
    ext x
    simp [B, box']
  rw [bodyVolume, he, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    hc.measurableSet.nullMeasurableSet]
  dsimp only [B]
  rw [volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlh)]

theorem box_convex' (n : ℕ) (l h : ℝ) : Convex ℝ (box' n l h) := by
  intro x hx y hy a b ha hb hab i
  change l ≤ a*x i + b*y i ∧ a*x i + b*y i ≤ h
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left (hx i).1 ha,
      mul_le_mul_of_nonneg_left (hy i).1 hb, congrArg (fun z : ℝ => z*l) hab]
  · nlinarith only [mul_le_mul_of_nonneg_left (hx i).2 ha,
      mul_le_mul_of_nonneg_left (hy i).2 hb, congrArg (fun z : ℝ => z*h) hab]

noncomputable def sweep' {d : ℕ} (K : Set (E d)) (v : E d) (t : ℝ) : Set (E d) :=
  K + ((fun s : ℝ => s • v) '' Icc 0 t)

theorem sweep_compact' {d : ℕ} {K : Set (E d)} (hK : IsCompact K) (v : E d) (t : ℝ) :
    IsCompact (sweep' K v t) :=
  hK.add (isCompact_Icc.image (show Continuous (fun s : ℝ => s • v) by fun_prop))

theorem body_mono' {d : ℕ} {S T : Set (E d)} (hT : IsCompact T) (h : S ⊆ T) :
    bodyVolume S ≤ bodyVolume T :=
  ENNReal.toReal_mono hT.measure_lt_top.ne (measure_mono h)

theorem sweep_linear' {d : ℕ} (K : Set (E d)) (hK : IsCompact K) (hc : Convex ℝ K)
    (v : E d) (hv : v ≠ 0) :
    ∃ p : ℝ, ∀ t : ℝ, 0 ≤ t → bodyVolume (sweep' K v t) = bodyVolume K + t*p := by
  have hn := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, abs_of_pos hn, hn.ne']
  have he : ‖v‖ • u = v := by simp [u, smul_smul, hn.ne']
  refine ⟨‖v‖ * projectionVolume K u, fun t ht => ?_⟩
  have hseg : (fun r : ℝ => r • v) '' Icc 0 t =
      (fun r : ℝ => r • u) '' Icc 0 (t*‖v‖) := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s*‖v‖, ⟨mul_nonneg hs.1 hn.le, mul_le_mul_of_nonneg_right hs.2 hn.le⟩,
        by rw [mul_smul, he]⟩
    · rintro ⟨s,hs,rfl⟩
      refine ⟨s/‖v‖, ⟨div_nonneg hs.1 hn.le, (div_le_iff₀ hn).mpr hs.2⟩, ?_⟩
      calc
        (s/‖v‖) • v = (s/‖v‖) • (‖v‖ • u) := congrArg ((s/‖v‖) • ·) he.symm
        _ = s • u := by rw [smul_smul, div_mul_cancel₀ _ hn.ne']
  rw [sweep', hseg, bodyVolume_segment_extrusion _ hK hc u hu (mul_nonneg ht hn.le)]
  ring

theorem sweep_loss' {d : ℕ} (K : Set (E d)) (hK : IsCompact K)
    (v : E d) {t : ℝ} (ht : 0 ≤ t) :
    bodyVolume K - bodyVolume (K ∩ ((fun y : E d => t • v + y) '' K)) ≤
      bodyVolume (sweep' K v t) - bodyVolume K := by
  let T := (fun y : E d => t • v + y) '' K
  have hT : IsCompact T := hK.image (continuous_const.add continuous_id)
  have hsub : K ∪ T ⊆ sweep' K v t := by
    rintro x (hx | ⟨z,hz,rfl⟩)
    · exact ⟨x,hx,0,⟨0,⟨le_rfl,ht⟩,zero_smul _ _⟩,add_zero _⟩
    · exact ⟨z,hz,t • v,⟨t,⟨ht,le_rfl⟩,rfl⟩,add_comm _ _⟩
  have h := body_mono' (sweep_compact' hK v t) hsub
  have he : volume (K ∪ T) + volume (K ∩ T) = volume K + volume T :=
    measure_union_add_inter K hT.measurableSet
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (hK.union hT).measure_lt_top.ne
    (hK.inter_right hT.isClosed).measure_lt_top.ne,
    ENNReal.toReal_add hK.measure_lt_top.ne hT.measure_lt_top.ne] at he'
  change bodyVolume (K ∪ T) + bodyVolume (K ∩ T) = bodyVolume K + bodyVolume T at he'
  change bodyVolume K - bodyVolume (K ∩ T) ≤ _
  linarith only [he', h, show bodyVolume T = bodyVolume K from bodyVolume_translate _ _]

noncomputable def down' (n : ℕ) : E n := WithLp.toLp 2 fun _ => (-1 : ℝ)

noncomputable def q' (n : ℕ) := sweep' (box' n 0 1) (down' n) 1

theorem q_volume' {n : ℕ} (hn : 0 < n) : bodyVolume (q' n) = n+1 := by
  let C := box' n 0 1
  let v := down' n
  have hv : v ≠ 0 := by
    intro he
    have hh := congrArg (fun z : E n => z ⟨0, hn⟩) he
    change (-1 : ℝ) = 0 at hh
    norm_num at hh
  have hC : IsCompact C := box_compact' _ _ _
  have hV : bodyVolume C = 1 := by simpa [C] using box_volume' n (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨p,hp⟩ := sweep_linear' C hC (box_convex' _ _ _) v hv
  have hup : p ≤ (n : ℝ)*1*1 := by
    apply upper_slope'
    intro t ht
    have hsub : sweep' C v t ⊆ box' n (-t) 1 := by
      rintro x ⟨z,hz,_,⟨s,hs,rfl⟩,rfl⟩ i
      change -t ≤ z i + s*(-1) ∧ z i + s*(-1) ≤ 1
      constructor <;> linarith [(hz i).1, (hz i).2, hs.1, hs.2]
    have h := body_mono' (box_compact' _ _ _) hsub
    rw [hp t ht.le, hV, box_volume' _ (by linarith : -t ≤ 1)] at h
    simpa using h
  have hlo : (n : ℝ)*1*(1+0) ≤ p := by
    apply lower_slope'
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from gt_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1] with t ht ht1
    change 0 < t at ht
    have hi : C ∩ ((fun y : E n => t • v + y) '' C) ⊆ box' n 0 (1-t) := by
      rintro x ⟨hx,y,hy,rfl⟩ i
      refine ⟨(hx i).1, ?_⟩
      change t * (-1) + y i ≤ 1-t
      linarith [(hy i).2]
    have h := body_mono' (box_compact' _ _ _) hi
    rw [box_volume' _ (sub_nonneg.mpr ht1.le), sub_zero] at h
    have hl := sweep_loss' C hC v ht.le
    rw [hp t ht.le, hV] at hl
    simp only [mul_one, one_mul, mul_zero, sub_zero, one_pow]
    linarith only [h,hl]
  change bodyVolume (sweep' C v 1) = _
  rw [hp 1 zero_le_one, hV]
  linarith only [hlo,hup]
```
