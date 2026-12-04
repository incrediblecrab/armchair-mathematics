```lean
theorem moving_probe_projected_lattice_budget
    {n : ℕ}
    (D : Set ((EuclideanSpace ℝ (Fin 2)) × ℝ)) (hD : MeasurableSet D)
    (p : Fin n → (EuclideanSpace ℝ (Fin 2)) × ℝ) (T : ℝ) (hT : 0 < T)
    (hpack : ∀ (a b : Fin n × ℤ) (x y : (EuclideanSpace ℝ (Fin 2)) × ℝ),
      x ∈ D → y ∈ D →
      x + (p a.1 + (0, (a.2 : ℝ) * T)) =
        y + (p b.1 + (0, (b.2 : ℝ) * T)) → a = b)
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : MeasurableSet B) :
    (∑ j, volume {x : (EuclideanSpace ℝ (Fin 2)) × ℝ |
      x ∈ D ∧ x.1 + (p j).1 ∈ B}) ≤ volume B * ENNReal.ofReal T := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let shift (a : Fin n × ℤ) : E × ℝ := p a.1 + (0, (a.2 : ℝ) * T)
  let C : Set (E × ℝ) := B ×ˢ Ico 0 T
  let U (a : Fin n × ℤ) : Set (E × ℝ) :=
    C ∩ (fun x => x - shift a) ⁻¹' D
  let V (j : Fin n) : Set (E × ℝ) := ⋃ k : ℤ, U (j,k)
  have hC : MeasurableSet C := hB.prod measurableSet_Ico
  have hU (a : Fin n × ℤ) : MeasurableSet (U a) :=
    hC.inter (hD.preimage (measurable_id.sub measurable_const))
  have hV (j : Fin n) : MeasurableSet (V j) :=
    MeasurableSet.iUnion fun k => hU (j,k)
  have dis : Pairwise (fun a b : Fin n × ℤ => Disjoint (U a) (U b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    apply hab
    apply hpack a b (x - shift a) (x - shift b) hxa.2 hxb.2
    change x - shift a + shift a = x - shift b + shift b
    simp
  have disV : Pairwise (fun i j : Fin n => Disjoint (V i) (V j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hy
    have hne : (i,k) ≠ (j,l) := fun he => hij (congrArg Prod.fst he)
    exact Set.disjoint_left.mp (dis hne) hk hl
  have row (j : Fin n) :
      volume {x : E × ℝ | x ∈ D ∧ x.1 + (p j).1 ∈ B} ≤ volume (V j) := by
    let W (k : ℤ) : Set (E × ℝ) :=
      (fun x => x + shift (j,k)) ⁻¹' U (j,k)
    have hcover : {x : E × ℝ | x ∈ D ∧ x.1 + (p j).1 ∈ B} ⊆ ⋃ k, W k := by
      rintro x ⟨hx,hb⟩
      let s := x.2 + (p j).2
      let l : ℤ := ⌊s / T⌋
      have hlo : (l : ℝ) * T ≤ s := (le_div_iff₀ hT).mp (Int.floor_le _)
      have hhi : s < ((l : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
      refine Set.mem_iUnion.mpr ⟨-l, ?_⟩
      change x + shift (j,-l) ∈ C ∩ (fun z => z - shift (j,-l)) ⁻¹' D
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [shift] using hb
      · change 0 ≤ x.2 + ((p j).2 + ((-l : ℤ) : ℝ) * T) ∧
            x.2 + ((p j).2 + ((-l : ℤ) : ℝ) * T) < T
        dsimp only [s] at hlo hhi
        rw [Int.cast_neg]
        constructor <;> linarith
      · change x + shift (j,-l) - shift (j,-l) ∈ D
        simpa using hx
    have he (k : ℤ) : volume (W k) = volume (U (j,k)) := by
      let a := shift (j,k)
      have h₁ : MeasurePreserving (fun x : E => x + a.1) volume volume := by
        first
        | exact measurePreserving_add_right volume a.1
        | exact measurePreserving_add_right (μ := volume) a.1
        | simpa only [add_comm] using
            (measurePreserving_add_left (volume : Measure E) a.1)
        | refine ⟨by fun_prop, ?_⟩
          obtain ⟨h⟩ := (inferInstance : (volume : Measure E).IsAddLeftInvariant)
          simpa only [add_comm] using h a.1
      have h₂ : MeasurePreserving (fun y : ℝ => y + a.2) volume volume := by
        first
        | exact measurePreserving_add_right volume a.2
        | exact measurePreserving_add_right (μ := volume) a.2
        | simpa only [add_comm] using
            (measurePreserving_add_left (volume : Measure ℝ) a.2)
        | refine ⟨by fun_prop, ?_⟩
          obtain ⟨h⟩ := (inferInstance : (volume : Measure ℝ).IsAddLeftInvariant)
          simpa only [add_comm] using h a.2
      have hp : MeasurePreserving
          (Prod.map (fun x : E => x + a.1) (fun y : ℝ => y + a.2))
          ((volume : Measure E).prod (volume : Measure ℝ)) (volume.prod volume) := by
        first
        | exact h₁.prod h₂
        | exact h₁.prodMap h₂
        | exact h₁.prod_map h₂
        | exact?
      have hfun : (fun x : E × ℝ => x + shift (j,k)) =
          Prod.map (fun x : E => x + a.1) (fun y : ℝ => y + a.2) := by
        funext x
        cases x
        rfl
      change volume ((fun x : E × ℝ => x + shift (j,k)) ⁻¹' U (j,k)) = _
      rw [hfun]
      exact hp.measure_preimage (hU (j,k)).nullMeasurableSet
    calc
      _ ≤ volume (⋃ k, W k) := measure_mono hcover
      _ ≤ ∑' k, volume (W k) := measure_iUnion_le _
      _ = ∑' k, volume (U (j,k)) := tsum_congr he
      _ = volume (V j) := by
        symm
        exact measure_iUnion
          (fun k l hkl => dis (show (j,k) ≠ (j,l) from
            fun h => hkl (congrArg Prod.snd h))) (fun k => hU (j,k))
  calc
    _ ≤ ∑ j, volume (V j) := Finset.sum_le_sum fun j _ => row j
    _ = volume (⋃ j, V j) := by rw [measure_iUnion disV hV, tsum_fintype]
    _ ≤ volume C := measure_mono (Set.iUnion_subset fun j =>
      Set.iUnion_subset fun k => (inter_subset_left : U (j,k) ⊆ C))
    _ = volume B * ENNReal.ofReal T := by
      change (volume.prod volume) (B ×ˢ Ico 0 T) = _
      rw [Measure.prod_prod, Real.volume_Ico, sub_zero]

theorem moving_probe_integer_cell_budget
    {n d : ℕ}
    (coord : ((EuclideanSpace ℝ (Fin 2)) × ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (D : Set ((EuclideanSpace ℝ (Fin 2)) × ℝ)) (hD : MeasurableSet D)
    (hcell : ∀ x ∈ D, ∀ q, coord x q ∈ Ico (0 : ℝ) 1)
    (p : Fin n → (EuclideanSpace ℝ (Fin 2)) × ℝ) (T : ℝ) (hT : 0 < T)
    (v : Fin d → ℤ) (hv : ∃ q, v q ≠ 0)
    (rep : Fin n → Fin d → ℤ)
    (hrep : ∀ j q, coord (p j) q = (rep j q : ℝ))
    (hperiod : ∀ q, coord (0,T) q = (v q : ℝ))
    (hsep : ∀ i j (k : ℤ), (∀ q, rep i q = rep j q + k * v q) → i = j)
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : MeasurableSet B) :
    (∑ j, volume {x : (EuclideanSpace ℝ (Fin 2)) × ℝ |
      x ∈ D ∧ x.1 + (p j).1 ∈ B}) ≤ volume B * ENNReal.ofReal T := by
  refine moving_probe_projected_lattice_budget D hD p T hT ?_ B hB
  have hshift (j : Fin n) (k : ℤ) (q : Fin d) :
      coord (p j + (0, (k : ℝ)*T)) q = ((rep j q + k*v q : ℤ) : ℝ) := by
    have H : ((0 : EuclideanSpace ℝ (Fin 2)), (k : ℝ)*T) =
        (k : ℝ) • ((0 : EuclideanSpace ℝ (Fin 2)), T) := by
      apply Prod.ext
      · change (0 : EuclideanSpace ℝ (Fin 2)) = (k : ℝ) • 0
        rw [smul_zero]
      · rfl
    rw [H, map_add, map_smul]
    change coord (p j) q + (k : ℝ) * coord (0,T) q = _
    simp [hrep, hperiod]
  have hread (z : (EuclideanSpace ℝ (Fin 2)) × ℝ) (j : Fin n) (k : ℤ) (q : Fin d) :
      coord (z + (p j + (0, (k : ℝ)*T))) q =
        coord z q + ((rep j q + k*v q : ℤ) : ℝ) := by
    rw [map_add]
    change coord z q + coord (p j + (0, (k : ℝ)*T)) q = _
    rw [hshift]
  rintro ⟨i,k⟩ ⟨j,l⟩ x y hx hy he
  have hkey (q : Fin d) : rep i q + k*v q = rep j q + l*v q := by
    have eqr : coord (x + (p i + (0,(k : ℝ)*T))) q =
        coord (y + (p j + (0,(l : ℝ)*T))) q := congrArg (fun z => coord z q) he
    rw [hread, hread] at eqr
    have hf (z : (EuclideanSpace ℝ (Fin 2)) × ℝ) (hz : z ∈ D) (a : ℤ) :
        ⌊coord z q + (a : ℝ)⌋ = a := by
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith [(hcell z hz q).1, (hcell z hz q).2]
    exact (hf x hx _).symm.trans ((congrArg Int.floor eqr).trans (hf y hy _))
  have hij : i = j := hsep i j (l-k) fun q => by
    rw [sub_mul]
    linarith only [hkey q]
  subst j
  obtain ⟨q,hq⟩ := hv
  have hzero : (k-l)*v q = 0 := by
    rw [sub_mul]
    linarith only [hkey q]
  have hkl : k = l := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hq)
  cases hkl
  rfl
```
