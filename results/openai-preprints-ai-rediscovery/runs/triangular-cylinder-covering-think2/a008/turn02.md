```lean
private theorem tetra_mesh_subcounts (f : Fin 4 → ℕ) (N : ℕ)
    (hn : N ≤ ∑ j, f j) :
    ∃ g : Fin 4 → ℕ, (∀ j, g j ≤ f j) ∧ (∑ j, g j) = N := by
  induction N with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨g, hg, hs⟩ := ih (by omega)
    have he : ∃ j, g j < f j := by
      by_contra! h
      have H := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
      omega
    obtain ⟨j, hj⟩ := he
    refine ⟨fun k => g k + if k = j then 1 else 0, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · subst k
        simpa using Nat.succ_le_of_lt hj
      · simpa [hk] using hg k
    · simp [Finset.sum_add_distrib, hs]

/-- Every coloring of the barycentric grid gives an actual one-fold cylinder
cover, not just a cover of sampled points. Thicken each grid point by a copy
of the tetrahedron at scale `3 / (N + 3)` and project it along its color's
axis. The price counts the union of each color's shadows, so overlapping
shadows of the same color are paid for only once. -/
theorem notP_of_colored_tetra_shadow_mesh
    {m : ℕ} (N : ℕ) (F : (Fin 4 → ℝ) →ₗ[ℝ] Space)
    (color : (Fin 4 → Fin (N+1)) → Fin m)
    (u : Fin m → Space) (hu : ∀ i, ‖u i‖ = 1) :
    let Δ : Set (Fin 4 → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1}
    let K := F '' Δ
    let D : ℝ := (N : ℝ) + 3
    let tile := fun p : Fin 4 → Fin (N+1) =>
      (fun z : Space => F (fun j => ((p j).val : ℝ) / D) + (3/D) • z) '' K
    let B := fun i : Fin m =>
      ⋃ p : {p : Fin 4 → Fin (N+1) // (∑ j, (p j).val) = N ∧ color p = i},
        projection (u i) '' tile p.val
    IsConvexBody K →
    (∀ i, Measure.euclideanHausdorffMeasure 2 (projection (u i) '' K) ≠ ⊤) →
    (∑ i, area (B i)) < minShadowArea K / 2 → ¬ P := by
  classical
  intro Δ K D tile B hK hfin hcost hP
  have hD : 0 < D := by dsimp [D]; positivity
  have htile_sub (p : Fin 4 → Fin (N+1)) (hp : (∑ j, (p j).val) = N) :
      tile p ⊆ K := by
    rintro _ ⟨_, ⟨x, ⟨hx, hxs⟩, rfl⟩, rfl⟩
    let v : Fin 4 → ℝ := fun j => ((p j).val : ℝ) / D
    refine ⟨v + (3/D) • x, ⟨?_, ?_⟩, ?_⟩
    · intro j
      exact add_nonneg (div_nonneg (Nat.cast_nonneg _) hD.le)
        (mul_nonneg (div_nonneg (by norm_num) hD.le) (hx j))
    · have hsum : (∑ j, ((p j).val : ℝ)) = (N : ℝ) := by exact_mod_cast hp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, Finset.sum_add_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, hsum, hxs, mul_one]
      rw [← add_div]
      exact div_self hD.ne'
    · simp only [map_add, map_smul, v]
  have hcompact (p : Fin 4 → Fin (N+1)) : IsCompact (tile p) := by
    apply hK.1.image
    fun_prop
  have hπ (i : Fin m) : Continuous (projection (u i)) := by
    unfold projection
    fun_prop
  let c : Fin m → Cylinder := fun i =>
    { axis := u i
      base := B i
      unit_axis := hu i
      perpendicular := by
        intro z hz
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
        obtain ⟨w, hw, rfl⟩ := hp
        simp [projection, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu i]
      measurable := by
        have H : IsCompact (B i) :=
          isCompact_iUnion fun p => (hcompact p.val).image (hπ i)
        exact H.isClosed.measurableSet
      finite_area := by
        apply ne_top_of_le_ne_top (hfin i)
        apply measure_mono
        intro z hz
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
        obtain ⟨w, hw, rfl⟩ := hp
        exact ⟨w, htile_sub p.val p.property.1 hw, rfl⟩ }
  have hc : Covers K c := by
    intro z hz
    obtain ⟨x, ⟨hx, hs⟩, rfl⟩ := hz
    let f : Fin 4 → ℕ := fun j => ⌊D*x j⌋₊
    have hf : N ≤ ∑ j, f j := by
      have hr (j : Fin 4) : D*x j < (f j : ℝ) + 1 := Nat.lt_floor_add_one _
      have H : (∑ j, D*x j) < ∑ j, ((f j : ℝ)+1) :=
        Finset.sum_lt_sum (fun j _ => (hr j).le) ⟨0, Finset.mem_univ _, hr 0⟩
      have hfour : (∑ _j : Fin 4, (1 : ℝ)) = 4 := by norm_num
      rw [← Finset.mul_sum, hs, mul_one, Finset.sum_add_distrib, hfour] at H
      change (N : ℝ) + 3 < _ at H
      have H' : (N : ℝ) < (∑ j, (f j : ℝ)) + 1 := by linarith
      have H'' : N < (∑ j, f j) + 1 := by exact_mod_cast H'
      omega
    obtain ⟨g, hgf, hgs⟩ := tetra_mesh_subcounts f N hf
    let p : Fin 4 → Fin (N+1) := fun j => ⟨g j, by
      have H := Finset.single_le_sum (f := g) (fun k _ => Nat.zero_le (g k))
        (Finset.mem_univ j)
      omega⟩
    let y : Fin 4 → ℝ := fun j => (D*x j - (g j : ℝ))/3
    have hle (j : Fin 4) : (g j : ℝ) ≤ D*x j := by
      calc
        (g j : ℝ) ≤ (f j : ℝ) := by exact_mod_cast hgf j
        _ ≤ D*x j := Nat.floor_le (mul_nonneg hD.le (hx j))
    have hy : y ∈ Δ := by
      constructor
      · exact fun j => div_nonneg (sub_nonneg.mpr (hle j)) (by norm_num)
      · have hgR : (∑ j, (g j : ℝ)) = (N : ℝ) := by exact_mod_cast hgs
        simp only [y, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hs, mul_one, hgR]
        dsimp only [D]
        ring
    have he : (fun j : Fin 4 => ((p j).val : ℝ) / D) + (3/D) • y = x := by
      funext j
      change (g j : ℝ)/D + (3/D)*((D*x j - (g j : ℝ))/3) = x j
      field_simp [hD.ne'] <;> ring
    have ht : F x ∈ tile p := by
      refine ⟨F y, ⟨y, hy, rfl⟩, ?_⟩
      simpa only [map_add, map_smul] using congrArg F he
    refine ⟨color p, ?_⟩
    rw [quarterGrid_carrier_eq_preimage]
    change projection (u (color p)) (F x) ∈ B (color p)
    exact Set.mem_iUnion.mpr ⟨⟨p, hgs, rfl⟩, F x, ht, rfl⟩
  exact (not_lt_of_ge (hP K hK m c hc)) hcost
```
