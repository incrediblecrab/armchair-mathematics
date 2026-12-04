```lean
/-- An oblique cylinder whose base is a homothetic tetrahedral shadow has an
exact membership test involving only pairs of barycentric coordinates. Thus
these bases can be used in a cover search without sampling any axial lines. -/
theorem tetra_oblique_homothetic_base_test
    (F : (Fin 4 → ℝ) →ₗ[ℝ] Space)
    (hcoord : ∀ v w : Fin 4 → ℝ, (∑ i, v i) = 1 → (∑ i, w i) = 1 →
      F v = F w → v = w)
    (a b x : Fin 4 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i)
    (has : (∑ i, a i) = 1) (hbs : (∑ i, b i) = 1) (hxs : (∑ i, x i) = 1)
    (hab : ∀ i, a i = 0 ∨ b i = 0)
    (u : Space) (hu : ‖u‖ = 1) (d t : ℝ) (hd : d ≠ 0) (ht : t < 1)
    (hdir : F (b - a) = d • u) :
    let Δ : Set (Fin 4 → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = 1}
    projection u (F x) ∈
        (fun y => t • projection u (F a) + (1-t) • projection u (F y)) '' Δ ↔
      ∀ i j, 0 < a i → 0 < b j →
        t * a i * b j ≤ x i * b j + a i * x j := by
  classical
  intro Δ
  let L : Space →ₗ[ℝ] Space :=
    { toFun := projection u
      map_add' := by
        intro z w
        simp only [projection, inner_add_right, add_smul]
        abel
      map_smul' := by
        intro r z
        change r • z - inner ℝ u (r • z) • u = r • (z - inner ℝ u z • u)
        simp [real_inner_smul_right, smul_sub, smul_smul, mul_comm] }
  have ht' : 0 < 1-t := sub_pos.mpr ht
  constructor
  · rintro ⟨y, ⟨hy, hys⟩, hxy⟩
    let A := t • a + (1-t) • y
    have hz : L (F (x-A)) = 0 := by
      simp only [map_sub, sub_eq_zero, A, map_add, map_smul]
      exact hxy.symm
    have he : F (x-A) = inner ℝ u (F (x-A)) • u := sub_eq_zero.mp hz
    let k := inner ℝ u (F (x-A)) / d
    have hkd : k*d = inner ℝ u (F (x-A)) := div_mul_cancel₀ _ hd
    have hshift : F (x-A) = F (k • (b-a)) := by
      calc
        F (x-A) = inner ℝ u (F (x-A)) • u := he
        _ = F (k • (b-a)) := by rw [map_smul, hdir, smul_smul, hkd]
    have hform : x = A + k • (b-a) := by
      apply hcoord _ _ hxs
      · simp only [A, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          has, hbs, hys] <;> ring
      · rw [map_sub] at hshift
        rw [map_add]
        exact (sub_eq_iff_eq_add.mp hshift).trans (add_comm _ _)
    intro i j hai hbj
    have hi := congrFun hform i
    have hj := congrFun hform j
    change x i = t*a i + (1-t)*y i + k*(b i-a i) at hi
    change x j = t*a j + (1-t)*y j + k*(b j-a j) at hj
    rw [(hab i).resolve_left hai.ne'] at hi
    rw [(hab j).resolve_right hbj.ne'] at hj
    rw [hi, hj]
    nlinarith only [mul_nonneg (mul_nonneg ht'.le (hy i)) (hb j),
      mul_nonneg (ha i) (mul_nonneg ht'.le (hy j))]
  · intro test
    obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < b j := by
      by_contra! hn
      have hzero (i : Fin 4) : b i = 0 := le_antisymm (hn i) (hb i)
      simp [hzero] at hbs
    let s := Finset.univ.filter fun i => 0 < b i
    have hs : s.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s (fun i => x i / b i) hs
    have hbj : 0 < b j := (Finset.mem_filter.mp hj).2
    let k := x j / b j
    have hkj : k*b j = x j := div_mul_cancel₀ _ hbj.ne'
    have hkb (i : Fin 4) : k*b i ≤ x i := by
      by_cases hi : 0 < b i
      · exact (le_div_iff₀ hi).mp (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      · simpa [le_antisymm (le_of_not_gt hi) (hb i)] using hx i
    have hka (i : Fin 4) (hi : 0 < a i) : (t-k)*a i ≤ x i := by
      by_contra! hbad
      have he : (k*b j)*a i = x j*a i := by rw [hkj]
      nlinarith only [mul_lt_mul_of_pos_right hbad hbj, he, test i j hi hbj]
    let C := t • a + k • (b-a)
    have hC (i : Fin 4) : C i ≤ x i := by
      change t*a i + k*(b i-a i) ≤ x i
      by_cases hi : 0 < a i
      · rw [(hab i).resolve_left hi.ne']
        nlinarith only [hka i hi]
      · simpa [le_antisymm (le_of_not_gt hi) (ha i)] using hkb i
    have hCs : (∑ i, C i) = t := by
      simp only [C, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, has, hbs] <;> ring
    let y := (1-t)⁻¹ • (x-C)
    have hy : y ∈ Δ := by
      constructor
      · intro i
        exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr (hC i))
      · change (∑ i, (1-t)⁻¹ * (x i-C i)) = 1
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hxs, hCs, inv_mul_cancel₀ ht'.ne']
    have hform : x = t • a + (1-t) • y + k • (b-a) := by
      have hey : (1-t) • y = x-C := by
        dsimp only [y]
        rw [smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]
      rw [hey]
      dsimp only [C]
      abel
    have hLu : L u = 0 := by
      change u - inner ℝ u u • u = 0
      simp [real_inner_self_eq_norm_sq, hu]
    refine ⟨y, hy, ?_⟩
    change t • L (F a) + (1-t) • L (F y) = L (F x)
    calc
      _ = L (F (t • a + (1-t) • y + k • (b-a))) := by
        simp only [map_add, map_smul, hdir, hLu, smul_zero, add_zero]
      _ = L (F x) := congrArg (fun z => L (F z)) hform.symm
```
