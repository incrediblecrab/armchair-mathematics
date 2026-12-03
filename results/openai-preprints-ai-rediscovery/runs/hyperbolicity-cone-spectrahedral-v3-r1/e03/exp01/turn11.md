```lean
open scoped BigOperators

noncomputable def hpMean {ι : Type} [Fintype ι] (y : ι → ℝ) : ℝ :=
  (∑ i, y i) / Fintype.card ι

theorem hpMean_add {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    hpMean (x + y) = hpMean x + hpMean y := by
  simp [hpMean, Pi.add_apply, Finset.sum_add_distrib, add_div]

theorem hpMean_smul {ι : Type} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    hpMean (c • x) = c * hpMean x := by
  simp [hpMean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

theorem hpMean_const {ι : Type} [Fintype ι] [Nonempty ι] (a : ℝ) :
    hpMean (fun _ : ι => a) = a := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hpMean, nsmul_eq_mul, hn]

noncomputable def hpBasisMap {ι : Type} [Fintype ι] (e : ι → ℝ) (k : ι) (ε : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun y i := hpMean y * e i + ε * (y i - y k)
  map_add' x y := by
    funext i
    simp only [hpMean_add, Pi.add_apply]
    ring
  map_smul' c x := by
    funext i
    simp only [hpMean_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem hpBasisMap_injective {ι : Type} [Fintype ι] [Nonempty ι] (e : ι → ℝ) (k : ι)
    (hk : e k ≠ 0) (ε : ℝ) (hε : ε ≠ 0) : Function.Injective (hpBasisMap e k ε) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have h (i : ι) : hpMean y * e i + ε * (y i - y k) = 0 := congrFun hy i
  have hm : hpMean y = 0 := (mul_eq_zero.mp (by simpa using h k)).resolve_right hk
  have hconst : y = fun _ => y k := by
    funext i
    have hh := h i
    rw [hm, zero_mul, zero_add] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hε)
  have hc : hpMean y = y k := (congrArg hpMean hconst).trans (hpMean_const _)
  have hk0 : y k = 0 := hc.symm.trans hm
  exact hconst.trans (by rw [hk0]; rfl)

theorem hp_narrow_basis {ι : Type} [Fintype ι] (e : ι → ℝ) (he : e ≠ 0)
    (r : ℝ) (hr : 0 < r) :
    ∃ L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), L 1 = e ∧
      ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∃ t : ℝ, 0 < t ∧ ‖t • L y - e‖ < r := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
    by_contra! h
    exact he (funext h)
  letI : Nonempty ι := ⟨k⟩
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let ε := r / (n+1)
  have hε : 0 < ε := div_pos hr (by linarith)
  have hinj := hpBasisMap_injective e k hk ε hε.ne'
  have hsurj : Function.Surjective (hpBasisMap e k ε) := by
    first
    | exact (LinearMap.injective_iff_surjective _).mp hinj
    | exact?
    | intro w
      let m := w k / e k
      let v : ι → ℝ := fun i => (w i - m * e i) / ε
      let c := m - hpMean v
      refine ⟨v + fun _ => c, ?_⟩
      have hv : v k = 0 := by simp [v, m, hk]
      funext i
      change hpMean (v + fun _ => c) * e i + ε * ((v i + c) - (v k + c)) = w i
      rw [hpMean_add, hpMean_const, hv]
      dsimp [c,v]
      field_simp [hε.ne'] <;> ring
  let L := LinearEquiv.ofBijective (hpBasisMap e k ε) ⟨hinj, hsurj⟩
  refine ⟨L, ?_, ?_⟩
  · funext i
    change hpMean (fun _ : ι => 1) * e i + ε * (1 - 1) = e i
    simp [hpMean_const]
  intro y hy
  let m := hpMean y
  have hm : 0 < m := div_pos (Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty) hn
  have hsum : ∑ i, y i = n * m := by
    change _ = n * ((∑ i, y i) / n)
    field_simp [hn.ne']
  have hcoord (i : ι) : y i ≤ n * m := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => (hy j).le) (Finset.mem_univ i)
  have hen : ε * n < r := by
    have h : ε * (n + 1) = r := div_mul_cancel₀ _ (by linarith)
    nlinarith
  refine ⟨m⁻¹, inv_pos.mpr hm, (pi_norm_lt_iff hr).mpr ?_⟩
  intro i
  change |m⁻¹ * (m * e i + ε * (y i - y k)) - e i| < r
  rw [show m⁻¹ * (m * e i + ε * (y i - y k)) - e i = ε * (y i - y k) / m by
    field_simp [hm.ne'] <;> ring, abs_div, abs_of_pos hm, abs_mul, abs_of_pos hε,
    div_lt_iff₀ hm]
  have hb : |y i - y k| ≤ n * m := abs_le.mpr ⟨by linarith [hcoord k, hy i],
    by linarith [hcoord i, hy k]⟩
  calc ε * |y i - y k| ≤ ε * (n * m) := mul_le_mul_of_nonneg_left hb hε.le
       _ < r * m := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hen hm

noncomputable def hpEntry {ι J : Type} (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (i : ι) (j : J) : ℝ := by
  classical
  exact L (Pi.single j 1) i

theorem hpEntry_sum {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (y : J → ℝ) (i : ι) :
    ∑ j, hpEntry L i j * y j = L y i := by
  classical
  have hj (j : J) : Pi.single j (y j) = y j • Pi.single j (1 : ℝ) := by
    ext k
    by_cases h : k = j <;> simp [h, Pi.single_apply]
  have hh := congrArg (fun w => L w i) (LinearMap.sum_single_apply (fun _ : J => ℝ) y)
  simpa [map_sum, Finset.sum_apply, hj, Pi.smul_apply, smul_eq_mul, hpEntry, mul_comm] using hh

noncomputable def hpRow {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (i : ι) :
    MvPolynomial J ℝ :=
  ∑ j, MvPolynomial.C (hpEntry L i j) * MvPolynomial.X j

noncomputable def hpPull {ι J : Type} [Fintype J] (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ))
    (p : MvPolynomial ι ℝ) : MvPolynomial J ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (hpRow L) p

theorem hpPull_eval {ι J S : Type} [Fintype J] [CommSemiring S] (f : ℝ →+* S)
    (z : J → S) (L : (J → ℝ) →ₗ[ℝ] (ι → ℝ)) (p : MvPolynomial ι ℝ) :
    MvPolynomial.eval₂ f z (hpPull L p) =
      MvPolynomial.eval₂ f (fun i => ∑ j, f (hpEntry L i j) * z j) p := by
  have hrow (i : ι) :
      MvPolynomial.eval₂ f z (hpRow L i) = ∑ j, f (hpEntry L i j) * z j := by
    change MvPolynomial.eval₂Hom f z (∑ j, _) = _
    simp
  induction p using MvPolynomial.induction_on with
  | C r => simp [hpPull]
  | add p q hp hq => simpa only [hpPull, MvPolynomial.eval₂_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simpa only [hpPull, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using
      congrArg₂ (· * ·) hp (hrow i)

#check MvPolynomial.isHomogeneous_C
#check MvPolynomial.IsHomogeneous.mul
#check MvPolynomial.IsHomogeneous.eq_C_of_degree_zero
#check MvPolynomial.isHomogeneous_zero_iff
#check MvPolynomial.eval_zero
#check Matrix.PosSemidef.zero
```
