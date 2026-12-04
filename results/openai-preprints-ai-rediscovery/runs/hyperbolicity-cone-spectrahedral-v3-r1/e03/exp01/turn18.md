```lean
open scoped BigOperators

noncomputable def hpMean {ι : Type} [Fintype ι] (y : ι → ℝ) : ℝ :=
  (∑ i, y i) / Fintype.card ι

private theorem hpMean_add {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    hpMean (x + y) = hpMean x + hpMean y := by
  simp [hpMean, Pi.add_apply, Finset.sum_add_distrib, add_div]

private theorem hpMean_smul {ι : Type} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    hpMean (c • x) = c * hpMean x := by
  simp [hpMean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

private theorem hpMean_const {ι : Type} [Fintype ι] [Nonempty ι] (a : ℝ) :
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

private theorem hpBasisMap_injective {ι : Type} [Fintype ι] [Nonempty ι] (e : ι → ℝ) (k : ι)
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

theorem hp_narrow_closed_orthant {ι : Type} [Fintype ι] (e : ι → ℝ) (he : e ≠ 0)
    (r : ℝ) (hr : 0 < r) :
    ∃ L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), L 1 = e ∧
      ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∃ i, 0 < y i) →
        ∃ t : ℝ, 0 < t ∧ ‖t • L y - e‖ < r := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
    by_contra! h
    exact he (funext h)
  letI : Nonempty ι := ⟨k⟩
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let ε := r / (n + 1)
  have hε : 0 < ε := div_pos hr (by linarith)
  have hinj := hpBasisMap_injective e k hk ε hε.ne'
  let L := LinearEquiv.ofBijective (hpBasisMap e k ε)
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  refine ⟨L, ?_, ?_⟩
  · funext i
    change hpMean (fun _ : ι => 1) * e i + ε * (1 - 1) = e i
    simp [hpMean_const]
  intro y hy hpos
  obtain ⟨j, hj⟩ := hpos
  let m := hpMean y
  have hsum_pos : 0 < ∑ i, y i :=
    lt_of_lt_of_le hj (Finset.single_le_sum (fun i _ => hy i) (Finset.mem_univ j))
  have hm : 0 < m := div_pos hsum_pos hn
  have hsum : ∑ i, y i = n * m := by
    change _ = n * ((∑ i, y i) / n)
    field_simp [hn.ne']
  have hcoord (i : ι) : y i ≤ n * m := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)
  have hen : ε * n < r := by
    have h : ε * (n + 1) = r := div_mul_cancel₀ _ (by linarith)
    nlinarith
  refine ⟨m⁻¹, inv_pos.mpr hm, (pi_norm_lt_iff hr).mpr ?_⟩
  intro i
  change |m⁻¹ * (m * e i + ε * (y i - y k)) - e i| < r
  rw [show m⁻¹ * (m * e i + ε * (y i - y k)) - e i = ε * (y i - y k) / m by
    field_simp [hm.ne'] <;> ring, abs_div, abs_of_pos hm, abs_mul, abs_of_pos hε,
    div_lt_iff₀ hm]
  have hb : |y i - y k| ≤ n * m :=
    abs_le.mpr ⟨by linarith [hcoord k, hy i], by linarith [hcoord i, hy k]⟩
  calc ε * |y i - y k| ≤ ε * (n * m) := mul_le_mul_of_nonneg_left hb hε.le
       _ < r * m := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hen hm

def hpTube {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, MvPolynomial.eval₂ Complex.ofRealHom
    (fun i => (x i : ℂ) + Complex.I * (e i : ℂ)) p ≠ 0

theorem hpTube_descal {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (y : ι → ℝ) (t : ℝ) (h : hpTube p (t • y)) :
    hpTube p y := by
  intro x hx
  let w (i : ι) : ℂ := (x i : ℂ) + Complex.I * (y i : ℂ)
  have hzero : MvPolynomial.eval₂ Complex.ofRealHom w p = 0 := hx
  have hscaled := hd.eval₂_smul Complex.ofRealHom t w
  rw [hzero, mul_zero] at hscaled
  apply h (t • x)
  convert hscaled using 2
  funext i
  simp [w, Pi.smul_apply, smul_eq_mul]
  <;> ring

theorem hp_closed_orthant_directions_of_uniform_tube {ι : Type} [Fintype ι]
    (p : MvPolynomial ι ℝ) (e : ι → ℝ) (he : e ≠ 0) (hh : IsHyperbolic p e)
    (tube : ∃ r : ℝ, 0 < r ∧ ∀ f : ι → ℝ, ‖f - e‖ < r → hpTube p f)
    (equivTube : ∀ f : ι → ℝ, hpTube p f → IsHyperbolic p f) :
    ∃ L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ), L 1 = e ∧
      ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∃ i, 0 < y i) → IsHyperbolic p (L y) := by
  obtain ⟨r, hr, ht⟩ := tube
  obtain ⟨L, h1, hL⟩ := hp_narrow_closed_orthant e he r hr
  obtain ⟨d, hd⟩ := hh.1
  refine ⟨L, h1, ?_⟩
  intro y hy hp
  obtain ⟨t, _, hnear⟩ := hL y hy hp
  exact equivTube _ (hpTube_descal hd (L y) t (ht _ hnear))
```
