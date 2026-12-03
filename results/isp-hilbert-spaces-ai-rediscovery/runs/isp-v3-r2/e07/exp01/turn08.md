```lean
noncomputable def cutBridge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ε : ℂ) (x z h : H) : H →L[ℂ] H :=
  ((InnerProductSpace.toDual ℂ H) x).smulRight (ε • z) +
    ((InnerProductSpace.toDual ℂ H) z).smulRight h

theorem cutBridge_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ε : ℂ) (x z h v : H) :
    cutBridge ε x z h v = (ε * inner ℂ x v) • z + inner ℂ z v • h := by
  change inner ℂ x v • (ε • z) + inner ℂ z v • h = _
  rw [smul_smul, mul_comm]

theorem cutBridge_initial_compression {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ε : ℂ) (x z h : H)
    (P₀ : H →L[ℂ] H)
    (hsa : ∀ a b, inner ℂ a (P₀ b) = inner ℂ (P₀ a) b)
    (hPx : P₀ x = x) (hPz : P₀ z = 0) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    P₀ * cutBridge ε x z h * P₀ = 0 ∧
      ‖(1 - P₀) * cutBridge ε x z h * P₀‖ ≤ ‖ε‖ := by
  have he (v : H) : cutBridge ε x z h (P₀ v) = (ε * inner ℂ x v) • z := by
    rw [cutBridge_apply, hsa x v, hsa z v, hPx, hPz, inner_zero_left, zero_smul, add_zero]
  constructor
  · ext v
    change P₀ (cutBridge ε x z h (P₀ v)) = 0
    rw [he, map_smul, hPz, smul_zero]
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    change ‖cutBridge ε x z h (P₀ v) - P₀ (cutBridge ε x z h (P₀ v))‖ ≤ _
    rw [he, map_smul, hPz, smul_zero, sub_zero, norm_smul, norm_mul, hz, mul_one]
    exact mul_le_mul_of_nonneg_left (by simpa only [hx, one_mul] using
      (norm_inner_le_norm x v)) (norm_nonneg ε)

-- Once the larger compression sees even a nonzero component of z, no cut
-- excluding h can retain any component along x, regardless of Schur ordering.
theorem cutBridge_all_later_cuts {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ε : ℂ) (hε : ε ≠ 0) (x z h : H)
    (hxz : inner ℂ x z = 0) (hxh : inner ℂ x h = 0) (hzh : inner ℂ z h = 0)
    (P₀ : H →L[ℂ] H)
    (hsa : ∀ a b, inner ℂ a (P₀ b) = inner ℂ (P₀ a) b)
    (hid : ∀ v, P₀ (P₀ v) = P₀ v)
    (hPx : P₀ x = x) (hPh : P₀ h = h) (hPz : P₀ z ≠ 0)
    (F : Submodule ℂ H) (hinv : ∀ v ∈ F, P₀ (cutBridge ε x z h v) ∈ F)
    (hmiss : h ∉ F) : ∀ v ∈ F, inner ℂ x v = 0 := by
  have hxPz : inner ℂ x (P₀ z) = 0 := by rw [hsa, hPx, hxz]
  have hzPz : inner ℂ z (P₀ z) ≠ 0 := by
    intro he
    have hh := hsa z (P₀ z)
    rw [hid, he] at hh
    exact hPz (by simpa using hh.symm)
  let A (v : H) := P₀ (cutBridge ε x z h v)
  have ha (v : H) : A v = (ε * inner ℂ x v) • P₀ z + inner ℂ z v • h := by
    simp only [A, cutBridge_apply, map_add, map_smul, hPh]
  have ha₂ (v : H) : A (A v) = ((ε * inner ℂ x v) * inner ℂ z (P₀ z)) • h := by
    rw [ha (A v), ha v]
    simp only [inner_add_right, inner_smul_right, hxPz, hxh, hzh,
      mul_zero, add_zero, zero_smul, zero_add]
  intro v hv
  by_contra hn
  let c := (ε * inner ℂ x v) * inner ℂ z (P₀ z)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hε hn) hzPz
  have hm : A (A v) ∈ F := hinv _ (hinv _ hv)
  have hch : c • h ∈ F := (ha₂ v) ▸ hm
  exact hmiss (by simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
    F.smul_mem c⁻¹ hch)
```
