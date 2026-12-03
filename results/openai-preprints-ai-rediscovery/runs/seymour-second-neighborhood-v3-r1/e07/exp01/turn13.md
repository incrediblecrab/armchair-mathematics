```lean
namespace Problem
namespace ZeroCofactorRefit

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

def NoBoundary (N : Matrix V V ℚ) : Prop :=
  ∀ w : V → ℚ, (∀ i, 0 ≤ w i) → (∃ i, w i = 0) →
    ¬ (∀ i, 0 < (N *ᵥ w) i)

private theorem positive_image (M B : Matrix V V ℚ) (hBM : B * M = 1)
    (hB : ∀ i j, 0 ≤ B i j) (g : V → ℚ) (hg : ∀ i, 0 < g i) (i : V) :
    0 < (B *ᵥ g) i := by
  have hex : ∃ j, 0 < B i j := by
    by_contra! h
    have hz (j : V) : B i j = 0 := le_antisymm (h j) (hB i j)
    have hh := congrArg (fun A : Matrix V V ℚ => A i i) hBM
    simp [Matrix.mul_apply, hz] at hh
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hB i k) (hg k).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (hg j)⟩

private theorem no_nonpos_ray (N : Matrix V V ℚ) (hn : NoBoundary N)
    (w a : V → ℚ) (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < (N *ᵥ w) i)
    (ha : ∃ i, 0 < a i) (hNa : ∀ i, (N *ᵥ a) i ≤ 0) : False := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun k => a k / w k) ⟨i, Finset.mem_univ _⟩
  let d := a j / w j
  have hd : 0 < d := (div_pos hi (hw i)).trans_le (hj i (Finset.mem_univ _))
  apply hn (d • w - a)
  · intro k
    change 0 ≤ d * w k - a k
    exact sub_nonneg.mpr ((div_le_iff₀ (hw k)).mp (hj k (Finset.mem_univ _)))
  · refine ⟨j, ?_⟩
    change a j / w j * w j - a j = 0
    rw [div_mul_cancel₀ _ (hw j).ne', sub_self]
  · intro k
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    change 0 < d * (N *ᵥ w) k - (N *ᵥ a) k
    exact sub_pos.mpr ((hNa k).trans_lt (mul_pos hd (hg k)))

-- When the unchanged cofactor vanishes, independent refitting gains
-- nothing over common weights. The two thresholds are strict, including
-- when the updated matrix is singular. K and L need not be singletons.
theorem zero_entry_test (M B N : Matrix V V ℚ)
    (hMB : M * B = 1) (hBM : B * M = 1) (hB : ∀ i j, 0 ≤ B i j)
    (u v : V) (hb : B v u = 0) (K L : V → ℚ)
    (hK : ∀ i, 0 ≤ K i) (hL : ∀ i, 0 ≤ L i) (c : ℚ) (hc : 0 ≤ c)
    (act : ∀ z : V → ℚ, N *ᵥ z =
      M *ᵥ z + (c * z v - K ⬝ᵥ z) • Pi.single u 1 - z v • L)
    (hn : NoBoundary N) :
    let a := B *ᵥ Pi.single u 1
    let m := B *ᵥ L
    ((∃ w : V → ℚ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (N *ᵥ w) i) →
      K ⬝ᵥ a < 1 ∧ m v < 1) ∧
    ((K ⬝ᵥ a < 1 ∧ m v < 1) →
      ∃ w : V → ℚ, (∀ i, 0 < w i) ∧ (∀ i, 0 < (M *ᵥ w) i) ∧
        ∀ i, 0 < (N *ᵥ w) i) := by
  let e : V → ℚ := Pi.single u 1
  let a := B *ᵥ e
  let m := B *ᵥ L
  have he (i : V) : 0 ≤ e i := by
    by_cases h : i = u
    · subst i; simp [e]
    · simp [e, Pi.single_apply, h, Ne.symm h]
  have ha (i : V) : 0 ≤ a i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (he j)
  have hm (i : V) : 0 ≤ m i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hL j)
  have hMa : M *ᵥ a = e := by
    change M *ᵥ (B *ᵥ e) = e
    rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  have hMm : M *ᵥ m = L := by
    change M *ᵥ (B *ᵥ L) = L
    rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  have hav : a v = 0 := by
    change B v ⬝ᵥ Pi.single u (1 : ℚ) = 0
    rw [dotProduct_single, mul_one, hb]
  constructor
  · rintro ⟨w, hw, hg⟩
    constructor
    · by_contra! h
      have hap : ∃ i, 0 < a i := by
        by_contra! hall
        have hzero : a = 0 := funext fun i => le_antisymm (hall i) (ha i)
        rw [hzero, Matrix.mulVec_zero] at hMa
        have hh := congrFun hMa u
        simp [e] at hh
      have hNa : N *ᵥ a = (1 - K ⬝ᵥ a) • e := by
        rw [act, hMa, hav]
        ext i
        change e i + (c * 0 - K ⬝ᵥ a) * e i - 0 * L i = (1 - K ⬝ᵥ a) * e i
        ring
      apply no_nonpos_ray N hn w a hw hg hap
      intro i
      rw [hNa]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (he i)
    · have hp := positive_image M B hBM hB (N *ᵥ w) hg v
      have eqn : B *ᵥ (N *ᵥ w) = w + (c * w v - K ⬝ᵥ w) • a - w v • m := by
        rw [act, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBM, Matrix.one_mulVec]
      have hv : (B *ᵥ (N *ᵥ w)) v =
          w v + (c * w v - K ⬝ᵥ w) * a v - w v * m v := congrFun eqn v
      rw [hv, hav, mul_zero, add_zero] at hp
      by_contra! h
      exact hp.not_ge (sub_nonpos.mpr (by simpa using mul_le_mul_of_nonneg_left h (hw v).le))
  · rintro ⟨hk, ht⟩
    change K ⬝ᵥ a < 1 at hk
    change m v < 1 at ht
    let one : V → ℚ := fun _ => 1
    let x := B *ᵥ one
    have hx (i : V) : 0 < x i := positive_image M B hBM hB one (fun _ => by exact one_pos) i
    have hMx : M *ᵥ x = one := by
      change M *ᵥ (B *ᵥ one) = one
      rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
    let t := x v / (1 - m v)
    let s := (K ⬝ᵥ x + t * (K ⬝ᵥ m)) / (1 - K ⬝ᵥ a)
    have ht0 : 0 ≤ t := (div_pos (hx v) (sub_pos.mpr ht)).le
    have hs0 : 0 ≤ s := div_nonneg
      (add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hx i).le)
        (mul_nonneg ht0 (Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hm i))))
      (sub_nonneg.mpr hk.le)
    have hte : t * (1 - m v) = x v := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
    have hse : s * (1 - K ⬝ᵥ a) = K ⬝ᵥ x + t * (K ⬝ᵥ m) :=
      div_mul_cancel₀ _ (sub_pos.mpr hk).ne'
    let z := x + t • m + s • a
    have hzv : z v = t := by
      change x v + t * m v + s * a v = t
      rw [hav, mul_zero, add_zero]
      linarith only [hte]
    have hKz : K ⬝ᵥ z = s := by
      change K ⬝ᵥ (x + t • m + s • a) = s
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith only [hse]
    have hMz : M *ᵥ z = one + t • L + s • e := by
      change M *ᵥ (x + t • m + s • a) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hMx, hMm, hMa]
    have hNz : N *ᵥ z = one + (c * t) • e := by
      rw [act, hMz, hzv, hKz]
      ext i
      change one i + t * L i + s * e i + (c * t - s) * e i - t * L i =
        one i + (c * t) * e i
      ring
    refine ⟨z, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hx i) (mul_nonneg ht0 (hm i)))
        (mul_nonneg hs0 (ha i))
    · rw [hMz]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht0 (hL i)))
        (mul_nonneg hs0 (he i))
    · rw [hNz]
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hc ht0) (he i))

end ZeroCofactorRefit
end Problem
```
