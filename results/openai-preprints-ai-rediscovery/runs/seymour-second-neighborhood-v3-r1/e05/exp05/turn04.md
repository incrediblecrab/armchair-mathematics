```lean
namespace ModuleReversal

theorem positive_transpose_of_full_support {V : Type} [Fintype V]
    (a : V → V → ℚ) (x : V → ℚ)
    (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < ∑ j, a i j * x j)
    (hsupport : ∀ u : V → ℚ, (∀ j, 0 ≤ u j) →
      (∀ i, 0 < ∑ j, a i j * u j) → ∀ j, 0 < u j) :
    ∃ y : V → ℚ, (∀ i, 0 < y i) ∧ ∀ j, (∑ i, a i j * y i) = 1 := by
  classical
  let L : (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun u i => ∑ j, a i j * u j
      map_add' := by
        intro u v
        funext i
        simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        funext i
        change (∑ j, a i j * (c * u j)) = c * ∑ j, a i j * u j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have nonneg (z : V → ℚ) (hz : ∀ i, 0 ≤ L z i) : ∀ j, 0 ≤ z j := by
    intro k
    by_contra! hk
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset V)
      (fun j => z j / x j) ⟨k, Finset.mem_univ k⟩
    let c := z i / x i
    have hcj (j : V) : c ≤ z j / x j := hi j (Finset.mem_univ j)
    have hc : c < 0 := (hcj k).trans_lt (div_neg_of_neg_of_pos hk (hx k))
    let u : V → ℚ := z - c • x
    have hu (j : V) : 0 ≤ u j :=
      sub_nonneg.mpr ((le_div_iff₀ (hx j)).mp (hcj j))
    have hgu (j : V) : 0 < L u j := by
      change 0 < L (z - c • x) j
      rw [map_sub, map_smul]
      change 0 < L z j - c * L x j
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos hc (hg j)).trans_le (hz j))
    have hui : u i = 0 := by
      change z i - z i / x i * x i = 0
      field_simp [(hx i).ne']
    exact (ne_of_gt (hsupport u hu hgu i)) hui
  have inj : Function.Injective L := by
    intro u v he
    have huv : L (u - v) = 0 := by rw [map_sub, he, sub_self]
    have hvu : L (v - u) = 0 := by rw [map_sub, he, sub_self]
    funext j
    exact le_antisymm
      (sub_nonneg.mp (nonneg (v - u) (fun i => by simp [hvu]) j))
      (sub_nonneg.mp (nonneg (u - v) (fun i => by simp [huv]) j))
  have surj : Function.Surjective L := by
    first
    | exact LinearMap.injective_iff_surjective.mp inj
    | exact (LinearMap.injective_iff_surjective L).mp inj
    | exact?
  let d (j : V) : V → ℚ := fun i => if i = j then 1 else 0
  choose w hw using fun j => surj (d j)
  have hwn (j k : V) : 0 ≤ w j k := by
    apply nonneg
    intro i
    rw [hw]
    change 0 ≤ (if i = j then (1 : ℚ) else 0)
    split <;> norm_num
  let y (j : V) := ∑ k, w j k
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hp : ∃ k, 0 < w j k := by
      by_contra! h
      have hz : w j = 0 := funext fun k => le_antisymm (h k) (hwn j k)
      have he := congrFun (hw j) j
      rw [hz, map_zero] at he
      simp [d] at he
    obtain ⟨k, hk⟩ := hp
    exact Finset.sum_pos' (fun i _ => hwn j i) ⟨k, Finset.mem_univ _, hk⟩
  · intro j
    have dec : (∑ i, a i j • w i) = d j := by
      apply inj
      rw [map_sum]
      simp only [map_smul, hw]
      funext k
      change (∑ i, a i j • d i) k = ∑ i, a k i * d j i
      simp [Finset.sum_apply, d, Pi.smul_apply, smul_eq_mul, mul_ite]
    calc
      (∑ i, a i j * y i) = ∑ k, (∑ i, a i j • w i) k := by
        simp only [y, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
      _ = 1 := by rw [dec]; simp [d]

end ModuleReversal
```
