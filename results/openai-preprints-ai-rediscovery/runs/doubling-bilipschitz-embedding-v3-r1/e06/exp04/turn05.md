```lean
namespace BagGram

theorem sqdist_coords {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    dist x y ^ 2 = ∑ c, (x c - y c) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [PiLp.sub_apply, Real.norm_eq_abs]

theorem anchored_poly {k : ℕ} (x y o : Fin k → ℝ) :
    (∑ c, (x c - y c)^2) =
      (∑ c, (x c - o c)^2) + (∑ c, (y c - o c)^2) -
        2 * ∑ c, (x c - o c) * (y c - o c) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

def Factor {V : Type*} (k : ℕ) (s : Finset V) (M : V → V → ℝ) : Prop :=
  (∀ i : s, M i i = 0) ∧
    ∀ o : s, ∃ A : s → Fin k → ℝ, ∀ i j : s,
      2 * (∑ c, A i c * A j c) = M i o + M j o - M i j

theorem factor_iff {V : Type*} (k : ℕ) (s : Finset V) (M : V → V → ℝ) :
    Factor k s M ↔ ∃ p : V → EuclideanSpace ℝ (Fin k),
      ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j)^2 = M i j := by
  classical
  constructor
  · rintro ⟨diag, hf⟩
    by_cases hs : s.Nonempty
    · obtain ⟨v, hv⟩ := hs
      let o : s := ⟨v, hv⟩
      obtain ⟨A, hA⟩ := hf o
      have lengths (i : s) : (∑ c, A i c ^ 2) = M i o := by
        have h := hA i i
        simp only [← pow_two, diag i] at h
        linarith only [h]
      have pairs (i j : s) : (∑ c, (A i c - A j c)^2) = M i j := by
        have h := anchored_poly (A i) (A j) (fun _ => 0)
        simp only [sub_zero] at h
        rw [lengths i, lengths j] at h
        linarith only [h, hA i j]
      let p (i : V) : EuclideanSpace ℝ (Fin k) :=
        if hi : i ∈ s then WithLp.toLp 2 (A ⟨i, hi⟩) else 0
      refine ⟨p, fun i hi j hj => ?_⟩
      rw [sqdist_coords]
      simp only [p, dif_pos hi, dif_pos hj]
      exact pairs ⟨i, hi⟩ ⟨j, hj⟩
    · exact ⟨fun _ => 0, fun i hi => (hs ⟨i, hi⟩).elim⟩
  · rintro ⟨p, hp⟩
    constructor
    · intro i
      rw [← hp i i.property i i.property, dist_self]
      norm_num
    · intro o
      refine ⟨fun i c => p i c - p o c, fun i j => ?_⟩
      rw [← hp i i.property o o.property, ← hp j j.property o o.property,
        ← hp i i.property j j.property]
      simp only [sqdist_coords]
      linarith only [anchored_poly (fun c => p i c) (fun c => p j c) (fun c => p o c)]

end BagGram

#check Matrix.PosSemidef
#check Matrix.posSemidef_iff_eq_transpose_mul_self
#check Matrix.PosSemidef.exists_eq_conjTranspose_mul_self
#check Matrix.rank_transpose_mul_self
#check Matrix.rank_eq_finrank_range_toLin
#check Matrix.rank_eq_finrank_span_rows
#check Matrix.posSemidef_transpose_mul_self
#check Matrix.rank_mul_le_left
#check Matrix.rank_le_card_width
#check LinearIsometry.toSpanSingleton
#check LinearIsometryEquiv.ofFinrankEq
#check stdOrthonormalBasis
#check OrthonormalBasis.repr
```
