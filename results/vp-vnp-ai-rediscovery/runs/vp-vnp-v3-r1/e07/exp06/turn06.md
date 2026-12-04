```lean
abbrev SatProbeBits (n : ℕ) := Fin n → Bool

def satProbeRow {K : Type} [Zero K] [One K] {n : ℕ}
    (a : SatProbeBits n) (i : Fin n) : K := if a i then 1 else 0

def satProbeCol {K : Type} [Ring K] {n : ℕ}
    (b : SatProbeBits n) (i : Fin n) : K := if b i then 0 else -1

def satProbeSign {K : Type} [Ring K] {n : ℕ}
    (a : SatProbeBits n) (i : Fin n) : K := if a i then 1 else -1

theorem satProbeDelta {K : Type} [Field K] {n : ℕ} (a b : SatProbeBits n) :
    (∏ i, satProbeSign (K := K) a i) *
      (∏ i, (satProbeRow a i + satProbeCol b i : K)) =
      if a = b then 1 else 0 := by
  classical
  rw [← Finset.prod_mul_distrib]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    cases h : a i <;> simp [satProbeRow, satProbeCol, satProbeSign, h]
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! hh
      exact hab (funext hh)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases ha : a i <;> cases hb : b i <;>
      simp_all [satProbeRow, satProbeCol, satProbeSign]

theorem satSeparationBound {K : Type} [Field K] {n k : ℕ}
    (U V : Fin k → (Fin n → K) → K)
    (H : ∀ z q : Fin n → K, (∑ l, U l z * V l q) = ∏ i, (z i + q i)) :
    2 ^ n ≤ k := by
  classical
  let L : Matrix (SatProbeBits n) (Fin k) K :=
    fun a l => (∏ i, satProbeSign (K := K) a i) * U l (satProbeRow a)
  let M : Matrix (Fin k) (SatProbeBits n) K :=
    fun l b => V l (satProbeCol b)
  have he : L * M = 1 := by
    ext a b
    change (∑ l, ((∏ i, satProbeSign (K := K) a i) * U l (satProbeRow a)) *
      V l (satProbeCol b)) = (1 : Matrix (SatProbeBits n) (SatProbeBits n) K) a b
    rw [Matrix.one_apply]
    simp only [mul_assoc, ← Finset.mul_sum, H]
    exact satProbeDelta a b
  have hr : (1 : Matrix (SatProbeBits n) (SatProbeBits n) K).rank ≤
      Fintype.card (Fin k) := by
    rw [← he]
    calc
      (L * M).rank ≤ L.rank := by first | exact Matrix.rank_mul_le_left L M | exact?
      _ ≤ Fintype.card (Fin k) := by first | exact Matrix.rank_le_card_width L | exact?
  simpa [SatProbeBits, Matrix.rank_one] using hr

def satScalarProbe {K : Type} [Field K] {n : ℕ} (A B D : Fin n → ℕ)
    (z q : Fin n → K) (t : K) : K :=
  (∏ i, (1 + z i * t ^ A i)) *
  (∏ i, (1 + t ^ B i)) *
  (∏ j, (1 + t ^ D j) * (1 + t ^ (2 * D j)) * (1 + q j * t ^ (4 * D j)))

theorem satFixedProbeBound {K : Type} [Field K] {n k : ℕ}
    (A B D : Fin n → ℕ) (t w : Fin k → K)
    (H : ∀ z q : Fin n → K,
      (∑ l, w l * satScalarProbe A B D z q (t l)) = ∏ i, (z i + q i)) :
    2 ^ n ≤ k := by
  apply satSeparationBound
    (fun l z => w l * ((∏ i, (1 + z i * t l ^ A i)) * ∏ i, (1 + t l ^ B i)))
    (fun l q => ∏ j, (1 + t l ^ D j) * (1 + t l ^ (2 * D j)) *
      (1 + q j * t l ^ (4 * D j)))
  intro z q
  simpa only [satScalarProbe, mul_assoc] using H z q

theorem satLinearReadoutBound {K S : Type} [Field K] [Ring S] [Algebra K S]
    [FiniteDimensional K S] {n : ℕ}
    (U V : (Fin n → K) → S) (read : S →ₗ[K] K)
    (H : ∀ z q : Fin n → K, read (U z * V q) = ∏ i, (z i + q i)) :
    2 ^ n ≤ Module.finrank K S := by
  classical
  let bas := Module.finBasis K S
  apply satSeparationBound
    (fun i z => bas.repr (U z) i) (fun i q => read (bas i * V q))
  intro z q
  calc
    _ = read ((∑ i, bas.repr (U z) i • bas i) * V q) := by
      rw [Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul, smul_eq_mul]
    _ = _ := by rw [bas.sum_repr, H]
```
