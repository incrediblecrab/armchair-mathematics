```lean
namespace PrivateMass

variable {V : Type} [DecidableEq V]

def base (u i : V) : ℚ := if i = u then 1 else 0

def possible (K : Finset V) (u : V) (h b : V → ℚ) (s : ℚ) : Prop :=
  ∃ β : V → ℚ, (∀ i, 0 ≤ β i) ∧ β u = 1 ∧
    (∑ i ∈ K, β i) = s ∧ ∀ i, β i ≤ h i - b i * s

-- K is the dirty row's private set. For β_u = 1, BDβ = h - s b,
-- where h = BDe_u, b = B_{·w}, and s is the total private mass.
theorem projection (K : Finset V) (u : V) (hu : u ∉ K) (h b : V → ℚ) (s : ℚ) :
    possible K u h b s ↔ 0 ≤ s ∧
      (∀ i, base u i ≤ h i - b i*s) ∧
      (1 + ∑ i ∈ K, b i)*s ≤ ∑ i ∈ K, h i := by
  classical
  let c (i : V) := h i - b i*s
  have sc : (∑ i ∈ K, c i) = (∑ i ∈ K, h i) - (∑ i ∈ K, b i)*s := by
    simp [c, Finset.sum_sub_distrib, Finset.sum_mul]
  have base0 (i : V) : 0 ≤ base u i := by by_cases hi : i = u <;> simp [base, hi]
  constructor
  · rintro ⟨β, hβ, hβu, hs, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hs]
      exact Finset.sum_nonneg fun i _ => hβ i
    · intro i
      by_cases hi : i = u
      · subst i
        simpa [base, hβu] using hb u
      · simpa [base, hi] using (hβ i).trans (hb i)
    · have hle : (∑ i ∈ K, β i) ≤ ∑ i ∈ K, c i :=
        Finset.sum_le_sum fun i _ => hb i
      rw [hs, sc] at hle
      linarith
  · rintro ⟨hs, hc, hpool⟩
    let S := ∑ i ∈ K, c i
    have hsS : s ≤ S := by dsimp [S]; rw [sc]; linarith
    have hS0 := hs.trans hsS
    let t := s / S
    have ht0 : 0 ≤ t := div_nonneg hs hS0
    have ht1 : t ≤ 1 := by
      by_cases hz : S = 0
      · simp [t, hz]
      · apply (div_le_iff₀ (lt_of_le_of_ne hS0 (Ne.symm hz))).mpr
        simpa using hsS
    have hts : t*S = s := by
      by_cases hz : S = 0
      · have hsz : s = 0 := le_antisymm (hz ▸ hsS) hs
        simp [t, hz, hsz]
      · exact div_mul_cancel₀ s hz
    let β (i : V) := if i ∈ K then t*c i else base u i
    have cn (i : V) : 0 ≤ c i := (base0 i).trans (hc i)
    refine ⟨β, ?_, by simp [β, hu, base], ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ K
      · simpa [β, hi] using mul_nonneg ht0 (cn i)
      · simpa [β, hi] using base0 i
    · calc
        (∑ i ∈ K, β i) = ∑ i ∈ K, t*c i :=
          Finset.sum_congr rfl fun i hi => by simp [β, hi]
        _ = t*S := by simp [S, Finset.mul_sum]
        _ = s := hts
    · intro i
      by_cases hi : i ∈ K
      · simpa [β, hi, c] using mul_le_mul_of_nonneg_right ht1 (cn i)
      · simpa [β, hi] using hc i

theorem exact_endpoint [Fintype V] (K : Finset V) (u : V) (hu : u ∉ K)
    (h b : V → ℚ) (hb : ∀ i, 0 ≤ b i) (hh : ∀ i, base u i ≤ h i) :
    ∃ R : ℚ, 0 ≤ R ∧ possible K u h b R ∧
      ∀ s, possible K u h b s ↔ 0 ≤ s ∧ s ≤ R := by
  classical
  let den := 1 + ∑ i ∈ K, b i
  have hd : 0 < den := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => hb i)
  let pool := (∑ i ∈ K, h i) / den
  let bound (i : V) := (h i - base u i) / b i
  let J := Finset.univ.filter (fun i => 0 < b i)
  let L := insert pool (J.image bound)
  have hpL : pool ∈ L := Finset.mem_insert_self _ _
  have hn : L.Nonempty := ⟨pool, hpL⟩
  let R := L.min' hn
  have hmin (x : ℚ) (hx : x ∈ L) : R ≤ x := L.min'_le x hx
  have iffR (s : ℚ) : possible K u h b s ↔ 0 ≤ s ∧ s ≤ R := by
    rw [projection K u hu]
    constructor
    · rintro ⟨hs, hc, ht⟩
      refine ⟨hs, ?_⟩
      have all (x : ℚ) (hx : x ∈ L) : s ≤ x := by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (le_div_iff₀ hd).mpr (by simpa [den, mul_comm] using ht)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          apply (le_div_iff₀ (Finset.mem_filter.mp hi).2).mpr
          linarith [hc i]
      exact all R (L.min'_mem hn)
    · rintro ⟨hs, hR⟩
      refine ⟨hs, ?_, ?_⟩
      · intro i
        by_cases hi : 0 < b i
        · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have hle := hR.trans (hmin _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem bound hiJ)))
          have ht := (le_div_iff₀ hi).mp hle
          linarith
        · have hz := le_antisymm (le_of_not_gt hi) (hb i)
          simpa [hz] using hh i
      · have ht := (le_div_iff₀ hd).mp (hR.trans (hmin _ hpL))
        simpa [den, mul_comm] using ht
  have hzero : possible K u h b 0 := (projection K u hu h b 0).mpr
    ⟨le_rfl, fun i => by simpa using hh i, by
      simp only [mul_zero]
      exact Finset.sum_nonneg fun i _ =>
        (show 0 ≤ base u i by by_cases hi : i = u <;> simp [base, hi]).trans (hh i)⟩
  have hR0 := ((iffR 0).mp hzero).2
  exact ⟨R, hR0, (iffR R).mpr ⟨hR0, le_rfl⟩, iffR⟩

end PrivateMass
```
