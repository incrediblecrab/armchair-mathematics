```lean
open Matrix in
/-- An exact face test for extending a tight layer table. For the proposed
three-layer seed, take `d` to be the new layer and `x = (1,3,3,0)`.
New two-step paths may decrease *any* old entries: `hoff` need not be equality.
On each of the three faces the test has only two free weight ratios.
The reverse implication constructs strictly positive integer weights. -/
theorem strict_extension_iff_face {V : Type} [Fintype V]
    (M : Matrix V V ℤ) (d : V) (x : V → ℤ)
    (hother : ∃ i, i ≠ d) (hxd : x d = 0)
    (hx : ∀ i, i ≠ d → 0 < x i)
    (hoff : ∀ i, i ≠ d → (M *ᵥ x) i ≤ 0) :
    (∃ w : V → ℤ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (M *ᵥ w) i) ↔
    ∃ z : V → ℤ, (∀ i, 0 ≤ z i) ∧ 0 < z d ∧
      (∃ k, k ≠ d ∧ z k = 0) ∧
      ((∀ i, 0 < (M *ᵥ z) i) ∨
        (0 < (M *ᵥ x) d ∧ (M *ᵥ z) d ≤ 0 ∧
          ∀ i, i ≠ d →
            0 < (M *ᵥ x) d * (M *ᵥ z) i - (M *ᵥ z) d * (M *ᵥ x) i)) := by
  classical
  have comb (a b : ℤ) (u v : V → ℤ) (i : V) :
      (M *ᵥ (fun j => a * u j + b * v j)) i =
        a * (M *ᵥ u) i + b * (M *ᵥ v) i := by
    change (∑ j, M i j * (a * u j + b * v j)) =
      a * (∑ j, M i j * u j) + b * (∑ j, M i j * v j)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · rintro ⟨w, hw, hg⟩
    let S := (Finset.univ : Finset V).erase d
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hother
      exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    let ratio (i : V) : ℚ := (w i : ℚ) / (x i : ℚ)
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S ratio hS
    have hkd : k ≠ d := (Finset.mem_erase.mp hk).1
    have hxk := hx k hkd
    let z (i : V) := x k * w i + (-(w k)) * x i
    have ez (i : V) : (M *ᵥ z) i =
        x k * (M *ᵥ w) i + (-(w k)) * (M *ᵥ x) i :=
      comb (x k) (-(w k)) w x i
    have hzd : 0 < z d := by simpa [z, hxd] using mul_pos hxk (hw d)
    have hz (i : V) : 0 ≤ z i := by
      by_cases hi : i = d
      · subst i
        exact hzd.le
      have hm := hmin i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hkq : (0 : ℚ) < (x k : ℚ) := by exact_mod_cast hxk
      have hiq : (0 : ℚ) < (x i : ℚ) := by exact_mod_cast hx i hi
      have hcross := (div_le_div_iff₀ hkq hiq).mp hm
      have hh : w k * x i ≤ w i * x k := by exact_mod_cast hcross
      dsimp only [z]
      nlinarith only [hh]
    refine ⟨z, hz, hzd, ⟨k, hkd, by dsimp only [z]; ring⟩, ?_⟩
    have hzoff (i : V) (hi : i ≠ d) : 0 < (M *ᵥ z) i := by
      rw [ez]
      exact add_pos_of_pos_of_nonneg (mul_pos hxk (hg i))
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hw k).le) (hoff i hi))
    by_cases hd : 0 < (M *ᵥ z) d
    · left
      intro i
      by_cases hi : i = d
      · subst i
        exact hd
      · exact hzoff i hi
    have hc : 0 < (M *ᵥ x) d := by
      by_contra! hn
      apply hd
      rw [ez]
      exact add_pos_of_pos_of_nonneg (mul_pos hxk (hg d))
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hw k).le) hn)
    refine Or.inr ⟨hc, le_of_not_gt hd, fun i hi => ?_⟩
    calc
      0 < x k * ((M *ᵥ x) d * (M *ᵥ w) i + (-(M *ᵥ x) i) * (M *ᵥ w) d) :=
        mul_pos hxk (add_pos_of_pos_of_nonneg (mul_pos hc (hg i))
          (mul_nonneg (neg_nonneg.mpr (hoff i hi)) (hg d).le))
      _ = _ := by rw [ez i, ez d]; ring
  · rintro ⟨z, hz, hzd, _, hface⟩
    have hx₀ (i : V) : 0 ≤ x i := by
      by_cases hi : i = d
      · simp [hi, hxd]
      · exact (hx i hi).le
    obtain ⟨y, hy, hyd, hyoff, hyhead⟩ :
        ∃ y : V → ℤ, (∀ i, 0 ≤ y i) ∧ 0 < y d ∧
          (∀ i, i ≠ d → 0 < (M *ᵥ y) i) ∧
          (0 < (M *ᵥ y) d ∨ ((M *ᵥ y) d = 0 ∧ 0 < (M *ᵥ x) d)) := by
      rcases hface with hall | ⟨hc, hv, hminor⟩
      · exact ⟨z, hz, hzd, fun i _ => hall i, Or.inl (hall d)⟩
      · let y (i : V) := (M *ᵥ x) d * z i + (-(M *ᵥ z) d) * x i
        have ey (i : V) : (M *ᵥ y) i =
            (M *ᵥ x) d * (M *ᵥ z) i + (-(M *ᵥ z) d) * (M *ᵥ x) i :=
          comb _ _ z x i
        refine ⟨y, fun i => add_nonneg (mul_nonneg hc.le (hz i))
          (mul_nonneg (neg_nonneg.mpr hv) (hx₀ i)), ?_, ?_, Or.inr ⟨?_, hc⟩⟩
        · simpa [y, hxd] using mul_pos hc hzd
        · intro i hi
          rw [ey i, neg_mul, ← sub_eq_add_neg]
          exact hminor i hi
        · rw [ey d]
          ring
    let K : ℤ := 1 + ∑ j : V, |(M *ᵥ x) j|
    have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ => abs_nonneg _)
    have big (i : V) : 0 < K + (M *ᵥ x) i := by
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : V => |(M *ᵥ x) j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      dsimp only [K]
      linarith only [hs, neg_le_abs ((M *ᵥ x) i)]
    refine ⟨fun i => K * y i + 1 * x i, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i = d
      · subst i
        simpa [hxd] using mul_pos hK hyd
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hK.le (hy i))
          (mul_pos zero_lt_one (hx i hi))
    · rw [comb K 1 y x i, one_mul]
      have pos (hp : 0 < (M *ᵥ y) i) : 0 < K * (M *ᵥ y) i + (M *ᵥ x) i := by
        have hone : (1 : ℤ) ≤ (M *ᵥ y) i := by omega
        have hprod := mul_le_mul_of_nonneg_left hone hK.le
        simp only [mul_one] at hprod
        exact (big i).trans_le (add_le_add_right hprod _)
      by_cases hi : i = d
      · subst i
        rcases hyhead with hp | ⟨he, hc⟩
        · exact pos hp
        · simpa [he] using hc
      · exact pos (hyoff i hi)
```
