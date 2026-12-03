```lean
namespace MaxArcInsertion

def dot {V : Type} [Fintype V] (f g : V → ℚ) : ℚ := ∑ i, f i * g i

theorem dot_pos {V : Type} [Fintype V] {b h : V → ℚ}
    (hb : ∀ i, 0 ≤ b i) (hb' : ∃ i, 0 < b i) (hh : ∀ i, 0 < h i) :
    0 < dot b h := by
  obtain ⟨i, hi⟩ := hb'
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hb j) (hh j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hh i)⟩

theorem positive_test {V : Type} [Fintype V] (k : V → ℚ) :
    (∃ h : V → ℚ, (∀ i, 0 < h i) ∧ 0 < dot k h) ↔ ∃ j, 0 < k j := by
  classical
  constructor
  · rintro ⟨h, hh, hs⟩
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos
      (fun i (_ : i ∈ (Finset.univ : Finset V)) => mul_nonpos_of_nonpos_of_nonneg
        (hn i) (hh i).le))) hs
  · rintro ⟨j, hj⟩
    let m : ℚ := |∑ i, k i| + 1
    have hm : 0 < m := by dsimp [m]; positivity
    let g (i : V) := k j + if i = j then m else 0
    refine ⟨g, fun i => ?_, ?_⟩
    · by_cases hi : i = j <;> simp [g, hi] <;> linarith
    · have he : dot k g = ((∑ i, k i) + m) * k j := by
        simp [dot, g, mul_add, mul_ite, Finset.sum_add_distrib, ← Finset.sum_mul] <;> ring
      rw [he]
      apply mul_pos _ hj
      dsimp [m]
      linarith [neg_le_abs (∑ i, k i)]

theorem normalized_test {V : Type} [Fintype V] (b d : V → ℚ) (a t : ℚ)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∃ i, 0 < b i) :
    (∃ h : V → ℚ, (∀ i, 0 < h i) ∧ dot b h = a ∧ 0 < t + dot d h) ↔
      0 < a ∧ ∃ j, 0 < t * b j + a * d j := by
  classical
  let k (i : V) := t * b i + a * d i
  have expand (h : V → ℚ) : dot k h = t * dot b h + a * dot d h := by
    simp only [dot, k, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have scale (f h : V → ℚ) (s : ℚ) :
      dot f (fun i => s * h i) = s * dot f h := by
    simp only [dot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · rintro ⟨h, hh, he, ht⟩
    have ha := dot_pos hb hb' hh
    rw [he] at ha
    refine ⟨ha, (positive_test k).mp ⟨h, hh, ?_⟩⟩
    rw [expand, he]
    nlinarith [mul_pos ha ht]
  · rintro ⟨ha, hj⟩
    obtain ⟨g, hg, hk⟩ := (positive_test k).mpr hj
    have hbg := dot_pos hb hb' hg
    let s := a / dot b g
    have hs : 0 < s := div_pos ha hbg
    have he : dot b (fun i => s * g i) = a := by
      rw [scale]
      exact div_mul_cancel₀ _ hbg.ne'
    refine ⟨fun i => s * g i, fun i => mul_pos hs (hg i), he, ?_⟩
    have hk' : 0 < dot k (fun i => s * g i) := by
      rw [scale]
      exact mul_pos hs hk
    rw [expand, he] at hk'
    exact (mul_pos_iff_of_pos_left ha).mp (by nlinarith : 0 < a * (t + dot d (fun i => s * g i)))

end MaxArcInsertion
```
