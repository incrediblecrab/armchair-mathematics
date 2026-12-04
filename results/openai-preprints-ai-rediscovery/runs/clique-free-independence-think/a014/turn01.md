```lean
/-- A simultaneous weighted cover at every coverage threshold. In a link, take
`book` to enumerate its independent sets and `w` to be the neighbor occupation
weights. Every independent set then has weight at most `(j+1)/(L+1)` times
the total on vertices covered at most `j` times. In a triangle-free link this
applies, in particular, to every neighborhood in the link. -/
theorem balanced_link_cover {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Nonempty A] (book : A → Finset V)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (L : ℕ) :
    ∃ b : Fin L → A, ∀ a : A,
      (∑ v ∈ book a, ((L : ℝ) + 1) * w v /
        (((Finset.univ.filter (fun i : Fin L => v ∈ book (b i))).card : ℝ) + 1))
        ≤ ∑ v, w v := by
  classical
  let hits (b : Fin L → A) (v : V) : Finset (Fin L) :=
    Finset.univ.filter (fun i => v ∈ book (b i))
  let H : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 0
    (fun k x => x + 1 / ((k : ℝ) + 1))
  have step (k : ℕ) : H (k + 1) = H k + 1 / ((k : ℝ) + 1) := rfl
  let score (b : Fin L → A) := ∑ v, w v * H (hits b v).card
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin L → A)) score Finset.univ_nonempty
  refine ⟨b, fun a => ?_⟩
  let sw (i : Fin L) := Function.update b i a
  let gain (v : V) (i : Fin L) := H (hits (sw i) v).card - H (hits b v).card
  have change_hits (i : Fin L) (v : V) :
      hits (sw i) v = if v ∈ book a then insert i (hits b v)
        else (hits b v).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      by_cases hv : v ∈ book a <;> simp [hits, sw, hv]
    · by_cases hv : v ∈ book a <;> simp [hits, sw, Function.update, hj, hv]
  have mask (T : Finset (Fin L)) (x : ℝ) :
      (∑ i : Fin L, if i ∈ T then x else 0) = (T.card : ℝ) * x := by
    have he : Finset.univ.filter (fun i : Fin L => i ∈ T) = T := by ext; simp
    rw [← Finset.sum_filter, he]
    simp [nsmul_eq_mul]
  have point (v : V) :
      (if v ∈ book a then ((L : ℝ) + 1) / (((hits b v).card : ℝ) + 1) else 0)
        ≤ 1 + ∑ i, gain v i := by
    let T := hits b v
    by_cases hv : v ∈ book a
    · rw [if_pos hv]
      let t := 1 / ((T.card : ℝ) + 1)
      have hg (i : Fin L) : gain v i = t - (if i ∈ T then t else 0) := by
        dsimp only [gain, t, T]
        rw [change_hits, if_pos hv]
        by_cases hi : i ∈ hits b v <;> simp [hi, step] <;> ring
      simp_rw [hg]
      rw [Finset.sum_sub_distrib, mask]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change ((L : ℝ) + 1) / ((T.card : ℝ) + 1) ≤
        1 + ((L : ℝ) * t - (T.card : ℝ) * t)
      dsimp only [t]
      have hp : (0 : ℝ) < (T.card : ℝ) + 1 := by positivity
      apply le_of_eq
      field_simp [ne_of_gt hp] <;> ring
    · rw [if_neg hv]
      have hg (i : Fin L) :
          gain v i = if i ∈ T then -(1 / (T.card : ℝ)) else 0 := by
        dsimp only [gain, T]
        rw [change_hits, if_neg hv]
        by_cases hi : i ∈ hits b v
        · rw [if_pos hi]
          have he : ((hits b v).erase i).card + 1 = (hits b v).card := by
            have := Finset.card_erase_of_mem hi
            have := Finset.card_pos.mpr ⟨i, hi⟩
            omega
          have hr : (((hits b v).erase i).card : ℝ) + 1 =
              ((hits b v).card : ℝ) := by exact_mod_cast he
          have hs := step ((hits b v).erase i).card
          rw [he, hr] at hs
          linarith
        · simp [hi]
      simp_rw [hg]
      rw [mask]
      by_cases hz : (T.card : ℝ) = 0 <;> simp [hz, one_div, mul_neg]
  have no_gain (i : Fin L) : (∑ v, w v * gain v i) ≤ 0 := by
    have hi := hmax (sw i) (Finset.mem_univ _)
    simpa only [gain, mul_sub, Finset.sum_sub_distrib, sub_nonpos, score] using hi
  calc
    _ = ∑ v : V, w v *
          (if v ∈ book a then ((L : ℝ) + 1) / (((hits b v).card : ℝ) + 1)
           else 0) := by
      simp only [mul_ite, mul_zero]
      have he : Finset.univ.filter (fun v : V => v ∈ book a) = book a := by
        ext; simp
      rw [← Finset.sum_filter, he]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [hits]
      ring
    _ ≤ ∑ v, w v * (1 + ∑ i, gain v i) :=
      Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (point v) (hw v))
    _ = (∑ v, w v) + ∑ i, ∑ v, w v * gain v i := by
      simp only [mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ _ := by
      have hn : (∑ i, ∑ v, w v * gain v i) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => no_gain i)
      linarith
```
