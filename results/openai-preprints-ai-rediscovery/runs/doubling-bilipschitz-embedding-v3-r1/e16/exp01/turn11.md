```lean
namespace SlabTrace

-- The short-edge threshold e and the vertical diameter R are independent.
-- This permits a vertical chain bound with any finite constant R/e.
theorem finish_coloring {I : Type*} (A : Finset I) (finish : I → ℝ)
    (E : I → I → Prop) (symmE : ∀ i j, E i j → E j i) (K : ℕ)
    (pack : ∀ i ∈ A, ∀ B : Finset I, B ⊆ A →
      (∀ j ∈ B, finish i ≤ finish j ∧ E i j) → B.card ≤ K) :
    ∃ c : I → Fin (K+1), ∀ i ∈ A, ∀ j ∈ A, i ≠ j → E i j → c i ≠ c j := by
  classical
  have aux (n : ℕ) : ∀ B : Finset I, B ⊆ A → B.card ≤ n →
      ∃ c : I → Fin (K+1), ∀ i ∈ B, ∀ j ∈ B, i ≠ j → E i j → c i ≠ c j := by
    induction n with
    | zero =>
      intro B _ hn
      have he : B = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => 0, by simp [he]⟩
    | succ n ih =>
      intro B hBA hn
      by_cases he : B.Nonempty
      · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image B finish he
        let B' := B.erase i
        have hsub : B' ⊆ B := Finset.erase_subset _ _
        have hcard : B'.card ≤ n := by
          dsimp [B']
          rw [Finset.card_erase_of_mem hi]
          omega
        obtain ⟨c, hc⟩ := ih B' (fun j hj => hBA (hsub hj)) hcard
        let N := B'.filter (E i)
        have hN : N.card ≤ K := by
          apply pack i (hBA hi) N
          · intro j hj
            exact hBA (hsub (Finset.mem_filter.mp hj).1)
          · intro j hj
            obtain ⟨hB', hij⟩ := Finset.mem_filter.mp hj
            exact ⟨hmin j (hsub hB'), hij⟩
        have fresh : ∃ t : Fin (K+1), t ∉ N.image c := by
          by_contra! h
          have hle : (Finset.univ : Finset (Fin (K+1))).card ≤ (N.image c).card :=
            Finset.card_le_card (fun t _ => h t)
          have hu := Finset.card_image_le (s := N) (f := c)
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨t, ht⟩ := fresh
        have diff (j : I) (hj : j ∈ B) (hne : j ≠ i) (hij : E i j) : t ≠ c j := by
          intro h
          apply ht
          exact Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hj⟩, hij⟩, h.symm⟩
        refine ⟨fun j => if j = i then t else c j, ?_⟩
        intro u hu v hv huv hev
        by_cases hui : u = i
        · subst u
          simpa [Ne.symm huv] using diff v hv (Ne.symm huv) hev
        by_cases hvi : v = i
        · subst v
          simpa [hui] using Ne.symm (diff u hu hui (symmE u i hev))
        simpa [hui, hvi] using hc u (Finset.mem_erase.mpr ⟨hui, hu⟩)
          v (Finset.mem_erase.mpr ⟨hvi, hv⟩) huv hev
      · have hb : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
        exact ⟨fun _ => 0, by simp [hb]⟩
  exact aux A.card A (fun _ h => h) le_rfl

theorem thin_slab_color {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    {V : Type*} [PseudoMetricSpace V] (v : S → V) (t : S → ℝ)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (hadd : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (e R : ℝ) (he : 0 < e) (hR : e ≤ R)
    (n : ℕ) (hn : 18*R < (2:ℝ)^n*(e/2))
    (tag : S → S)
    (thin : ∀ x y, tag x = tag y → dist (v x) (v y) ≤ R)
    (short : ∀ x y, dist x y < e → tag x = tag y)
    (endpt : ∀ x, tag (tag x) = tag x ∧ t x ≤ t (tag x))
    (cross : ∀ x T, t x ≤ T → T ≤ t (tag x) →
      ∃ z, tag z = tag x ∧ |t z - T| < e) :
    ∃ c : S → Fin (b^n+1),
      (∀ x y, dist x y < e → c x = c y) ∧
      ∀ x y, 2*R ≤ dist x y → dist x y < 8*R →
        |t x - t y| < dist x y/2 → c x ≠ c y := by
  classical
  let A := Finset.univ.image tag
  have belongs (x : S) : tag x ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have fixed (i : S) (hi : i ∈ A) : tag i = i := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact (endpt x).1
  let E (i j : S) := ∃ x y : S, tag x = i ∧ tag y = j ∧ dist x y < 8*R
  have symmE (i j : S) (h : E i j) : E j i := by
    obtain ⟨x, y, hx, hy, near⟩ := h
    exact ⟨y, x, hy, hx, by rwa [dist_comm]⟩
  have pack (i : S) (hi : i ∈ A) (B : Finset S) (_hB : B ⊆ A)
      (later : ∀ j ∈ B, t i ≤ t j ∧ E i j) : B.card ≤ b^n := by
    have witness (j : S) (hj : j ∈ B) : ∃ z, tag z = j ∧ dist z i ≤ 18*R := by
      obtain ⟨ord, x, y, hx, hy, near⟩ := later j hj
      have tx := (endpt x).2
      rw [hx] at tx
      have time : ∃ z, tag z = j ∧ |t z - t i| ≤ 8*R := by
        by_cases h : t y ≤ t i
        · obtain ⟨z, hz, hzt⟩ := cross y (t i) h (hy ▸ ord)
          exact ⟨z, hz.trans hy, by linarith⟩
        · refine ⟨y, hy, ?_⟩
          rw [abs_of_nonneg (by linarith : 0 ≤ t y - t i)]
          linarith only [(abs_le.mp (ht x y)).1, tx, near]
      obtain ⟨z, hz, hzt⟩ := time
      refine ⟨z, hz, ?_⟩
      have hzy := thin z y (hz.trans hy.symm)
      have hxi := thin x i (hx.trans (fixed i hi).symm)
      have hyx := hv y x
      rw [dist_comm y x] at hyx
      linarith only [hzt, hadd z i, hzy, hxi, hyx, near,
        dist_triangle (v z) (v y) (v i), dist_triangle (v y) (v x) (v i)]
    let w (j : S) := if hj : j ∈ B then Classical.choose (witness j hj) else i
    have hw (j : S) (hj : j ∈ B) : tag (w j) = j ∧ dist (w j) i ≤ 18*R := by
      simpa [w, hj] using Classical.choose_spec (witness j hj)
    apply prism_pack_labels hb w (e/2) (by positivity) n i B
    · intro j hj
      exact (hw j hj).2.trans_lt hn
    · intro j hj k hk hjk
      by_contra! h
      have eqt := short (w j) (w k) (by linarith only [h])
      exact hjk ((hw j hj).1.symm.trans (eqt.trans (hw k hk).1))
  obtain ⟨color, proper⟩ := finish_coloring A t E symmE (b^n) pack
  refine ⟨fun x => color (tag x), fun x y h => congrArg color (short x y h), ?_⟩
  intro x y lo hi htime
  have hne : tag x ≠ tag y := by
    intro eqt
    linarith only [thin x y eqt, hadd x y, htime, lo]
  exact proper _ (belongs x) _ (belongs y) hne ⟨x, y, rfl, rfl, hi⟩

end SlabTrace
```
