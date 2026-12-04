```lean
namespace SlabTrace

-- Color in reverse order of finishing time. Only neighbors still present
-- when a trace ends have to be packed together.
theorem color_by_finish {I : Type*} (A : Finset I) (finish : I → ℝ)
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

-- Witness production at the earlier right endpoint. No global packing
-- assumption on the projection to V is needed.
theorem later_trace_witness {X V I : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    (v : X → V) (t : X → ℝ) (label : X → I) (L R : I → ℝ) (r : ℝ)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (span : ∀ x, L (label x) ≤ t x ∧ t x ≤ R (label x))
    (thin : ∀ x y, label x = label y → dist (v x) (v y) ≤ r)
    (dense : ∀ i T, L i ≤ T → T ≤ R i → ∃ z, label z = i ∧ |t z - T| ≤ r)
    (i j : I) (order : R i ≤ R j)
    (p x y : X) (hp : label p = i) (hx : label x = i) (hy : label y = j)
    (atEnd : |t p - R i| ≤ r) (close : dist x y < 2*r) :
    ∃ z, label z = j ∧ |t z - t p| ≤ 4*r ∧ dist (v z) (v p) ≤ 4*r := by
  have a := (span x).2
  have b := (span y).1
  have c := (span y).2
  rw [hx] at a
  rw [hy] at b c
  obtain ⟨lo, _⟩ := abs_le.mp (ht x y)
  let T := max (R i) (L j)
  have TR : T ≤ R j := max_le order (b.trans c)
  obtain ⟨z, hz, htime⟩ := dense j T (le_max_right ..) TR
  have Tlo : R i ≤ T := le_max_left .. 
  have Thi : T ≤ R i + 2*r := by
    have hr : 0 < 2*r := dist_nonneg.trans_lt close
    exact max_le (by linarith) (by linarith)
  refine ⟨z, hz, ?_, ?_⟩
  · obtain ⟨u, w⟩ := abs_le.mp htime
    obtain ⟨s, q⟩ := abs_le.mp atEnd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hzy := thin z y (hz.trans hy.symm)
    have hxp := thin x p (hx.trans hp.symm)
    have hxy := hv y x
    rw [dist_comm y x] at hxy
    linarith only [dist_triangle (v z) (v y) (v p), dist_triangle (v y) (v x) (v p),
      hzy, hxp, hxy, close]

end SlabTrace
```
