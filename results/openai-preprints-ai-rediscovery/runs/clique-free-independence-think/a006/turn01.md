```lean
/-- A truncated obstruction to selecting low-multiplicity centers in a triangle-free
link. Every independent set of size at most `k` is charged either to an occupied
center or to an occupied neighbor, using only sets of size at most `k + 1`.

In particular, with `t = s + 1`, the two error terms in the mean-only
joint-survival lower bound already cover its positive term whenever its
emptiness threshold is at least `s + 1`. Reweighting the centers does not
remove this obstruction. -/
theorem weighted_center_selection_obstruction
    {V : Type} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A C : Finset V) (hC : C ⊆ A)
    (htri : ∀ u ∈ C, ∀ v ∈ A, ∀ w ∈ A,
      H.Adj u v → H.Adj u w → ¬ H.Adj v w)
    (weight : V → ℕ) (k t : ℕ) :
    let F := A.powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y)
    let L := F.filter (fun I => I.card ≤ k)
    let m := fun v : V => (F.filter (fun I => I.card ≤ k + 1 ∧ v ∈ I)).card
    (∑ u ∈ C, weight u) * (t * L.card) ≤
      (t * 2^(t+1)) * (∑ u ∈ C, weight u * m u) +
      2 * ∑ v ∈ A, (∑ u ∈ C.filter (fun u => H.Adj u v), weight u) * m v := by
  classical
  intro F L m
  have hf {I : Finset V} :
      I ∈ F ↔ I ⊆ A ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  let free (v : V) (I : Finset V) := ∀ w ∈ I, ¬ H.Adj v w
  have free_count (v : V) (hv : v ∈ A) :
      (L.filter (free v)).card ≤ 2 * m v := by
    let O := F.filter (fun I => I.card ≤ k + 1 ∧ v ∈ I)
    have hsub : L.filter (free v) ⊆ O ∪ O.image (fun I => I.erase v) := by
      intro I hi
      obtain ⟨hL, he⟩ := Finset.mem_filter.mp hi
      obtain ⟨hI, hk⟩ := Finset.mem_filter.mp hL
      by_cases h : v ∈ I
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨hI, by omega, h⟩))
      · obtain ⟨hA, hind⟩ := hf.mp hI
        have hins : insert v I ∈ F := by
          apply hf.mpr
          constructor
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hv
            · exact hA hz
          · intro x hx y hy
            rcases Finset.mem_insert.mp hx with rfl | hx
            · rcases Finset.mem_insert.mp hy with rfl | hy
              · simp
              · exact he y hy
            · rcases Finset.mem_insert.mp hy with rfl | hy
              · exact fun hxy => he x hx hxy.symm
              · exact hind x hx y hy
        have ho : insert v I ∈ O := by
          apply Finset.mem_filter.mpr
          refine ⟨hins, ?_, by simp⟩
          rw [Finset.card_insert_of_notMem h]
          omega
        exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨insert v I, ho, by simp [h]⟩))
    calc
      _ ≤ (O ∪ O.image (fun I => I.erase v)).card := Finset.card_le_card hsub
      _ ≤ O.card + (O.image (fun I => I.erase v)).card := Finset.card_union_le _ _
      _ ≤ O.card + O.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * m v := by change O.card + O.card = 2 * O.card; omega
  have one_center (u : V) (hu : u ∈ C) :
      t * L.card ≤ (t * 2^(t+1)) * m u +
        2 * ∑ v ∈ A.filter (H.Adj u), m v := by
    let B := A.filter (H.Adj u)
    let T (I : Finset V) := B.filter (fun v => free v I)
    let S := L.filter (fun I => (T I).card ≤ t)
    let R := (L.filter (free u)).filter (fun I => (T I).card ≤ t)
    let tile (J : Finset V) := (T J).powerset.image (fun Q => J ∪ Q)
    have htiles : S ⊆ R.biUnion tile := by
      intro I hi
      obtain ⟨hL, ht⟩ := Finset.mem_filter.mp hi
      obtain ⟨hI, hk⟩ := Finset.mem_filter.mp hL
      obtain ⟨hA, hind⟩ := hf.mp hI
      let J := I \ B
      have hJI : J ⊆ I := fun _ hz => (Finset.mem_sdiff.mp hz).1
      have hJL : J ∈ L := by
        exact Finset.mem_filter.mpr
          ⟨hf.mpr ⟨fun _ hz => hA (hJI hz),
            fun x hx y hy => hind x (hJI hx) y (hJI hy)⟩,
            (Finset.card_le_card hJI).trans hk⟩
      have hjfree : free u J := by
        intro w hw huw
        exact (Finset.mem_sdiff.mp hw).2
          (Finset.mem_filter.mpr ⟨hA (hJI hw), huw⟩)
      -- Erasing neighbors of `u` cannot unblock another neighbor of `u`.
      have heq : T J = T I := by
        ext v
        constructor
        · intro hv
          obtain ⟨hvB, hvJ⟩ := Finset.mem_filter.mp hv
          refine Finset.mem_filter.mpr ⟨hvB, ?_⟩
          intro w hw
          by_cases hwB : w ∈ B
          · obtain ⟨hvA, huv⟩ := Finset.mem_filter.mp hvB
            obtain ⟨hwA, huw⟩ := Finset.mem_filter.mp hwB
            exact htri u hu v hvA w hwA huv huw
          · exact hvJ w (Finset.mem_sdiff.mpr ⟨hw, hwB⟩)
        · intro hv
          obtain ⟨hvB, hvI⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hvB, fun w hw => hvI w (hJI hw)⟩
      have hJR : J ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hJL, hjfree⟩, by simpa only [heq] using ht⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨J, hJR, Finset.mem_image.mpr ⟨I ∩ B, Finset.mem_powerset.mpr ?_, ?_⟩⟩
      · rw [heq]
        intro v hv
        obtain ⟨hvI, hvB⟩ := Finset.mem_inter.mp hv
        exact Finset.mem_filter.mpr ⟨hvB, hind v hvI⟩
      · ext v
        simp [J] <;> tauto
    have hsmall : S.card ≤ 2^(t+1) * m u := by
      calc
        _ ≤ (R.biUnion tile).card := Finset.card_le_card htiles
        _ ≤ ∑ J ∈ R, (tile J).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _J ∈ R, 2^t := by
          apply Finset.sum_le_sum
          intro J hJ
          calc
            (tile J).card ≤ (T J).powerset.card := Finset.card_image_le
            _ = 2^(T J).card := Finset.card_powerset _
            _ ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2)
              (Finset.mem_filter.mp hJ).2
        _ = 2^t * R.card := by simp [Nat.mul_comm]
        _ ≤ 2^t * (2 * m u) := Nat.mul_le_mul_left _
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans (free_count u (hC hu)))
        _ = _ := by rw [pow_succ]; ac_rfl
    have hmarks :
        (∑ I ∈ L, (T I).card) = ∑ v ∈ B, (L.filter (free v)).card := by
      have card_sum {W : Type} (D : Finset W) : D.card = ∑ _z ∈ D, (1 : ℕ) := by simp
      simp only [T, card_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
    calc
      t * L.card = ∑ _I ∈ L, t := by simp [Nat.mul_comm]
      _ ≤ ∑ I ∈ L, ((if (T I).card ≤ t then t else 0) + (T I).card) := by
        apply Finset.sum_le_sum
        intro I _
        split <;> omega
      _ = t * S.card + ∑ I ∈ L, (T I).card := by
        rw [Finset.sum_add_distrib]
        congr 1
        calc
          _ = ∑ _I ∈ S, t := by simp only [S, Finset.sum_filter]
          _ = _ := by simp [Nat.mul_comm]
      _ ≤ t * (2^(t+1) * m u) + ∑ v ∈ B, 2 * m v := by
        rw [hmarks]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hsmall)
          (Finset.sum_le_sum fun v hv => free_count v (Finset.mem_filter.mp hv).1)
      _ = _ := by rw [← Finset.mul_sum]; simp only [B, Nat.mul_assoc]
  have swap :
      (∑ u ∈ C, weight u * ∑ v ∈ A.filter (H.Adj u), m v) =
        ∑ v ∈ A, (∑ u ∈ C.filter (fun u => H.Adj u v), weight u) * m v := by
    simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
      mul_zero, zero_mul]
    rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ C, weight u * (t * L.card) := by rw [Finset.sum_mul]
    _ ≤ ∑ u ∈ C, weight u * ((t * 2^(t+1)) * m u +
          2 * ∑ v ∈ A.filter (H.Adj u), m v) :=
      Finset.sum_le_sum fun u hu => Nat.mul_le_mul_left _ (one_center u hu)
    _ = ∑ u ∈ C, ((t * 2^(t+1)) * (weight u * m u) +
          2 * (weight u * ∑ v ∈ A.filter (H.Adj u), m v)) := by
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, swap]
```
