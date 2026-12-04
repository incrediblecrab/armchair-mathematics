```lean
open scoped BigOperators

/-- Exclusive filters can destroy cliques without inflating the edge budget.
Take `F` to consist of singletons, edges, and cliques of the order to be removed.
A filter on `B i` can, for example, select an independent subset of a link.
If every vertex has total retention `p`, an uncovered test set of size `k`
contributes exactly its independent-sampling weight `p^k`, while a test set
meeting any mask at least twice contributes zero. The weights may be signed. -/
open Classical in
theorem exclusive_filter_score
    {V L A : Type*} [DecidableEq V] [DecidableEq L] [Fintype A] [Nonempty A]
    (W : Finset V) (F : Finset (Finset V)) (J : Finset L)
    (B : L → Finset V) (T : L → A → Finset V)
    (μ : L → A → ℝ) (q : L → V → ℝ) (p : ℝ)
    (hW : ∀ s ∈ F, s ⊆ W)
    (hμ : ∀ i a, 0 ≤ μ i a) (htotal : ∀ i, ∑ a, μ i a = 1)
    (hmarg : ∀ i v, v ∈ B i →
      (∑ a, if v ∈ T i a then μ i a else 0) = q i v)
    (hskip : ∀ i v, v ∉ B i → q i v = 1)
    (hexcl : ∀ i a s, s ∈ F → s ∩ B i ⊆ T i a → (s ∩ B i).card ≤ 1)
    (hunif : ∀ v ∈ W, (∏ i ∈ J, q i v) = p)
    (w : Finset V → ℝ) :
    ∃ U ⊆ W, (∀ i ∈ J, ∃ a, U ∩ B i ⊆ T i a) ∧
      (∑ s ∈ F, w s * (if ∀ i ∈ J, (s ∩ B i).card ≤ 1 then p ^ s.card else 0)) ≤
        ∑ s ∈ F, if s ⊆ U then w s else 0 := by
  classical
  let fac (i : L) (s : Finset V) : ℝ :=
    if (s ∩ B i).card ≤ 1 then ∏ v ∈ s, q i v else 0
  have hfac (i : L) (s : Finset V) (hs : s ∈ F) :
      (∑ a, if s ∩ B i ⊆ T i a then μ i a else 0) = fac i s := by
    by_cases h : (s ∩ B i).card ≤ 1
    · simp only [fac, if_pos h]
      have hprod : (∏ v ∈ s ∩ B i, q i v) = ∏ v ∈ s, q i v :=
        Finset.prod_subset (fun _ hv => (Finset.mem_inter.mp hv).1)
          (fun v hvs hout => hskip i v (fun hv => hout (Finset.mem_inter.mpr ⟨hvs, hv⟩)))
      rw [← hprod]
      by_cases he : s ∩ B i = ∅
      · simpa [he] using htotal i
      · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show (s ∩ B i).card = 1 by omega)
        have hvB : v ∈ B i :=
          (Finset.mem_inter.mp (show v ∈ s ∩ B i by simp [hv])).2
        simpa [hv] using hmarg i v hvB
    · have hn (a : A) : ¬ s ∩ B i ⊆ T i a := fun ha => h (hexcl i a s hs ha)
      simp [fac, h, hn]
  have aux (I : Finset L) : ∀ b : Finset V → ℝ,
      ∃ U ⊆ W, (∀ i ∈ I, ∃ a, U ∩ B i ⊆ T i a) ∧
        (∑ s ∈ F, b s * ∏ i ∈ I, fac i s) ≤
          ∑ s ∈ F, if s ⊆ U then b s else 0 := by
    induction I using Finset.induction_on with
    | empty =>
      intro b
      refine ⟨W, fun _ hv => hv, by simp, ?_⟩
      simp only [Finset.prod_empty, mul_one]
      exact le_of_eq (Finset.sum_congr rfl fun s hs => (if_pos (hW s hs)).symm)
    | @insert i I hi ih =>
      intro b
      obtain ⟨U, hUW, hc, hb⟩ := ih (fun s => b s * fac i s)
      let R (a : A) := U.filter fun v => v ∉ B i ∨ v ∈ T i a
      have hRU (a : A) : R a ⊆ U := Finset.filter_subset _ _
      have hsub (a : A) (s : Finset V) :
          s ⊆ R a ↔ s ⊆ U ∧ s ∩ B i ⊆ T i a := by
        constructor
        · intro hz
          refine ⟨fun _ hv => hRU a (hz hv), ?_⟩
          intro v hv
          obtain ⟨hvs, hvB⟩ := Finset.mem_inter.mp hv
          exact ((Finset.mem_filter.mp (hz hvs)).2).resolve_left (fun hn => hn hvB)
        · rintro ⟨hu, ht⟩ v hv
          apply Finset.mem_filter.mpr
          refine ⟨hu hv, ?_⟩
          by_cases hvB : v ∈ B i
          · exact Or.inr (ht (Finset.mem_inter.mpr ⟨hv, hvB⟩))
          · exact Or.inl hvB
      let score (a : A) : ℝ := ∑ s ∈ F, if s ⊆ R a then b s else 0
      have havg : (∑ a, μ i a * score a) =
          ∑ s ∈ F, if s ⊆ U then b s * fac i s else 0 := by
        simp only [score, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s hs
        simp only [hsub]
        by_cases hu : s ⊆ U
        · simp only [hu, true_and, if_true]
          rw [← hfac i s hs, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ht : s ∩ B i ⊆ T i a <;> simp [ht, mul_comm]
        · simp [hu]
      obtain ⟨a, _, ha⟩ :=
        Finset.exists_max_image (Finset.univ : Finset A) score Finset.univ_nonempty
      refine ⟨R a, fun _ hv => hUW (hRU a hv), ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with he | hj
        · subst j
          exact ⟨a, ((hsub a (R a)).mp (fun _ hv => hv)).2⟩
        · obtain ⟨z, hz⟩ := hc j hj
          exact ⟨z, fun _ hv => hz (Finset.mem_inter.mpr
            ⟨hRU a (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩)⟩
      · calc
          (∑ s ∈ F, b s * ∏ j ∈ insert i I, fac j s) =
              ∑ s ∈ F, (b s * fac i s) * ∏ j ∈ I, fac j s := by
                simp only [Finset.prod_insert hi, mul_assoc]
          _ ≤ _ := hb
          _ = ∑ z, μ i z * score z := havg.symm
          _ ≤ ∑ z, μ i z * score a := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (ha z (Finset.mem_univ z)) (hμ i z)
          _ = score a := by rw [← Finset.sum_mul, htotal, one_mul]
  have hcollapse (s : Finset V) (hs : s ∈ F) :
      (∏ i ∈ J, fac i s) =
        (if ∀ i ∈ J, (s ∩ B i).card ≤ 1 then p ^ s.card else 0) := by
    by_cases hg : ∀ i ∈ J, (s ∩ B i).card ≤ 1
    · rw [if_pos hg]
      calc
        (∏ i ∈ J, fac i s) = ∏ i ∈ J, ∏ v ∈ s, q i v :=
          Finset.prod_congr rfl fun i hi => by simp [fac, hg i hi]
        _ = ∏ v ∈ s, ∏ i ∈ J, q i v := Finset.prod_comm
        _ = ∏ _v ∈ s, p := Finset.prod_congr rfl fun v hv => hunif v (hW s hs hv)
        _ = p ^ s.card := by simp
    · rw [if_neg hg]
      push_neg at hg
      obtain ⟨i, hi, hlt⟩ := hg
      exact Finset.prod_eq_zero hi (by simp [fac, not_le.mpr hlt])
  obtain ⟨U, hU, hc, hw⟩ := aux J w
  refine ⟨U, hU, hc, le_trans (le_of_eq ?_) hw⟩
  exact Finset.sum_congr rfl fun s hs => congrArg (w s * ·) (hcollapse s hs).symm
```
