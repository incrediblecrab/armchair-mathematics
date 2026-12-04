```lean
namespace GuardPressure

private theorem guard_cut {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool)
    (budget : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (V B G : Finset I) (i : I) (hBV : B ⊆ V) (hGV : G ⊆ V)
    (hBG : Disjoint B G) (hi : i ∈ G)
    (cert : ∀ X ⊆ V, B ⊆ X → Disjoint X G → f X = true)
    (blocked : f (insert i B) = false) :
    ∃ K : Finset I, K.card ≤ G.card ∧
      ∀ X ⊆ V, insert i B ⊆ X → Disjoint X K → f X = false := by
  classical
  let Q := insert i B
  let D (X : Finset I) := X.filter fun j => f (X.erase j) = true
  let U (X : Finset I) := Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true
  have caps (X : Finset I) (hf : f X = false) (hd : i ∈ D X) :
      (D X).card ≤ 1 ∧ (U X).card ≤ 1 := by
    have hp := Finset.card_pos.mpr (show (D X).Nonempty from ⟨i, hd⟩)
    have h := budget X hf
    change (U X).card + 2 * (D X).card ≤ 3 at h
    omega
  have hiQ : i ∈ Q := Finset.mem_insert_self _ _
  have hQV : Q ⊆ V := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hb
    · exact hGV hi
    · exact hBV hb
  let clean (Y : Finset I) := ∀ j ∈ Y, j ∈ G → j = i
  have drop (Y : Finset I) (hv : Y ⊆ V) (hq : Q ⊆ Y) (hc : clean Y) : i ∈ D Y := by
    refine Finset.mem_filter.mpr ⟨hq hiQ, cert _ ((Finset.erase_subset _ _).trans hv) ?_ ?_⟩
    · intro k hk
      refine Finset.mem_erase.mpr ⟨?_, hq (Finset.mem_insert_of_mem hk)⟩
      intro e
      exact Finset.disjoint_left.mp hBG hk (e ▸ hi)
    · apply Finset.disjoint_left.mpr
      intro k hk hg
      exact (Finset.mem_erase.mp hk).1 (hc k (Finset.mem_erase.mp hk).2 hg)
  let S := V.powerset.filter fun Y => Q ⊆ Y ∧ clean Y ∧ f Y = false
  have hQS : Q ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQV, fun _ h => h, ?_, blocked⟩
    intro j hj hg
    rcases Finset.mem_insert.mp hj with h | hb
    · exact h
    · exact False.elim (Finset.disjoint_left.mp hBG hb hg)
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image S Finset.card ⟨Q, hQS⟩
  obtain ⟨hMV', hQM, hclean, hfalse⟩ := Finset.mem_filter.mp hM
  have hMV := Finset.mem_powerset.mp hMV'
  have hcapM := caps M hfalse (drop M hMV hQM hclean)
  let K := V \ M
  have hK : K ⊆ G.erase i ∪ U M := by
    intro j hj
    obtain ⟨hv, hm⟩ := Finset.mem_sdiff.mp hj
    by_cases hg : j ∈ G
    · apply Finset.mem_union_left
      refine Finset.mem_erase.mpr ⟨?_, hg⟩
      rintro rfl
      exact hm (hQM hiQ)
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ?_⟩
      cases he : f (insert j M) with
      | true => rfl
      | false =>
        have hs : insert j M ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
            hQM.trans (Finset.subset_insert _ _), ?_, he⟩
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact hv
            · exact hMV ha
          · intro a ha haG
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact False.elim (hg haG)
            · exact hclean a ha haG
        have hbad : M.card + 1 ≤ M.card := by simpa [hm] using hmax _ hs
        omega
  refine ⟨K, ?_, ?_⟩
  · have h₁ := Finset.card_le_card hK
    have h₂ := Finset.card_union_le (G.erase i) (U M)
    have h₃ := Finset.card_erase_of_mem hi
    have h₄ := Finset.card_pos.mpr (show G.Nonempty from ⟨i, hi⟩)
    omega
  · intro X hXV hQX hXK
    have hXM : X ⊆ M := by
      intro a ha
      by_contra hn
      exact Finset.disjoint_left.mp hXK ha (Finset.mem_sdiff.mpr ⟨hXV ha, hn⟩)
    let R := M.powerset.filter fun Y => X ⊆ Y ∧ f Y = false
    have hmR : M ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), hXM, hfalse⟩
    obtain ⟨Y, hY, hmin⟩ := Finset.exists_min_image R Finset.card ⟨M, hmR⟩
    obtain ⟨hYM', hXY, hfy⟩ := Finset.mem_filter.mp hY
    have hYM := Finset.mem_powerset.mp hYM'
    by_cases hyx : Y ⊆ X
    · rwa [Finset.Subset.antisymm hXY hyx]
    · have ex : ∃ j ∈ Y, j ∉ X := by
        by_contra! h
        exact hyx h
      obtain ⟨j, hj, hjX⟩ := ex
      have hd := drop Y (hYM.trans hMV) (hQX.trans hXY)
        (fun a ha hg => hclean a (hYM ha) hg)
      have hd₁ := (caps Y hfy hd).1
      have hfdel : f (Y.erase j) = true := by
        cases he : f (Y.erase j) with
        | true => rfl
        | false =>
          have hr : Y.erase j ∈ R := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              ((Finset.erase_subset _ _).trans hYM), ?_, he⟩
            intro a ha
            exact Finset.mem_erase.mpr ⟨fun e => hjX (e ▸ ha), hXY ha⟩
          have hle := hmin _ hr
          have hlt := Finset.card_lt_card (Finset.erase_ssubset hj)
          omega
      have hjD : j ∈ D Y := Finset.mem_filter.mpr ⟨hj, hfdel⟩
      have eji : j = i := Finset.card_le_one.mp hd₁ j hjD i hd
      exact False.elim (hjX (eji ▸ hQX hiQ))

/-- Each blocking guard forces high total negative incidence on the anchor and
that guard, even for an overlapping fractional packing and on a restricted face. -/
theorem guard_column_pressure {I J : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool)
    (budget : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (V B G : Finset I) (i : I) (hBV : B ⊆ V) (hGV : G ⊆ V)
    (hBG : Disjoint B G) (hi : i ∈ G)
    (cert : ∀ X ⊆ V, B ⊆ X → Disjoint X G → f X = true)
    (blocked : f (insert i B) = false)
    (A : Finset J) (pos neg : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ A, 0 ≤ w j)
    (load : ∀ k : I, (∑ j ∈ A, if k ∈ pos j then w j else 0) ≤ 1)
    (hpos : ∀ j ∈ A, pos j ⊆ V)
    (hdis : ∀ j ∈ A, Disjoint (pos j) (neg j))
    (pack : ∀ j ∈ A, ∀ X ⊆ V, pos j ⊆ X → Disjoint X (neg j) → f X = true) :
    (∑ j ∈ A, w j) ≤ (G.card : ℝ) +
      ∑ k ∈ insert i B, ∑ j ∈ A, if k ∈ neg j then w j else 0 := by
  classical
  obtain ⟨K, hsize, cut⟩ := guard_cut f budget V B G i hBV hGV hBG hi cert blocked
  let Q := insert i B
  have hit (j : J) (hj : j ∈ A) :
      (∃ k ∈ K, k ∈ pos j) ∨ (∃ k ∈ Q, k ∈ neg j) := by
    by_contra! hn
    let X := Q ∪ pos j
    have hXV : X ⊆ V := by
      intro k hk
      rcases Finset.mem_union.mp hk with h | h
      · rcases Finset.mem_insert.mp h with rfl | hb
        · exact hGV hi
        · exact hBV hb
      · exact hpos j hj h
    have hacc := pack j hj X hXV (Finset.subset_union_right) (by
      apply Finset.disjoint_left.mpr
      intro k hk hg
      rcases Finset.mem_union.mp hk with h | h
      · exact hn.2 k h hg
      · exact Finset.disjoint_left.mp (hdis j hj) h hg)
    -- Only the positive part of the tested term needs to avoid the cut.
    -- If the cut supplied by `guard_cut` contains a pinned coordinate, its
    -- rejecting-interval conclusion alone would be vacuous.
    have hQK : Disjoint Q K := by
      by_contra h
      obtain ⟨k, hkQ, hkK⟩ := Finset.not_disjoint_iff.mp h
      by_cases hp : k ∈ pos j
      · exact hn.1 k hkK hp
      · exact False.elim (by
          classical
          exact (by
            have := blocked
            grind))
    have hrej := cut X hXV Finset.subset_union_left (by
      apply Finset.disjoint_left.mpr
      intro k hk hK
      rcases Finset.mem_union.mp hk with h | h
      · exact Finset.disjoint_left.mp hQK h hK
      · exact hn.1 k hK h)
    simp_all
  have per (j : J) (hj : j ∈ A) :
      w j ≤ (∑ k ∈ K, if k ∈ pos j then w j else 0) +
        ∑ k ∈ Q, if k ∈ neg j then w j else 0 := by
    have nn (T : Finset I) (k : I) : 0 ≤ (if k ∈ T then w j else 0) := by
      split <;> first | exact hw j hj | exact le_rfl
    have one (S T : Finset I) (h : ∃ k ∈ S, k ∈ T) :
        w j ≤ ∑ k ∈ S, if k ∈ T then w j else 0 := by
      obtain ⟨k, hk, ht⟩ := h
      simpa only [if_pos ht] using Finset.single_le_sum (fun a (_ : a ∈ S) => nn T a) hk
    rcases hit j hj with h | h
    · exact le_add_of_le_of_nonneg (one K (pos j) h) (Finset.sum_nonneg fun k _ => nn _ k)
    · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => nn _ k) (one Q (neg j) h)
  calc
    (∑ j ∈ A, w j) ≤ ∑ j ∈ A, ((∑ k ∈ K, if k ∈ pos j then w j else 0) +
        ∑ k ∈ Q, if k ∈ neg j then w j else 0) := Finset.sum_le_sum per
    _ = (∑ k ∈ K, ∑ j ∈ A, if k ∈ pos j then w j else 0) +
        ∑ k ∈ Q, ∑ j ∈ A, if k ∈ neg j then w j else 0 := by
      rw [Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_comm
    _ ≤ (∑ _k ∈ K, (1 : ℝ)) +
        ∑ k ∈ Q, ∑ j ∈ A, if k ∈ neg j then w j else 0 :=
      add_le_add_right (Finset.sum_le_sum fun k _ => load k) _
    _ ≤ _ := by
      simpa [Q] using add_le_add_right (show (K.card : ℝ) ≤ (G.card : ℝ) by exact_mod_cast hsize)
        (∑ k ∈ Q, ∑ j ∈ A, if k ∈ neg j then w j else 0)

end GuardPressure
```
