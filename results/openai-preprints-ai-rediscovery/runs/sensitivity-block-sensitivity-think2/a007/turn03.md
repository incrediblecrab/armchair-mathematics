```lean
namespace GuardPressure

set_option maxHeartbeats 2000000 in
theorem guard_cut_disjoint {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool)
    (budget : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (V B G : Finset I) (i : I) (hBV : B ⊆ V) (hGV : G ⊆ V)
    (hBG : Disjoint B G) (hi : i ∈ G)
    (cert : ∀ X ⊆ V, B ⊆ X → Disjoint X G → f X = true)
    (blocked : f (insert i B) = false) :
    ∃ K : Finset I, Disjoint (insert i B) K ∧ K ⊆ V ∧
      (K \ G).card ≤ 1 ∧ K.card ≤ G.card ∧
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
      exact Finset.disjoint_left.mp hBG hk (by simpa only [e] using hi)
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
  have hUM := (caps M hfalse (drop M hMV hQM hclean)).2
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
  have hsmall : K \ G ⊆ U M := by
    intro j hj
    obtain ⟨hk, hg⟩ := Finset.mem_sdiff.mp hj
    exact (Finset.mem_union.mp (hK hk)).resolve_left
      (fun he => hg (Finset.mem_erase.mp he).2)
  refine ⟨K, Finset.disjoint_left.mpr ?_, fun _ hk => (Finset.mem_sdiff.mp hk).1,
    (Finset.card_le_card hsmall).trans hUM, ?_, ?_⟩
  · intro a ha hk
    exact (Finset.mem_sdiff.mp hk).2 (hQM ha)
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
        exact hyx (fun a ha => h a ha)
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
      exact False.elim (hjX (by simpa only [eji] using hQX hiQ))

private theorem certificate_conflict {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (V Q K B G : Finset I)
    (hQV : Q ⊆ V) (hBV : B ⊆ V) (hQK : Disjoint Q K) (hBG : Disjoint B G)
    (rej : ∀ X ⊆ V, Q ⊆ X → Disjoint X K → f X = false)
    (acc : ∀ X ⊆ V, B ⊆ X → Disjoint X G → f X = true) :
    (∃ k ∈ K, k ∈ B) ∨ (∃ k ∈ Q, k ∈ G) := by
  classical
  by_contra! h
  have hv : Q ∪ B ⊆ V := Finset.union_subset hQV hBV
  have hr := rej (Q ∪ B) hv Finset.subset_union_left (by
    apply Finset.disjoint_left.mpr
    intro k hk hK
    rcases Finset.mem_union.mp hk with hq | hb
    · exact Finset.disjoint_left.mp hQK hq hK
    · exact h.1 k hK hb)
  have ha := acc (Q ∪ B) hv Finset.subset_union_right (by
    apply Finset.disjoint_left.mpr
    intro k hk hG
    rcases Finset.mem_union.mp hk with hq | hb
    · exact h.2 k hq hG
    · exact Finset.disjoint_left.mp hBG hb hG)
  rw [ha] at hr
  cases hr

set_option maxHeartbeats 2000000 in
private theorem charge {I J : Type} [DecidableEq I]
    (K Q : Finset I) (A : Finset J) (pos neg : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ A, 0 ≤ w j)
    (load : ∀ k : I, (∑ j ∈ A, if k ∈ pos j then w j else 0) ≤ 1)
    (hit : ∀ j ∈ A, (∃ k ∈ K, k ∈ pos j) ∨ (∃ k ∈ Q, k ∈ neg j)) :
    (∑ j ∈ A, w j) ≤ (K.card : ℝ) +
      ∑ k ∈ Q, ∑ j ∈ A, if k ∈ neg j then w j else 0 := by
  classical
  let col (S : J → Finset I) (j : J) (k : I) : ℝ := if k ∈ S j then w j else 0
  have nn (S : J → Finset I) (j : J) (hj : j ∈ A) (k : I) : 0 ≤ col S j k := by
    dsimp only [col]
    split <;> first | exact hw j hj | exact le_rfl
  have one (T : Finset I) (S : J → Finset I) (j : J) (hj : j ∈ A)
      (h : ∃ k ∈ T, k ∈ S j) : w j ≤ ∑ k ∈ T, col S j k := by
    obtain ⟨k, hk, hs⟩ := h
    have he : col S j k = w j := by simp only [col, if_pos hs]
    rw [← he]
    exact Finset.single_le_sum (fun a (_ : a ∈ T) => nn S j hj a) hk
  have per (j : J) (hj : j ∈ A) :
      w j ≤ (∑ k ∈ K, col pos j k) + ∑ k ∈ Q, col neg j k := by
    rcases hit j hj with h | h
    · exact le_add_of_le_of_nonneg (one K pos j hj h)
        (Finset.sum_nonneg fun k _ => nn neg j hj k)
    · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => nn pos j hj k)
        (one Q neg j hj h)
  have pos_cap : (∑ k ∈ K, ∑ j ∈ A, col pos j k) ≤ (K.card : ℝ) := by
    calc
      _ ≤ ∑ _k ∈ K, (1 : ℝ) := Finset.sum_le_sum fun k _ => load k
      _ = _ := by simp
  calc
    (∑ j ∈ A, w j) ≤ ∑ j ∈ A, ((∑ k ∈ K, col pos j k) +
        ∑ k ∈ Q, col neg j k) := Finset.sum_le_sum per
    _ = (∑ j ∈ A, ∑ k ∈ K, col pos j k) +
        ∑ j ∈ A, ∑ k ∈ Q, col neg j k := Finset.sum_add_distrib
    _ = (∑ k ∈ K, ∑ j ∈ A, col pos j k) +
        ∑ k ∈ Q, ∑ j ∈ A, col neg j k :=
      congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    _ ≤ _ := add_le_add pos_cap le_rfl

set_option maxHeartbeats 2000000 in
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
  obtain ⟨K, hd, _, _, hsize, cut⟩ :=
    guard_cut_disjoint f budget V B G i hBV hGV hBG hi cert blocked
  have hv : insert i B ⊆ V := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hb
    · exact hGV hi
    · exact hBV hb
  have charged := charge K (insert i B) A pos neg w hw load (fun j hj =>
    certificate_conflict f V (insert i B) K (pos j) (neg j)
      hv (hpos j hj) hd (hdis j hj) cut (pack j hj))
  have hs : (K.card : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hsize
  exact charged.trans (add_le_add hs le_rfl)

end GuardPressure
```
