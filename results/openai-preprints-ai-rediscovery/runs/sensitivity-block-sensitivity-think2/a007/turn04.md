```lean
namespace FractionalGuards

set_option maxHeartbeats 2000000

private theorem guard_cut {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool)
    (budget : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (V B G : Finset I) (i : I) (hBV : B ⊆ V) (hGV : G ⊆ V)
    (hBG : Disjoint B G) (hi : i ∈ G)
    (cert : ∀ X ⊆ V, B ⊆ X → Disjoint X G → f X = true)
    (blocked : f (insert i B) = false) :
    ∃ K : Finset I, Disjoint (insert i B) K ∧ K.card ≤ G.card ∧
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
  refine ⟨K, Finset.disjoint_left.mpr ?_, ?_, ?_⟩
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

private theorem conflict {I : Type} [DecidableEq I]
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

private noncomputable def column {I J : Type} [DecidableEq I]
    (A : Finset J) (G : J → Finset I) (w : J → ℝ) (k : I) : ℝ :=
  ∑ j ∈ A, if k ∈ G j then w j else 0

private theorem charge {I J : Type} [DecidableEq I]
    (K Q : Finset I) (A : Finset J) (pos neg : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ A, 0 ≤ w j)
    (load : ∀ k : I, (∑ j ∈ A, if k ∈ pos j then w j else 0) ≤ 1)
    (hit : ∀ j ∈ A, (∃ k ∈ K, k ∈ pos j) ∨ (∃ k ∈ Q, k ∈ neg j)) :
    (∑ j ∈ A, w j) ≤ (K.card : ℝ) + ∑ k ∈ Q, column A neg w k := by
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

private theorem unguarded {I J : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool) (root : f ∅ = false)
    (budget : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (V : Finset I) (A : Finset J) (B : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ A, 0 < w j)
    (load : ∀ k : I, (∑ j ∈ A, if k ∈ B j then w j else 0) ≤ 1)
    (hB : ∀ j ∈ A, B j ⊆ V)
    (cert : ∀ j ∈ A, ∀ X ⊆ V, B j ⊆ X → f X = true) :
    (∑ j ∈ A, w j) ≤ 3 := by
  classical
  let S := V.powerset.filter fun Y => f Y = false
  have hem : ∅ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset V), root⟩
  obtain ⟨M, hm, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, hem⟩
  obtain ⟨hmV, hf⟩ := Finset.mem_filter.mp hm
  have hMV := Finset.mem_powerset.mp hmV
  let K := V \ M
  have sub : K ⊆ Finset.univ.filter (fun j => j ∉ M ∧ f (insert j M) = true) := by
    intro j hj
    obtain ⟨hv, hn⟩ := Finset.mem_sdiff.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, ?_⟩
    cases he : f (insert j M) with
    | true => rfl
    | false =>
      have hs : insert j M ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hMV), he⟩
      have bad : M.card + 1 ≤ M.card := by simpa [hn] using hmax _ hs
      omega
  have hsize : K.card ≤ 3 := by
    have h := budget M hf
    have h' := Finset.card_le_card sub
    omega
  have h := charge K ∅ A B (fun _ => ∅) w (fun j hj => (hw j hj).le) load (by
    intro j hj
    left
    by_contra! hn
    have hBM : B j ⊆ M := by
      intro k hk
      by_contra hkm
      exact hn k (Finset.mem_sdiff.mpr ⟨hB j hj hk, hkm⟩) hk
    have ha := cert j hj M hMV hBM
    rw [hf] at ha
    cases ha)
  have hc : (K.card : ℝ) ≤ 3 := by exact_mod_cast hsize
  exact (show (∑ j ∈ A, w j) ≤ (K.card : ℝ) by simpa using h).trans hc

/-- Some guarded term receives no more negative column mass on its positive
coordinates than its own number of guards. The positive supports may overlap. -/
private theorem light_term {I J : Type} [Fintype I] [DecidableEq I]
    (A : Finset J) (B G : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ A, 0 < w j)
    (load : ∀ k : I, (∑ j ∈ A, if k ∈ B j then w j else 0) ≤ 1)
    (ex : ∃ j ∈ A, G j ≠ ∅) :
    ∃ j ∈ A, G j ≠ ∅ ∧ (∑ k ∈ B j, column A G w k) ≤ ((G j).card : ℝ) := by
  classical
  let Z := column A G w
  have nz (k : I) : 0 ≤ Z k := by
    apply Finset.sum_nonneg
    intro j hj
    split <;> first | exact (hw j hj).le | exact le_rfl
  have fu (T : Finset I) : Finset.univ.filter (fun k : I => k ∈ T) = T := by
    ext k
    simp
  have balance : (∑ j ∈ A, w j * ∑ k ∈ B j, Z k) ≤
      ∑ j ∈ A, w j * ((G j).card : ℝ) := by
    calc
      _ = ∑ j ∈ A, ∑ k : I, (if k ∈ B j then w j else 0) * Z k := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.mul_sum, ite_mul, zero_mul, ← Finset.sum_filter, fu]
      _ = ∑ k : I, (∑ j ∈ A, if k ∈ B j then w j else 0) * Z k := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ ∑ k : I, Z k := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (load k) (nz k)
      _ = ∑ j ∈ A, ∑ k : I, if k ∈ G j then w j else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp [← Finset.sum_filter, fu, mul_comm]
  by_contra hn
  have bad (j : J) (hj : j ∈ A) (hg : G j ≠ ∅) :
      ((G j).card : ℝ) < ∑ k ∈ B j, Z k :=
    lt_of_not_ge (fun h => hn ⟨j, hj, hg, h⟩)
  have per (j : J) (hj : j ∈ A) :
      w j * ((G j).card : ℝ) ≤ w j * ∑ k ∈ B j, Z k := by
    by_cases hg : G j = ∅
    · simp only [hg, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (hw j hj).le (Finset.sum_nonneg fun k _ => nz k)
    · exact mul_le_mul_of_nonneg_left (bad j hj hg).le (hw j hj).le
  obtain ⟨j, hj, hg⟩ := ex
  exact (not_lt_of_ge balance) (Finset.sum_lt_sum per
    ⟨j, hj, mul_lt_mul_of_pos_left (bad j hj hg) (hw j hj)⟩)

/-- Conditioning a guard column to zero removes one guard from every term in
that column. The resulting recurrence is M(0) ≤ 3, M(r+1) ≤ M(r)+2(r+1). -/
theorem fractional_guard_bound {I J : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool) (root : f ∅ = false)
    (budget : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (r : ℕ) :
    ∀ (V : Finset I) (A : Finset J) (B G : J → Finset I) (w : J → ℝ),
      (∀ j ∈ A, 0 < w j) →
      (∀ k : I, (∑ j ∈ A, if k ∈ B j then w j else 0) ≤ 1) →
      (∀ j ∈ A, B j ⊆ V) → (∀ j ∈ A, G j ⊆ V) →
      (∀ j ∈ A, Disjoint (B j) (G j)) →
      (∀ j ∈ A, ∀ X ⊆ V, B j ⊆ X → Disjoint X (G j) → f X = true) →
      (∀ j ∈ A, ∀ i ∈ G j, f (insert i (B j)) = false) →
      (∀ j ∈ A, (G j).card ≤ r) →
      (∑ j ∈ A, w j) ≤ (r : ℝ) * ((r : ℝ) + 1) + 3 := by
  classical
  induction r with
  | zero =>
    intro V A B G w hw load hB hG hd cert blocked sizes
    have emptyG (j : J) (hj : j ∈ A) : G j = ∅ :=
      Finset.card_eq_zero.mp (by have := sizes j hj; omega)
    have h := unguarded f root budget V A B w hw load hB
      (fun j hj X hx hb => cert j hj X hx hb (by simp [emptyG j hj]))
    simpa using h
  | succ r ih =>
    intro V A B G w hw load hB hG hd cert blocked sizes
    by_cases ex : ∃ j ∈ A, G j ≠ ∅
    · obtain ⟨j, hj, hg, light⟩ := light_term A B G w hw load ex
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hg
      have hcol : column A G w i ≤ (r : ℝ) * ((r : ℝ) + 1) + 3 := by
        let A' := A.filter fun a => i ∈ G a
        let G' (a : J) := (G a).erase i
        have mem (a : J) (ha : a ∈ A') : a ∈ A ∧ i ∈ G a := Finset.mem_filter.mp ha
        change (∑ a ∈ A, if i ∈ G a then w a else 0) ≤ _
        rw [← Finset.sum_filter]
        apply ih (V.erase i) A' B G' w
        · exact fun a ha => hw a (mem a ha).1
        · intro k
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (show A' ⊆ A from Finset.filter_subset _ _) ?_) (load k)
          intro a ha _
          split <;> first | exact (hw a ha).le | exact le_rfl
        · intro a ha k hk
          refine Finset.mem_erase.mpr ⟨?_, hB a (mem a ha).1 hk⟩
          rintro rfl
          exact Finset.disjoint_left.mp (hd a (mem a ha).1) hk (mem a ha).2
        · intro a ha k hk
          obtain ⟨hne, hgk⟩ := Finset.mem_erase.mp hk
          exact Finset.mem_erase.mpr ⟨hne, hG a (mem a ha).1 hgk⟩
        · exact fun a ha => (hd a (mem a ha).1).mono_right (Finset.erase_subset _ _)
        · intro a ha X hx hb hxg
          apply cert a (mem a ha).1 X (hx.trans (Finset.erase_subset _ _)) hb
          apply Finset.disjoint_left.mpr
          intro k hk hkg
          exact Finset.disjoint_left.mp hxg hk
            (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hx hk)).1, hkg⟩)
        · exact fun a ha k hk => blocked a (mem a ha).1 k (Finset.mem_erase.mp hk).2
        · intro a ha
          change ((G a).erase i).card ≤ r
          have h₁ := Finset.card_erase_of_mem (mem a ha).2
          have h₂ := sizes a (mem a ha).1
          omega
      obtain ⟨K, hdis, hsize, cut⟩ := guard_cut f budget V (B j) (G j) i
        (hB j hj) (hG j hj) (hd j hj) hi (cert j hj) (blocked j hj i hi)
      have hQV : insert i (B j) ⊆ V := Finset.insert_subset (hG j hj hi) (hB j hj)
      have pressure := charge K (insert i (B j)) A B G w (fun a ha => (hw a ha).le) load
        (fun a ha => conflict f V (insert i (B j)) K (B a) (G a)
          hQV (hB a ha) hdis (hd a ha) cut (cert a ha))
      have hini : i ∉ B j := fun hb => Finset.disjoint_left.mp (hd j hj) hb hi
      rw [Finset.sum_insert hini] at pressure
      have hk : (K.card : ℝ) ≤ ((G j).card : ℝ) := by exact_mod_cast hsize
      have hs : ((G j).card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast sizes j hj
      push_cast
      nlinarith only [pressure, hk, hs, light, hcol]
    · have emptyG (j : J) (hj : j ∈ A) : G j = ∅ := by
        by_contra hg
        exact ex ⟨j, hj, hg⟩
      have h := unguarded f root budget V A B w hw load hB
        (fun j hj X hx hb => cert j hj X hx hb (by simp [emptyG j hj]))
      exact h.trans (le_add_of_nonneg_left (by positivity))

/-- At the (3,2) budget, even overlapping minimal nonsingleton blocks have
fractional mass at most nine. It suffices that each has two sensitive deletions. -/
theorem fractional_nonsingletons {I J : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool) (root : f ∅ = false)
    (reject : ∀ X, f X = false →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true).card +
        2 * (X.filter fun j => f (X.erase j) = true).card ≤ 3)
    (accept : ∀ X, f X = true →
      (Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = false).card +
        2 * (X.filter fun j => f (X.erase j) = false).card ≤ 6)
    (A : Finset J) (B : J → Finset I) (w : J → ℝ)
    (hw : ∀ j ∈ A, 0 < w j)
    (load : ∀ k : I, (∑ j ∈ A, if k ∈ B j then w j else 0) ≤ 1)
    (yes : ∀ j ∈ A, f (B j) = true)
    (deletions : ∀ j ∈ A, 2 ≤ ((B j).filter fun k => f ((B j).erase k) = false).card) :
    (∑ j ∈ A, w j) ≤ 9 := by
  classical
  let G (j : J) := Finset.univ.filter fun k => k ∉ B j ∧ f (insert k (B j)) = false
  have size (j : J) (hj : j ∈ A) : (G j).card ≤ 2 := by
    have h := accept (B j) (yes j hj)
    change (G j).card + 2 * ((B j).filter fun k => f ((B j).erase k) = false).card ≤ 6 at h
    have hd := deletions j hj
    omega
  have cert (j : J) (hj : j ∈ A) (X : Finset I) (hb : B j ⊆ X)
      (hg : Disjoint X (G j)) : f X = true := by
    cases he : f X with
    | true => rfl
    | false =>
      let S := X.powerset.filter fun Y => B j ⊆ Y ∧ f Y = false
      have hx : X ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun _ h => h), hb, he⟩
      obtain ⟨Y, hy, hmin⟩ := Finset.exists_min_image S Finset.card ⟨X, hx⟩
      obtain ⟨hyx', hby, hfy⟩ := Finset.mem_filter.mp hy
      have hyx := Finset.mem_powerset.mp hyx'
      let D := Y.filter fun k => f (Y.erase k) = true
      have sub : Y \ B j ⊆ D := by
        intro k hk
        obtain ⟨hky, hkb⟩ := Finset.mem_sdiff.mp hk
        refine Finset.mem_filter.mpr ⟨hky, ?_⟩
        cases hd : f (Y.erase k) with
        | true => rfl
        | false =>
          have hm : Y.erase k ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              ((Finset.erase_subset _ _).trans hyx), ?_, hd⟩
            intro t ht
            refine Finset.mem_erase.mpr ⟨?_, hby ht⟩
            rintro rfl
            exact hkb ht
          have hl := hmin _ hm
          have hs := Finset.card_lt_card (Finset.erase_ssubset hky)
          omega
      have hd1 : D.card ≤ 1 := by
        have h := reject Y hfy
        change _ + 2 * D.card ≤ 3 at h
        omega
      have more : ∃ k ∈ Y, k ∉ B j := by
        by_contra! hn
        have eq := Finset.Subset.antisymm hby (show Y ⊆ B j from fun _ hk => hn _ hk)
        have h := yes j hj
        rw [eq, hfy] at h
        cases h
      obtain ⟨i, hi, hni⟩ := more
      have eq : insert i (B j) = Y := by
        apply Finset.Subset.antisymm (Finset.insert_subset hi hby)
        intro k hk
        by_cases hkb : k ∈ B j
        · exact Finset.mem_insert_of_mem hkb
        · exact Finset.mem_insert.mpr (Or.inl (Finset.card_le_one.mp hd1
            k (sub (Finset.mem_sdiff.mpr ⟨hk, hkb⟩))
            i (sub (Finset.mem_sdiff.mpr ⟨hi, hni⟩))))
      exact False.elim (Finset.disjoint_left.mp hg (hyx hi)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni, eq.symm ▸ hfy⟩))
  have h := fractional_guard_bound f root reject 2 Finset.univ A B G w hw load
    (fun _ _ => Finset.subset_univ _) (fun _ _ => Finset.subset_univ _)
    (fun j _ => Finset.disjoint_left.mpr fun _ hb hg => (Finset.mem_filter.mp hg).2.1 hb)
    (fun j hj X _ hb hg => cert j hj X hb hg)
    (fun _ _ _ hk => (Finset.mem_filter.mp hk).2.2) size
  norm_num at h
  exact h

end FractionalGuards
```
