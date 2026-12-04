```lean
namespace PriceFaces

def Legal {I : Type} [DecidableEq I] (f : Finset I → Bool)
    (w : I → ℝ) (q s : ℝ) : Prop :=
  ∀ X U V : Finset I,
    (∀ i ∈ U, i ∉ X ∧ f (insert i X) ≠ f X) →
    (∀ i ∈ V, i ∈ X ∧ f (X.erase i) ≠ f X) →
    (∑ i ∈ U, w i) + q * (∑ i ∈ V, w i) ≤
      s * (if f X = true then q else 1)

private def Rises {I : Type} [DecidableEq I] (f : Finset I → Bool)
    (X : Finset I) (i : I) : Prop :=
  i ∉ X ∧ f X = false ∧ f (insert i X) = true

private theorem stopped_top {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (legal : Legal f w q s) {X : Finset I} {i j : I}
    (hx : Rises f X i) (hj : j ∉ X) (hne : j ≠ i)
    (large : s < w i + w j) (stop : ¬ Rises f (insert j X) i) :
    f (insert j (insert i X)) = false := by
  obtain ⟨hi, h0, h1⟩ := hx
  have bottom : f (insert j X) = false := by
    cases he : f (insert j X) with
    | false => rfl
    | true =>
      exfalso
      have h := legal X {i,j} ∅ (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ⟨hi, by simp [h1, h0]⟩
        · exact ⟨hj, by simp [he, h0]⟩) (by simp)
      exact large.not_ge (by simpa [hne.symm, h0] using h)
  cases he : f (insert i (insert j X)) with
  | false => exact (congrArg f (Finset.insert_comm j i X)).trans he
  | true => exact (stop ⟨by simp [hne.symm, hi], bottom, he⟩).elim

private theorem stopped_cost {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (legal : Legal f w q s) {X : Finset I} {i j : I}
    (hx : Rises f X i) (hj : j ∉ X) (hne : j ≠ i)
    (hz : f (insert j (insert i X)) = false) :
    w j + q * w i ≤ s*q ∧ q * w j ≤ s := by
  obtain ⟨hi, h0, h1⟩ := hx
  have hji : j ∉ insert i X := by simp [hne, hj]
  have upper := legal (insert i X) {j} {i}
    (by simp [hne, hj, hz, h1])
    (by simp [Finset.erase_insert hi, h0, h1])
  have lower := legal (insert j (insert i X)) ∅ {j}
    (by simp)
    (by simp [Finset.erase_insert hji, h1, hz])
  exact ⟨by simpa [h1] using upper, by simpa [hz] using lower⟩

private theorem rise_insert {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) {X : Finset I} {i j : I}
    (hx : Rises f X i) (hj : j ∉ X) (hne : j ≠ i)
    (big : s ^ 2 < s * w i + (w j) ^ 2) :
    Rises f (insert j X) i := by
  have large : s < w i + w j := by
    by_contra! bound
    have hjs : w j ≤ s := by linarith [hw i]
    have a := mul_le_mul_of_nonneg_right hjs (hw j)
    have b := mul_le_mul_of_nonneg_left bound hs
    nlinarith only [big, a, b]
  by_contra stop
  have hz := stopped_top legal hx hj hne large stop
  obtain ⟨u,l⟩ := stopped_cost legal hx hj hne hz
  have cost : w j ≤ (s - w i) * q := by nlinarith only [u]
  have slack : 0 ≤ s - w i := by
    by_contra! neg
    have hneg := mul_neg_of_neg_of_pos neg hq
    linarith [hw j]
  have a := mul_le_mul_of_nonneg_left cost (hw j)
  have b := mul_le_mul_of_nonneg_left l slack
  nlinarith only [big, a, b]

private theorem propagate {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (X : Finset I) (i : I) (hx : Rises f X i) :
    ∀ B : Finset I, i ∉ B →
      (∀ j ∈ B, s ^ 2 < s * w i + (w j) ^ 2) →
      Rises f (X ∪ B) i := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ _
    simpa using hx
  | @insert j B hj ih =>
    intro hi hb
    have hiB : i ∉ B := fun h => hi (Finset.mem_insert_of_mem h)
    have hne : j ≠ i := by
      rintro rfl
      exact hi (Finset.mem_insert_self _ _)
    have hr := ih hiB (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have e : X ∪ insert j B = insert j (X ∪ B) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    by_cases hj' : j ∈ X ∪ B
    · simpa only [Finset.insert_eq_of_mem hj'] using hr
    · exact rise_insert hw hq hs legal hr hj' hne (hb j (Finset.mem_insert_self _ _))

theorem synchronized_budget {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (w : I → ℝ) (q s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (D T : Finset I)
    (pins : ∀ i ∈ T, ∃ X ⊆ D, i ∉ D ∧ f X = false ∧
      f (insert i X) = true ∧
      ∀ j ∈ D \ X, s ^ 2 < s * w i + (w j) ^ 2) :
    (∑ i ∈ T, w i) ≤ s := by
  have rises (i : I) (hit : i ∈ T) : Rises f D i := by
    obtain ⟨X, sub, hi, h0, h1, expensive⟩ := pins i hit
    have hix : i ∉ X := fun h => hi (sub h)
    have hid : i ∉ D \ X := fun h => hi (Finset.mem_sdiff.mp h).1
    have h := propagate hw hq hs legal X i ⟨hix, h0, h1⟩ (D \ X) hid expensive
    have e : X ∪ (D \ X) = D := by
      ext k
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hk
        exact hk.elim (fun h => sub h) (fun h => h.1)
      · intro hk
        by_cases hx : k ∈ X
        · exact Or.inl hx
        · exact Or.inr ⟨hk, hx⟩
    simpa only [e] using h
  by_cases hn : T.Nonempty
  · obtain ⟨i, hi⟩ := hn
    have h0 := (rises i hi).2.1
    have h := legal D T ∅ (by
      intro k hk
      obtain ⟨ha, hb, hc⟩ := rises k hk
      exact ⟨ha, by simp [hb, hc]⟩) (by simp)
    simpa [h0] using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using hs

private theorem rise_erase {I : Type} [DecidableEq I]
    {f : Finset I → Bool} {w : I → ℝ} {q s : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hq : 1 ≤ q) (legal : Legal f w q s)
    {X : Finset I} {i j : I} (hx : Rises f X i) (hj : j ∈ X)
    (large : s - w i < w j) : Rises f (X.erase j) i := by
  obtain ⟨hi,h0,h1⟩ := hx
  have ne : j ≠ i := by rintro rfl; exact hi hj
  have e : (insert i X).erase j = insert i (X.erase j) := by
    ext k
    by_cases hk : k = j
    · subst k; simp [ne]
    · simp [hk]
  refine ⟨fun h => hi (Finset.mem_of_mem_erase h), ?_, ?_⟩
  · cases he : f (X.erase j) with
    | false => rfl
    | true =>
      exfalso
      have h := legal X {i} {j} (by simp [hi,h1,h0]) (by simp [hj,he,h0])
      have h' : w i + q*w j ≤ s := by simpa [h0] using h
      linarith only [h', large, mul_le_mul_of_nonneg_right hq (hw j)]
  · cases he : f (insert i (X.erase j)) with
    | true => rfl
    | false =>
      exfalso
      have h := legal (insert i X) ∅ {i,j} (by simp) (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ⟨Finset.mem_insert_self _ _, by simp [Finset.erase_insert hi,h0,h1]⟩
        · exact ⟨Finset.mem_insert_of_mem hj, by rw [e,he,h1]; decide⟩)
      have h' : q*(w i+w j) ≤ s*q := by simpa [ne.symm,h1] using h
      have pos := mul_pos (show 0 < q by linarith) (show 0 < w i+w j-s by linarith)
      nlinarith only [pos,h']

/-- On coordinates costing more than the slack of an accepting singleton,
one common set of squared cost at most `s * slack` hits every accepting block. -/
theorem heavy_face_cover {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (w : I → ℝ) (q s : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (i : I) (h0 : f ∅ = false) (h1 : f {i} = true)
    (T : Finset I) (hi : i ∉ T) (heavy : ∀ j ∈ T, s-w i < w j) :
    ∃ D ⊆ T, (∀ B ⊆ D, f B = false) ∧
      (∑ j ∈ T \ D, (w j)^2) ≤ s*(s-w i) := by
  classical
  have root : Rises f ∅ i := ⟨by simp, h0, by simpa using h1⟩
  have wi : w i ≤ s := by
    have h := legal ∅ {i} ∅ (by simp [h0,h1]) (by simp)
    simpa [h0] using h
  have ne (j : I) (hj : j ∈ T) : j ≠ i := by rintro rfl; exact hi hj
  let good := T.powerset.filter fun X => Rises f X i
  have start : ∅ ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),root⟩
  obtain ⟨D,hD,maxD⟩ := Finset.exists_max_image good (fun X => X.card) ⟨∅,start⟩
  have memD := Finset.mem_filter.mp (show D ∈ good from hD)
  have sub : D ⊆ T := Finset.mem_powerset.mp memD.1
  have hr : Rises f D i := memD.2
  have dead (j : I) (hj : j ∈ T \ D) : f (insert j (insert i D)) = false := by
    obtain ⟨hjT,hjd⟩ := Finset.mem_sdiff.mp hj
    apply stopped_top legal hr hjd (ne j hjT) (by linarith [heavy j hjT])
    intro h
    have mem : insert j D ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hjT sub),h⟩
    have le := maxD _ mem
    have card : (insert j D).card = D.card + 1 := by simp [hjd]
    omega
  refine ⟨D,sub,?_,?_⟩
  · intro B hB
    by_cases q1 : 1 ≤ q
    · have descend (Z : Finset I) : Rises f (D \ Z) i := by
        induction Z using Finset.induction_on with
        | empty => simpa using hr
        | @insert j Z hj ih =>
          have e : D \ insert j Z = (D \ Z).erase j := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            tauto
          rw [e]
          by_cases h : j ∈ D \ Z
          · exact rise_erase hw q1 legal ih h (heavy j (sub (Finset.mem_sdiff.mp h).1))
          · simpa [h] using ih
      have e : D \ (D \ B) = B := by
        ext k
        have h : k ∈ B → k ∈ D := fun hk => hB hk
        simp only [Finset.mem_sdiff]
        tauto
      simpa only [e] using (descend (D \ B)).2.1
    · have ascend (Y : Finset I) : Y ⊆ T → Rises f Y i := by
        induction Y using Finset.induction_on with
        | empty => exact fun _ => root
        | @insert j Y hj ih =>
          intro inc
          have hjT := inc (Finset.mem_insert_self j Y)
          have r := ih (fun k hk => inc (Finset.mem_insert_of_mem hk))
          by_contra stop
          have d := stopped_top legal r hj (ne j hjT) (by linarith [heavy j hjT]) stop
          have cost := (stopped_cost legal r hj (ne j hjT) d).1
          have bound := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge q1))
            (sub_nonneg.mpr wi)
          nlinarith only [cost,bound,heavy j hjT]
      exact (ascend B (hB.trans sub)).2.1
  · have small (j : I) (hj : j ∈ T \ D) : q*w j ≤ s := by
      obtain ⟨hjT,hjd⟩ := Finset.mem_sdiff.mp hj
      exact (stopped_cost legal hr hjd (ne j hjT) (dead j hj)).2
    have h := legal (insert i D) (T \ D) {i} (by
      intro j hj
      obtain ⟨hjT,hjd⟩ := Finset.mem_sdiff.mp hj
      exact ⟨by simp [ne j hjT,hjd], by simp [dead j hj,hr.2.2]⟩)
      (by simp [Finset.erase_insert hr.1,hr.2.1,hr.2.2])
    have u : (∑ j ∈ T \ D, w j) + q*w i ≤ s*q := by simpa [hr.2.2] using h
    have a : q*(∑ j ∈ T \ D, (w j)^2) ≤ s*(∑ j ∈ T \ D, w j) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      nlinarith only [mul_le_mul_of_nonneg_right (small j hj) (hw j)]
    have b := mul_le_mul_of_nonneg_left
      (show (∑ j ∈ T \ D, w j) ≤ q*(s-w i) by linarith only [u]) hs
    by_contra! bad
    nlinarith only [a,b,mul_pos hq (sub_pos.mpr bad)]

/-- Bound on the total mass of a proposed mixed-price seed after discarding
blocks which avoid the pivot and use at least one coordinate of cost ≤ its slack. -/
theorem expensive_block_mass {I K : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool) (w : I → ℝ) (q s : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hq : 0 < q) (hs : 0 ≤ s)
    (legal : Legal f w q s) (i : I) (h0 : f ∅ = false) (h1 : f {i} = true)
    (S : Finset K) (B : K → Finset I) (m : K → ℝ)
    (hm : ∀ k ∈ S, 0 ≤ m k) (accept : ∀ k ∈ S, f (B k) = true)
    (prices : ∀ k ∈ S, i ∉ B k → ∀ j ∈ B k, s-w i < w j)
    (cap : ∀ j, (∑ k ∈ S, if j ∈ B k then m k else 0) ≤ (w j)^2) :
    (∑ k ∈ S, m k) ≤ (w i)^2 + s*(s-w i) := by
  classical
  let T : Finset I := Finset.univ.filter fun j => j ≠ i ∧ s-w i < w j
  have hi : i ∉ T := by simp [T]
  obtain ⟨D,_,reject,budget⟩ := heavy_face_cover f w q s hw hq hs legal i h0 h1 T hi
    (fun _ hj => (Finset.mem_filter.mp hj).2.2)
  let C := insert i (T \ D)
  have cov (k : K) (hk : k ∈ S) : ∃ j ∈ C, j ∈ B k := by
    by_contra! miss
    have hn : i ∉ B k := miss i (Finset.mem_insert_self _ _)
    have sub : B k ⊆ D := by
      intro j hj
      have hne : j ≠ i := by rintro rfl; exact hn hj
      have jT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,prices k hk hn j hj⟩
      by_contra jd
      exact miss j (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨jT,jd⟩)) hj
    have h := reject (B k) sub
    simp [accept k hk] at h
  calc
    (∑ k ∈ S, m k) ≤ ∑ k ∈ S, ∑ j ∈ C, (if j ∈ B k then m k else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨j,hj,hb⟩ := cov k hk
      have pos (v : I) (_ : v ∈ C) : 0 ≤ (if v ∈ B k then m k else 0) := by
        split
        · exact hm k hk
        · exact le_rfl
      simpa only [if_pos hb] using Finset.single_le_sum pos hj
    _ = ∑ j ∈ C, ∑ k ∈ S, (if j ∈ B k then m k else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ C, (w j)^2 := Finset.sum_le_sum fun j _ => cap j
    _ ≤ _ := by
      have h : i ∉ T \ D := fun h => hi (Finset.mem_sdiff.mp h).1
      simpa [C,Finset.sum_insert,h] using add_le_add_left budget ((w i)^2)

end PriceFaces
```
