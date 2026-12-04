```lean
namespace PricedStable

def up {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) ≠ f X

def down {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => f (X.erase i) ≠ f X

private theorem indicator_sum {I : Type} [Fintype I] [DecidableEq I]
    (D : Finset I) (v : I → ℝ) :
    (∑ i : I, if i ∈ D then v i else 0) = ∑ i ∈ D, v i := by
  have h : Finset.univ.filter (fun i => i ∈ D) = D := by ext; simp
  rw [← Finset.sum_filter, h]

/-- A common cut for each guard class suffices even with squared coordinate
capacities. The cut is charged by the ratio of two selected coordinate prices. -/
theorem class_cut_bound {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (A G : K → Finset I) (H : Finset I → Finset I)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (s t : ℝ) (ht : 0 ≤ t)
    (load : ∀ i, (∑ k ∈ Finset.univ.filter (fun k => i ∈ A k), a k) ≤ (w i)^2)
    (meet : ∀ k, (A k ∩ H (G k)).Nonempty)
    (cut : ∀ k, (∑ i ∈ H (G k), w i) ≤ s)
    (budget : ∀ k, ∀ i ∈ A k, s * w i + (∑ j ∈ G k, (w j)^2) ≤ t)
    (separate : ∀ k l, G k ≠ G l →
      2 ≤ (A l ∩ G k).card + (A k ∩ G l).card) :
    (∑ k, a k) ≤ t := by
  classical
  choose p hp using meet
  have pa (k) : p k ∈ A k := (Finset.mem_inter.mp (hp k)).1
  have ph (k) : p k ∈ H (G k) := (Finset.mem_inter.mp (hp k)).2
  let z (k : K) (i : I) : ℝ :=
    (if i ∈ H (G k) then w (p k) / w i else 0) + (if i ∈ G k then 1 else 0)
  have hz (k i) : 0 ≤ z k i := by
    dsimp only [z]
    apply add_nonneg
    · split <;> positivity [hw (p k), hw i]
    · split <;> norm_num
  have energy (k) : (∑ i, (w i)^2 * z k i) ≤ t := by
    have term (i) : (w i)^2 * z k i =
        (if i ∈ H (G k) then w i * w (p k) else 0) +
        (if i ∈ G k then (w i)^2 else 0) := by
      by_cases h : i ∈ H (G k) <;> by_cases g : i ∈ G k <;>
        simp [z, h, g] <;> field_simp [(hw i).ne'] <;> ring
    simp_rw [term]
    rw [Finset.sum_add_distrib, indicator_sum, indicator_sum, ← Finset.sum_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (cut k) (hw (p k)).le) _).trans
      (budget k _ (pa k))
  let T (k l : K) : ℝ := ∑ i ∈ A l, z k i
  have direct (k l) (h : G k = G l) : w (p k) / w (p l) ≤ T k l := by
    have m : p l ∈ H (G k) := h ▸ ph l
    calc
      _ ≤ z k (p l) := by
        simp only [z, if_pos m, le_add_iff_nonneg_right]
        split <;> norm_num
      _ ≤ _ := Finset.single_le_sum (fun i _ => hz k i) (pa l)
  have guard (k l) : ((A l ∩ G k).card : ℝ) ≤ T k l := by
    calc
      _ = ∑ i ∈ A l, if i ∈ G k then (1 : ℝ) else 0 := by
        have h : (A l).filter (fun i => i ∈ G k) = A l ∩ G k := by ext; simp
        rw [← Finset.sum_filter, h]
        simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [z]
        apply le_add_of_nonneg_left
        split <;> positivity [hw (p k), hw i]
  have pair (k l) : 2 ≤ T k l + T l k := by
    by_cases h : G k = G l
    · calc
        (2 : ℝ) ≤ ((w (p k))^2 + (w (p l))^2) / (w (p k) * w (p l)) :=
          (le_div_iff₀ (mul_pos (hw _) (hw _))).2 (by
            nlinarith only [sq_nonneg (w (p k) - w (p l))])
        _ = w (p k) / w (p l) + w (p l) / w (p k) := by
          field_simp [(hw (p k)).ne', (hw (p l)).ne'] <;> ring
        _ ≤ _ := add_le_add (direct k l h) (direct l k h.symm)
    · have h' : (2 : ℝ) ≤ ((A l ∩ G k).card : ℝ) + ((A k ∩ G l).card : ℝ) := by
        exact_mod_cast separate k l h
      exact h'.trans (add_le_add (guard k l) (guard l k))
  have row (k) : (∑ l, a l * T k l) ≤ t := by
    calc
      _ = ∑ l, ∑ i : I, (if i ∈ A l then a l else 0) * z k i := by
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [T]
        rw [← indicator_sum (A l) (z k), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ A l <;> simp [h]
      _ = ∑ i : I, ∑ l, (if i ∈ A l then a l else 0) * z k i := Finset.sum_comm
      _ = ∑ i : I, (∑ l ∈ Finset.univ.filter (fun l => i ∈ A l), a l) * z k i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_filter, Finset.sum_mul]
      _ ≤ ∑ i, (w i)^2 * z k i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (load i) (hz k i)
      _ ≤ t := energy k
  let M := ∑ k, a k
  let U := ∑ k, ∑ l, a k * (a l * T k l)
  have upper : U ≤ M * t := by
    dsimp only [U, M]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (row k) (ha k)
  have low : (∑ k, ∑ l, a k * (a l * 2)) ≤
      ∑ k, ∑ l, (a k * (a l * T k l) + a l * (a k * T l k)) := by
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    calc
      _ = (a k * a l) * 2 := by ring
      _ ≤ (a k * a l) * (T k l + T l k) :=
        mul_le_mul_of_nonneg_left (pair k l) (mul_nonneg (ha k) (ha l))
      _ = _ := by ring
  have swap : (∑ k, ∑ l, a l * (a k * T l k)) = U := Finset.sum_comm
  have lhs : (∑ k, ∑ l, a k * (a l * 2)) = M * (M * 2) := by
    simp only [M, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_add_distrib] at low
  rw [lhs, swap] at low
  change M * (M * 2) ≤ U + U at low
  change M ≤ t
  by_contra! bad
  nlinarith only [low, upper, mul_pos (ht.trans_lt bad) (sub_pos.mpr bad)]

/-- The square bound for arbitrary positive coordinate prices and arbitrary
positive side ratio, provided accepting upward edges preserve the forbidden
additions. At unit prices and extreme side ratio this stability is precisely
the property obtained from the saturated rejecting stars. -/
theorem fractional_square {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (f : Finset I → Bool) (root : f ∅ = false)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (s q : ℝ) (hs : 0 ≤ s) (hq : 0 < q)
    (cap₀ : ∀ X, f X = false →
      (∑ i ∈ up f X, w i) + q * (∑ i ∈ down f X, w i) ≤ s)
    (cap₁ : ∀ X, f X = true →
      (∑ i ∈ up f X, w i) + q * (∑ i ∈ down f X, w i) ≤ s * q)
    (stable : ∀ X i, i ∉ X → f X = true → f (insert i X) = true →
      up f (insert i X) = up f X)
    (B : K → Finset I) (hit : ∀ k, f (B k) = true)
    (a : K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (load : ∀ i, (∑ k ∈ Finset.univ.filter (fun k => i ∈ B k), a k) ≤ (w i)^2) :
    (∑ k, a k) ≤ s^2 := by
  classical
  have cone (A D : Finset I) (hA : f A = true) (hd : Disjoint D (up f A)) :
      f (D ∪ A) = true ∧ up f (D ∪ A) = up f A := by
    induction D using Finset.induction_on with
    | empty => simp [hA]
    | @insert i D hi ih =>
      obtain ⟨hc, hg⟩ := ih (hd.mono_left (Finset.subset_insert i D))
      have e : insert i D ∪ A = insert i (D ∪ A) := by ext; simp
      rw [e]
      by_cases m : i ∈ D ∪ A
      · simpa only [Finset.insert_eq_of_mem m] using And.intro hc hg
      · have ht : f (insert i (D ∪ A)) = true := by
          by_contra hn
          have hm : i ∈ up f (D ∪ A) := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, m, by simpa only [hc] using hn⟩
          exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (hg ▸ hm)
        exact ⟨ht, (stable _ i m hc ht).trans hg⟩
  have extend (A T : Finset I) (hA : f A = true) (sub : A ⊆ T)
      (hd : Disjoint T (up f A)) : f T = true ∧ up f T = up f A := by
    simpa only [Finset.union_eq_left.mpr sub] using cone A T hA hd
  have unhit (A T : Finset I) (hA : f A = true) (sub : A ⊆ T) (ht : f T = true)
      (size : (T ∩ up f A).card ≤ 1) : Disjoint T (up f A) := by
    apply Finset.disjoint_left.mpr
    intro i hi hg
    have eq : ({i} : Finset I) = T ∩ up f A := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hi, hg⟩))
      (by simpa using size)
    have sub' : A ⊆ T.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, sub hj⟩
      rintro rfl
      exact (Finset.mem_filter.mp hg).2.1 hj
    have dis : Disjoint (T.erase i) (up f A) := by
      apply Finset.disjoint_left.mpr
      intro j hj gj
      have m := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hj).2, gj⟩
      rw [← eq] at m
      exact (Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp m)
    obtain ⟨ht', hg'⟩ := extend A _ hA sub' dis
    have mi : i ∈ up f (T.erase i) := by rwa [hg']
    exact (Finset.mem_filter.mp mi).2.2 (by rw [Finset.insert_erase hi, ht, ht'])
  have minimal (k : K) : ∃ A ⊆ B k, f A = true ∧ ∀ i ∈ A, i ∈ down f A := by
    let S := (B k).powerset.filter fun X => f X = true
    have mem : B k ∈ S := by simp [S, hit k]
    obtain ⟨A, hA, least⟩ := Finset.exists_min_image S Finset.card ⟨_, mem⟩
    have prop : A ⊆ B k ∧ f A = true := by simpa [S] using hA
    refine ⟨A, prop.1, prop.2, ?_⟩
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨hi, ?_⟩
    intro he
    have m : A.erase i ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans prop.1), he.trans prop.2⟩
    have l := least (A.erase i) m
    have pos := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Finset.card_erase_of_mem hi] at l
    omega
  choose A sub alive del using minimal
  let G (k : K) := up f (A k)
  have cut (g : Finset I) : ∃ H : Finset I, (∑ i ∈ H, w i) ≤ s ∧
      ∀ k, G k = g → (A k ∩ H).Nonempty := by
    let F : Finset I := Finset.univ \ g
    let S := F.powerset.filter fun X => f X = false
    have m₀ : ∅ ∈ S := by simp [S, root]
    obtain ⟨D, hd, maximal⟩ := Finset.exists_max_image S Finset.card ⟨∅, m₀⟩
    have prop : D ⊆ F ∧ f D = false := by simpa [S] using hd
    have incl : F \ D ⊆ up f D := by
      intro i hi
      obtain ⟨hF, hD⟩ := Finset.mem_sdiff.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hD, ?_⟩
      intro eq
      have ins : insert i D ⊆ F := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hF
        · exact prop.1 hj
      have lim := maximal (insert i D)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ins, eq.trans prop.2⟩)
      simp [hD] at lim
    refine ⟨F \ D, ?_, ?_⟩
    · have le₁ : (∑ i ∈ F \ D, w i) ≤ ∑ i ∈ up f D, w i :=
        Finset.sum_le_sum_of_subset_of_nonneg incl fun i _ _ => (hw i).le
      have nn := mul_nonneg hq.le (Finset.sum_nonneg
        (s := down f D) (fun i _ => (hw i).le))
      linarith only [le₁, nn, cap₀ D prop.2]
    · intro k hk
      by_contra hn
      have ins : A k ⊆ D := by
        intro i hi
        by_contra hD
        have ng : i ∉ g := by
          rw [← hk]
          exact fun m => (Finset.mem_filter.mp m).2.1 hi
        exact hn ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ng⟩, hD⟩⟩⟩
      have dis : Disjoint D (G k) := Finset.disjoint_left.mpr fun i hi hg =>
        (Finset.mem_sdiff.mp (prop.1 hi)).2 (hk ▸ hg)
      have clash := (extend _ _ (alive k) ins dis).1
      simp [prop.2] at clash
  choose H hH hM using cut
  apply class_cut_bound A G H w hw a ha s (s^2) (sq_nonneg _)
  · intro i
    apply le_trans _ (load i)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub k (Finset.mem_filter.mp h).2⟩
    · exact fun k _ _ => ha k
  · exact fun k => hM _ k rfl
  · exact fun k => hH _
  · intro k i hi
    have cheap (j) (hj : j ∈ G k) : w j ≤ s / q := by
      obtain ⟨nj, diff⟩ := (Finset.mem_filter.mp hj).2
      have hy : f (insert j (A k)) = false := by simpa [alive k] using diff
      have m : j ∈ down f (insert j (A k)) := by simp [down, nj, alive k, hy]
      have one := Finset.single_le_sum (fun j _ => (hw j).le) m
      have nn := Finset.sum_nonneg (s := up f (insert j (A k))) (fun j _ => (hw j).le)
      apply (le_div_iff₀ hq).2
      linarith only [mul_le_mul_of_nonneg_left one hq.le, nn, cap₀ _ hy]
    have E : (∑ j ∈ G k, (w j)^2) ≤ (s/q) * ∑ j ∈ G k, w j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (cheap j hj) (hw j).le
    have one := Finset.single_le_sum (fun j _ => (hw j).le) (del k i hi)
    have lim := cap₁ _ (alive k)
    change (∑ j ∈ G k, w j) + q * (∑ j ∈ down f (A k), w j) ≤ s*q at lim
    have raw : (∑ j ∈ G k, w j) ≤ q * (s-w i) := by
      linarith only [lim, mul_le_mul_of_nonneg_left one hq.le]
    calc
      _ ≤ s * w i + (s/q) * (q * (s-w i)) :=
        add_le_add_left (E.trans (mul_le_mul_of_nonneg_left raw (div_nonneg hs hq.le))) _
      _ = s^2 := by field_simp [hq.ne'] <;> ring
  · intro k l ne
    by_contra! small
    let T := A k ∪ A l
    have sk : A k ⊆ T := Finset.subset_union_left
    have sl : A l ⊆ T := Finset.subset_union_right
    have inter (U V : Finset I) : (U ∪ V) ∩ up f U = V ∩ up f U := by
      ext i
      simp only [up, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    have ek : T ∩ G k = A l ∩ G k := inter _ _
    have el : T ∩ G l = A k ∩ G l := by
      dsimp only [T]
      rw [Finset.union_comm]
      exact inter _ _
    have sum : (T ∩ G k).card + (T ∩ G l).card ≤ 1 := by rw [ek, el]; omega
    have zeroDis (U V : Finset I) (h : (U ∩ V).card = 0) : Disjoint U V :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)
    have ht : f T = true := by
      by_cases z : (T ∩ G k).card = 0
      · exact (extend _ T (alive k) sk (zeroDis T (G k) z)).1
      · exact (extend _ T (alive l) sl (zeroDis T (G l) (by omega))).1
    have bk : (T ∩ G k).card ≤ 1 := by omega
    have bl : (T ∩ G l).card ≤ 1 := by omega
    have dk := unhit _ T (alive k) sk ht bk
    have dl := unhit _ T (alive l) sl ht bl
    exact ne ((extend _ T (alive k) sk dk).2.symm.trans (extend _ T (alive l) sl dl).2)

end PricedStable
```
