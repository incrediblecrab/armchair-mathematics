```lean
namespace ExtremeSide

def up {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ X ∧ f (insert i X) ≠ f X

def down {I : Type} [DecidableEq I]
    (f : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => f (X.erase i) ≠ f X

/-- At side price `q = s`, the square bound holds for every positive integer
budget `s`, even for repeated accepting blocks with coordinate congestion `d`. -/
theorem packing_square {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (s d : ℕ) (hs : 0 < s) (f : Finset I → Bool) (root : f ∅ = false)
    (cap₀ : ∀ X, f X = false → (up f X).card + s * (down f X).card ≤ s)
    (cap₁ : ∀ X, f X = true → (up f X).card + s * (down f X).card ≤ s ^ 2)
    (B : K → Finset I) (alive : ∀ k, f (B k) = true)
    (load : ∀ i : I, (Finset.univ.filter fun k => i ∈ B k).card ≤ d) :
    Fintype.card K ≤ s ^ 2 * d := by
  classical
  have lone (X : Finset I) (hx : f X = false) (i : I) (hi : i ∈ down f X) :
      up f X = ∅ ∧ down f X = {i} := by
    have pos : 1 ≤ (down f X).card := Finset.card_pos.mpr ⟨i, hi⟩
    have cost : s ≤ s * (down f X).card := by
      simpa using Nat.mul_le_mul_left s pos
    have lim := cap₀ X hx
    have u : (up f X).card = 0 := by omega
    have v : (down f X).card ≤ 1 := by
      by_contra! bad
      have h := Nat.mul_le_mul_left s (show 2 ≤ (down f X).card by omega)
      rw [Nat.mul_two] at h
      omega
    exact ⟨Finset.card_eq_zero.mp u, (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hi) (by simpa using v)).symm⟩

  -- Along an accepting upward edge, the set of forbidden additions is unchanged.
  have stable (X : Finset I) (i : I) (hi : i ∉ X)
      (hx : f X = true) (hy : f (insert i X) = true) :
      up f (insert i X) = up f X := by
    ext j
    by_cases hj : j ∈ X
    · simp [up, hj]
    by_cases e : j = i
    · subst j
      simp [up, hx, hy]
    have hij : i ∉ insert j X := by simp [hi, Ne.symm e]
    have hji : j ∉ insert i X := by simp [hj, e]
    have same : f (insert j (insert i X)) = f (insert j X) := by
      cases h : f (insert j X) with
      | false =>
        have mj : j ∈ down f (insert j X) := by simp [down, hj, hx, h]
        have empty := (lone _ h j mj).1
        by_contra hn
        have mi : i ∈ up f (insert j X) := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, hij, ?_⟩
          rw [Finset.insert_comm i j, h]
          exact hn
        simpa [empty] using mi
      | true =>
        by_contra hn
        have bad : f (insert j (insert i X)) = false := by simpa using hn
        have mj : j ∈ down f (insert j (insert i X)) := by
          simp [down, hji, bad, hy]
        have erase : (insert j (insert i X)).erase i = insert j X := by
          rw [Finset.insert_comm j i]
          simp [hij]
        have mi : i ∈ down f (insert j (insert i X)) := by
          simp [down, erase, bad, h]
        rw [(lone _ bad j mj).2] at mi
        exact e (Finset.mem_singleton.mp mi).symm
    simp [up, hji, hj, hx, hy, same]

  have cone (A D : Finset I) (ha : f A = true) (hd : Disjoint D (up f A)) :
      f (D ∪ A) = true ∧ up f (D ∪ A) = up f A := by
    induction D using Finset.induction_on with
    | empty => simp [ha]
    | @insert i D hi ih =>
      obtain ⟨ht, hg⟩ := ih (hd.mono_left (Finset.subset_insert i D))
      have eu : insert i D ∪ A = insert i (D ∪ A) := by
        ext j
        simp [or_assoc]
      rw [eu]
      by_cases hm : i ∈ D ∪ A
      · simpa only [Finset.insert_eq_of_mem hm] using And.intro ht hg
      · have avoid : i ∉ up f (D ∪ A) := by
          rw [hg]
          exact fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) h
        have ht' : f (insert i (D ∪ A)) = true := by
          by_contra h
          exact avoid (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hm, by simpa only [ht] using h⟩)
        exact ⟨ht', (stable _ i hm ht ht').trans hg⟩
  have extend (A T : Finset I) (ha : f A = true) (sub : A ⊆ T)
      (hd : Disjoint T (up f A)) : f T = true ∧ up f T = up f A := by
    simpa only [Finset.union_eq_left.mpr sub] using cone A T ha hd

  -- An accepting extension cannot contain exactly one forbidden addition.
  have unhit (A T : Finset I) (ha : f A = true) (sub : A ⊆ T)
      (ht : f T = true) (size : (T ∩ up f A).card ≤ 1) :
      Disjoint T (up f A) := by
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
    obtain ⟨ht', hg'⟩ := extend A _ ha sub' dis
    have mi : i ∈ up f (T.erase i) := by rwa [hg']
    exact (Finset.mem_filter.mp mi).2.2 (by rw [Finset.insert_erase hi, ht, ht'])

  have zeroDis (U V : Finset I) (h : (U ∩ V).card = 0) : Disjoint U V :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)

  -- A row has a cut of size at most s. Every block missing the cut incurs
  -- at least two guard incidences, counting both directions of the pair.
  have row (A : Finset I) (ha : f A = true) :
      ∃ H : Finset I, H.card ≤ s ∧ ∀ C : Finset I, f C = true →
        2 ≤ 2 * (C ∩ H).card + (C ∩ up f A).card + (A ∩ up f C).card := by
    let F : Finset I := Finset.univ \ up f A
    let S := F.powerset.filter fun X => f X = false
    have m₀ : ∅ ∈ S := by simp [S, root]
    obtain ⟨D, hd, maximal⟩ := Finset.exists_max_image S Finset.card ⟨∅, m₀⟩
    have prop : D ⊆ F ∧ f D = false := by simpa [S] using hd
    have cut : F \ D ⊆ up f D := by
      intro i hi
      obtain ⟨hF, hD⟩ := Finset.mem_sdiff.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hD, ?_⟩
      intro eq
      have sub : insert i D ⊆ F := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hF
        · exact prop.1 hj
      have lim := maximal (insert i D)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, eq.trans prop.2⟩)
      simpa [hD] using lim
    have budget := cap₀ D prop.2
    refine ⟨F \ D, (Finset.card_le_card cut).trans (by omega), ?_⟩
    intro C hc
    by_contra! small
    let T := A ∪ C
    have sa : A ⊆ T := Finset.subset_union_left
    have sc : C ⊆ T := Finset.subset_union_right
    have inter (U V : Finset I) : (U ∪ V) ∩ up f U = V ∩ up f U := by
      ext i
      simp only [up, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    have ea : T ∩ up f A = C ∩ up f A := inter A C
    have ec : T ∩ up f C = A ∩ up f C := by
      dsimp [T]
      rw [Finset.union_comm A C]
      exact inter C A
    have sum : (T ∩ up f A).card + (T ∩ up f C).card ≤ 1 := by
      rw [ea, ec]
      omega
    have ht : f T = true := by
      by_cases z : (T ∩ up f A).card = 0
      · exact (extend A T ha sa (zeroDis _ _ z)).1
      · exact (extend C T hc sc (zeroDis _ _ (by omega))).1
    have da := unhit A T ha sa ht (by omega)
    have dc := unhit C T hc sc ht (by omega)
    have same : up f C = up f A :=
      (extend C T hc sc dc).2.symm.trans (extend A T ha sa da).2
    have miss : Disjoint C (F \ D) := zeroDis _ _ (by omega)
    have inside : C ⊆ D := by
      intro i hi
      by_contra hn
      have mem : i ∈ F := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp da (sc hi) h⟩
      exact Finset.disjoint_left.mp miss hi (Finset.mem_sdiff.mpr ⟨mem, hn⟩)
    have free : Disjoint D (up f C) := by
      rw [same]
      exact Finset.disjoint_left.mpr fun i hi hg =>
        (Finset.mem_sdiff.mp (prop.1 hi)).2 hg
    have clash := (extend C D hc inside free).1
    simp [prop.2] at clash

  have thin (X : Finset I) : f X = true →
      ∃ A ⊆ X, f A = true ∧ 0 < (down f A).card := by
    induction X using Finset.induction_on with
    | empty => simp [root]
    | @insert i X hi ih =>
      intro ht
      by_cases h : f X = true
      · obtain ⟨A, sub, ha, hp⟩ := ih h
        exact ⟨A, sub.trans (Finset.subset_insert _ _), ha, hp⟩
      · refine ⟨_, Finset.Subset.rfl, ht, Finset.card_pos.mpr ⟨i, ?_⟩⟩
        simp [down, hi, ht, h]
  choose A sub hit pos using fun k => thin (B k) (alive k)
  choose H hH pair using fun k => row (A k) (hit k)
  have cost (k : K) : s + (up f (A k)).card ≤ s ^ 2 := by
    have h := cap₁ (A k) (hit k)
    have m : s ≤ s * (down f (A k)).card := by
      simpa using Nat.mul_le_mul_left s (show 1 ≤ (down f (A k)).card from pos k)
    omega
  have loads (i : I) : (Finset.univ.filter fun k => i ∈ A k).card ≤ d := by
    apply le_trans _ (load i)
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub k (Finset.mem_filter.mp hk).2⟩
  have column (D : Finset I) : (∑ k, (A k ∩ D).card) ≤ D.card * d := by
    have expand (k : K) : (A k ∩ D).card = ∑ i ∈ D, if i ∈ A k then 1 else 0 := by
      have e : A k ∩ D = D.filter fun i => i ∈ A k := by ext i; simp [and_comm]
      rw [e, ← Finset.sum_filter] <;> simp
    calc
      _ = ∑ k : K, ∑ i ∈ D, if i ∈ A k then 1 else 0 :=
        Finset.sum_congr rfl fun k _ => expand k
      _ = ∑ i ∈ D, ∑ k : K, if i ∈ A k then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _i ∈ D, d := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.sum_filter]
        simpa using loads i
      _ = _ := by simp [nsmul_eq_mul]

  have total :
      (∑ k : K, ∑ l : K, (2 : ℕ)) ≤
      ∑ k : K, ∑ l : K, (2 * (A l ∩ H k).card +
        (A l ∩ up f (A k)).card + (A k ∩ up f (A l)).card) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => pair k (A l) (hit l)
  have swap : (∑ k : K, ∑ l : K, (A k ∩ up f (A l)).card) =
      ∑ k : K, ∑ l : K, (A l ∩ up f (A k)).card := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at total
  rw [swap] at total
  have upper : (∑ k : K, ∑ l : K, (A l ∩ H k).card) +
      (∑ k : K, ∑ l : K, (A l ∩ up f (A k)).card) ≤
      Fintype.card K * (s ^ 2 * d) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _k : K, s ^ 2 * d := by
        apply Finset.sum_le_sum
        intro k _
        calc
          _ ≤ (H k).card * d + (up f (A k)).card * d :=
            Nat.add_le_add (column _) (column _)
          _ = ((H k).card + (up f (A k)).card) * d := by rw [Nat.add_mul]
          _ ≤ _ := Nat.mul_le_mul_right d ((Nat.add_le_add_right (hH k) _).trans (cost k))
      _ = _ := by simp [nsmul_eq_mul]
  have twice : Fintype.card K * (Fintype.card K * 2) =
      2 * (Fintype.card K * Fintype.card K) := by ring
  have sq : Fintype.card K * Fintype.card K ≤ Fintype.card K * (s ^ 2 * d) := by omega
  by_contra! bad
  exact (not_lt_of_ge sq) (Nat.mul_lt_mul_of_pos_left bad (by omega))

end ExtremeSide
```
