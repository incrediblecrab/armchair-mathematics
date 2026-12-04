```lean
namespace CertificatePacking

noncomputable def neighbors {I J : Type} [Fintype J]
    (B D : J → Finset I) (j : J) : Finset J := by
  classical
  exact Finset.univ.filter fun k =>
    (∃ i ∈ B j, i ∈ B k) ∨
    (∃ i ∈ D j, i ∈ B k) ∨
    (∃ i ∈ D k, i ∈ B j)

private theorem extract_independent {J : Type}
    (N : J → Finset J) (hself : ∀ j, j ∈ N j)
    (hsym : ∀ j k, k ∈ N j → j ∈ N k)
    (w r : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j)
    (hbudget : ∀ j, (∑ k ∈ N j, w k) * r j ≤ 1)
    (U : Finset J) :
    ∃ S : Finset J, S ⊆ U ∧
      (∀ j ∈ S, ∀ k ∈ S, j ≠ k → k ∉ N j) ∧
      (∑ j ∈ U, w j * r j) ≤ (S.card : ℝ) := by
  classical
  induction U using Finset.strongInductionOn
  rename_i U ih
  by_cases hU : U.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image U r hU
    let V := U \ N p
    let T := U ∩ N p
    have hVU : V ⊆ U := fun _ h => (Finset.mem_sdiff.mp h).1
    have hpV : p ∉ V := fun h => (Finset.mem_sdiff.mp h).2 (hself p)
    have hlt : V ⊂ U := lt_of_le_of_ne hVU (fun he => hpV (by rwa [he]))
    obtain ⟨S, hSV, hfree, hscore⟩ := ih V hlt
    have hpS : p ∉ S := fun h => hpV (hSV h)
    have hTN : T ⊆ N p := fun _ h => (Finset.mem_inter.mp h).2
    have hmass : (∑ k ∈ T, w k) ≤ ∑ k ∈ N p, w k :=
      Finset.sum_le_sum_of_subset_of_nonneg hTN (fun k _ _ => hw k)
    have hcost : (∑ k ∈ T, w k * r k) ≤ 1 := calc
      _ ≤ ∑ k ∈ T, w k * r p := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_inter.mp hk).1) (hw k)
      _ = (∑ k ∈ T, w k) * r p := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k ∈ N p, w k) * r p := mul_le_mul_of_nonneg_right hmass (hr p)
      _ ≤ 1 := hbudget p
    have hd : Disjoint V T := Finset.disjoint_left.mpr fun _ hv ht =>
      (Finset.mem_sdiff.mp hv).2 (hTN ht)
    have hu : V ∪ T = U := by
      ext k
      by_cases hk : k ∈ N p <;> simp [V, T, hk]
    refine ⟨insert p S, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with he | hs
      · exact he.symm ▸ hp
      · exact hVU (hSV hs)
    · intro j hj k hk hjk
      by_cases hjp : j = p
      · subst j
        have hkS := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)
        exact (Finset.mem_sdiff.mp (hSV hkS)).2
      · have hjS := (Finset.mem_insert.mp hj).resolve_left hjp
        by_cases hkp : k = p
        · subst k
          exact fun h => (Finset.mem_sdiff.mp (hSV hjS)).2 (hsym j p h)
        · exact hfree j hjS k ((Finset.mem_insert.mp hk).resolve_left hkp) hjk
    · calc
        (∑ j ∈ U, w j * r j) =
            (∑ j ∈ V, w j * r j) + ∑ j ∈ T, w j * r j := by
              rw [← Finset.sum_union hd, hu]
        _ ≤ (S.card : ℝ) + 1 := add_le_add hscore hcost
        _ = ((insert p S).card : ℝ) := by simp [hpS]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hU
    subst U
    exact ⟨∅, by simp, by simp, by simp⟩

/-- A weighted certificate-conflict bound retaining the individual closed
neighborhood masses. The entire harmonic sum is witnessed at one input
of the base color. No integrality or uniform congestion assumption is needed. -/
theorem harmonic_certificate_packing {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B D : J → Finset I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hsep : ∀ j, Disjoint (D j) (B j))
    (hcert : ∀ j (Y : Finset I), B j ⊆ Y → Disjoint (D j) Y →
      f (flip x Y) ≠ f x) :
    ∃ y : I → Bool, f y = f x ∧
      (∑ j, w j / (∑ k ∈ neighbors B D j, w k)) ≤ (sensitivityAt f y : ℝ) := by
  classical
  let N := neighbors B D
  have hmem (j k : J) : k ∈ N j ↔
      (∃ i ∈ B j, i ∈ B k) ∨
      (∃ i ∈ D j, i ∈ B k) ∨
      (∃ i ∈ D k, i ∈ B j) := by
    simp [N, neighbors]
  have hzero : flip x (∅ : Finset I) = x := by
    funext i
    simp [flip]
  have hself (j : J) : j ∈ N j := by
    have hb : (B j).Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact hcert j ∅ (by simp [he]) (by simp) (by rw [hzero])
    obtain ⟨i, hi⟩ := hb
    exact (hmem j j).mpr (Or.inl ⟨i, hi, hi⟩)
  have hsym (j k : J) (h : k ∈ N j) : j ∈ N k := by
    apply (hmem k j).mpr
    rcases (hmem j k).mp h with ⟨i, hij, hik⟩ | h | h
    · exact Or.inl ⟨i, hik, hij⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  let M := fun j => ∑ k ∈ N j, w k
  have hM (j : J) : 0 ≤ M j := Finset.sum_nonneg fun k _ => hw k
  have hb (j : J) : (∑ k ∈ N j, w k) * (M j)⁻¹ ≤ 1 := by
    change M j * (M j)⁻¹ ≤ 1
    by_cases he : M j = 0 <;> simp [he]
  obtain ⟨S, _, hfree, hscore⟩ :=
    extract_independent N hself hsym w (fun j => (M j)⁻¹) hw
      (fun j => inv_nonneg.mpr (hM j)) hb Finset.univ
  let U := S.biUnion B
  let F := U.powerset.filter fun Y => f (flip x Y) = f x
  have hF : F.Nonempty := ⟨∅, by simp [F, hzero]⟩
  obtain ⟨Y, hY, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hYU : Y ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
  have hcolor : f (flip x Y) = f x := (Finset.mem_filter.mp hY).2
  have hmiss (j : ↥S) : ∃ i, i ∈ B j.val ∧ i ∉ Y := by
    by_contra hn
    have hsub : B j.val ⊆ Y := by
      intro i hi
      by_contra h
      exact hn ⟨i, hi, h⟩
    apply hcert j.val Y hsub _ hcolor
    apply Finset.disjoint_left.mpr
    intro i hi hiY
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp (hYU hiY)
    by_cases he : j.val = k
    · subst k
      exact Finset.disjoint_left.mp (hsep j.val) hi hik
    · exact hfree j.val j.property k hk he
        ((hmem j.val k).mpr (Or.inr (Or.inl ⟨i, hi, hik⟩)))
  choose a ha hout using hmiss
  let V := Finset.univ.filter fun i => f (flip (flip x Y) {i}) ≠ f (flip x Y)
  have haV (j : ↥S) : a j ∈ V := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro he
    have hstep : flip (flip x Y) {a j} = flip x (insert (a j) Y) := by
      funext i
      by_cases hi : i = a j
      · subst i
        simp [flip, hout j]
      · simp [flip, hi]
    have hm : insert (a j) Y ∈ F := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, by rw [← hstep, he, hcolor]⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i
        exact Finset.mem_biUnion.mpr ⟨j.val, j.property, ha j⟩
      · exact hYU h
    have hh := hmax (insert (a j) Y) hm
    simpa [hout j] using hh
  let g : ↥S → ↥V := fun j => ⟨a j, haV j⟩
  have hg : Function.Injective g := by
    intro j k he
    apply Subtype.ext
    by_contra hne
    have he' : a j = a k := congrArg (fun t : ↥V => t.val) he
    exact hfree j.val j.property k.val k.property hne
      ((hmem j.val k.val).mpr (Or.inl ⟨a j, ha j, he' ▸ ha k⟩))
  have hcard : S.card ≤ V.card := by
    simpa using Fintype.card_le_of_injective g hg
  refine ⟨flip x Y, hcolor, ?_⟩
  calc
    _ ≤ (S.card : ℝ) := by simpa [div_eq_mul_inv, M, N] using hscore
    _ ≤ (V.card : ℝ) := by exact_mod_cast hcard

end CertificatePacking
```
