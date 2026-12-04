```lean
section
open Classical
open scoped BigOperators

/-- At a marked link `A ⊆ N(u)`, predict the blockers outside `N(x)` by
an arbitrary list `Q`. For each predicted trace, tilt the count of its
extensions by `z` per shared blocker. The sum of the `m`th powers of
these counts costs at most the number of independent sets with a listed
trace. The list need not contain all traces, and `x` need not be in `A`. -/
theorem common_blocker_trace_contraction {V : Type} [Fintype V]
    (G : SimpleGraph V) (hf : G.CliqueFree 4) {u x : V} (hux : G.Adj u x)
    (A : Finset V) (hA : ∀ a ∈ A, G.Adj u a) (Q : Finset V → Prop)
    (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hm : (1 + z)^m ≤ 2) :
    let C := A.filter (G.Adj x)
    let stable : Finset V → Prop := fun S => ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b
    let F := A.powerset.filter (fun I => stable I ∧ Q (I \ C))
    ∑ T ∈ F.image (fun I => I \ C),
      (∑ I ∈ F.filter (fun I => I \ C = T), z^(I ∩ C).card)^m ≤ (F.card : ℝ) := by
  classical
  intro C stable F
  have neAdj {a b : V} (h : G.Adj a b) : a ≠ b := by
    rintro rfl
    simp at h
  have hC : stable C := by
    intro a ha b hb hab
    obtain ⟨haA, hxa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hxb⟩ := Finset.mem_filter.mp hb
    have hua := hA a haA
    have hub := hA b hbA
    apply hf ({u, x, a, b} : Finset V)
    constructor
    · intro v hv w hw hvw
      change v ∈ ({u, x, a, b} : Finset V) at hv
      change w ∈ ({u, x, a, b} : Finset V) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with h | h | h | h <;> subst v <;>
        rcases hw with h | h | h | h <;> subst w <;>
        first | exact (hvw rfl).elim | assumption | exact SimpleGraph.Adj.symm (by assumption)
    · simp [neAdj hux, neAdj hua, neAdj hub, neAdj hxa, neAdj hxb, neAdj hab]
  have evalSub (U : Finset V) :
      ∑ J ∈ U.powerset, z^J.card = (1 + z)^U.card := by
    first
    | simpa [add_comm] using
        (Finset.prod_one_add (s := U) (f := fun _ : V => z)).symm
    | simpa [add_comm] using (Finset.prod_one_add (fun _ : V => z) U).symm
    | simpa [add_comm] using (Finset.prod_one_add U (fun _ : V => z)).symm
    | induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        have hout {J : Finset V} (hJ : J ∈ U.powerset) : a ∉ J :=
          fun h => ha (Finset.mem_powerset.mp hJ h)
        have hd : Disjoint U.powerset (U.powerset.image (insert a)) := by
          apply Finset.disjoint_left.mpr
          intro J hJ hj
          obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hj
          exact hout hJ (Finset.mem_insert_self _ _)
        have he : (insert a U).powerset =
            U.powerset ∪ U.powerset.image (insert a) := by
          ext J
          constructor
          · intro hJ
            have hs := Finset.mem_powerset.mp hJ
            by_cases h : a ∈ J
            · apply Finset.mem_union_right
              refine Finset.mem_image.mpr ⟨J.erase a, Finset.mem_powerset.mpr ?_,
                Finset.insert_erase h⟩
              intro b hb
              exact (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hb).2)).resolve_left
                (Finset.mem_erase.mp hb).1
            · apply Finset.mem_union_left
              apply Finset.mem_powerset.mpr
              intro b hb
              exact (Finset.mem_insert.mp (hs hb)).resolve_left (fun e => h (e ▸ hb))
          · intro hJ
            rcases Finset.mem_union.mp hJ with hJ | hJ
            · exact Finset.mem_powerset.mpr
                ((Finset.mem_powerset.mp hJ).trans (Finset.subset_insert _ _))
            · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hJ
              exact Finset.mem_powerset.mpr (Finset.insert_subset_insert _ (Finset.mem_powerset.mp hB))
        rw [he, Finset.sum_union hd, Finset.sum_image]
        · have hs : ∑ J ∈ U.powerset, z^(insert a J).card =
                (∑ J ∈ U.powerset, z^J.card) * z := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun J hJ => by rw [Finset.card_insert_of_notMem (hout hJ), pow_succ]
          rw [hs, ih, Finset.card_insert_of_notMem ha, pow_succ]
          ring
        · intro J hJ B hB e
          simpa [hout hJ, hout hB] using congrArg (fun D : Finset V => D.erase a) e
  let roots := F.image (fun I => I \ C)
  let fiber := fun T : Finset V => F.filter (fun I => I \ C = T)
  have localBound (T : Finset V) (hT : T ∈ roots) :
      (∑ I ∈ fiber T, z^(I ∩ C).card)^m ≤ ((fiber T).card : ℝ) := by
    obtain ⟨I₀, h₀, e₀⟩ := Finset.mem_image.mp hT
    obtain ⟨h₀A, h₀s, h₀Q⟩ := Finset.mem_filter.mp h₀
    have ht {a : V} (h : a ∈ T) : a ∈ I₀ ∧ a ∉ C := by
      rw [← e₀] at h
      exact Finset.mem_sdiff.mp h
    let U := C.filter (fun a => ∀ b ∈ T, ¬ G.Adj a b)
    have hu {a : V} (h : a ∈ U) : a ∈ C ∧ ∀ b ∈ T, ¬ G.Adj a b :=
      Finset.mem_filter.mp h
    have parts {J : Finset V} (hJ : J ⊆ U) :
        (T ∪ J) \ C = T ∧ (T ∪ J) ∩ C = J := by
      constructor
      · ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun h => h.1.elim id (fun hj => (h.2 (hu (hJ hj)).1).elim),
          fun h => ⟨Or.inl h, (ht h).2⟩⟩
      · ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun h => h.1.elim (fun h' => ((ht h').2 h.2).elim) id,
          fun h => ⟨Or.inr h, (hu (hJ h)).1⟩⟩
    have img : fiber T = U.powerset.image (fun J => T ∪ J) := by
      ext I
      constructor
      · intro hi
        obtain ⟨hiF, he⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, his, _⟩ := Finset.mem_filter.mp hiF
        refine Finset.mem_image.mpr ⟨I ∩ C, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro a ha
          obtain ⟨hai, hac⟩ := Finset.mem_inter.mp ha
          apply Finset.mem_filter.mpr
          refine ⟨hac, fun b hb => his a hai b ?_⟩
          rw [← he] at hb
          exact (Finset.mem_sdiff.mp hb).1
        · rw [← he]
          ext a
          by_cases h : a ∈ C <;> simp [h]
      · intro hi
        obtain ⟨J, hJU, rfl⟩ := Finset.mem_image.mp hi
        have hJ := Finset.mem_powerset.mp hJU
        have e := (parts hJ).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          ?_, by rwa [e, ← e₀]⟩, e⟩
        · intro a ha
          rcases Finset.mem_union.mp ha with h | h
          · exact Finset.mem_powerset.mp h₀A (ht h).1
          · exact (Finset.mem_filter.mp (hu (hJ h)).1).1
        · intro a ha b hb
          rcases Finset.mem_union.mp ha with ha | ha <;>
            rcases Finset.mem_union.mp hb with hb | hb
          · exact h₀s a (ht ha).1 b (ht hb).1
          · exact fun h => (hu (hJ hb)).2 a ha h.symm
          · exact (hu (hJ ha)).2 b hb
          · exact hC a (hu (hJ ha)).1 b (hu (hJ hb)).1
    have inj {J B : Finset V} (hJ : J ∈ U.powerset) (hB : B ∈ U.powerset)
        (e : T ∪ J = T ∪ B) : J = B := by
      simpa only [(parts (Finset.mem_powerset.mp hJ)).2, (parts (Finset.mem_powerset.mp hB)).2]
        using congrArg (fun S : Finset V => S ∩ C) e
    have hw : ∑ I ∈ fiber T, z^(I ∩ C).card = (1 + z)^U.card := by
      rw [img, Finset.sum_image]
      · rw [← evalSub]
        exact Finset.sum_congr rfl fun J hJ => by rw [(parts (Finset.mem_powerset.mp hJ)).2]
      · intro J hJ B hB e
        exact inj hJ hB e
    have hc : (fiber T).card = 2^U.card := by
      rw [img, Finset.card_image_of_injOn, Finset.card_powerset]
      intro J hJ B hB e
      exact inj hJ hB e
    rw [hw, hc, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ = ((1 + z)^m)^U.card := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hm _
  change (∑ T ∈ roots, (∑ I ∈ fiber T, z^(I ∩ C).card)^m) ≤ _
  calc
    _ ≤ ∑ T ∈ roots, ((fiber T).card : ℝ) := Finset.sum_le_sum localBound
    _ = _ := by
      have count (T : Finset V) :
          ((fiber T).card : ℝ) = ∑ I ∈ F, if I \ C = T then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        simp [fiber]
      simp_rw [count]
      rw [Finset.sum_comm]
      calc
        _ = ∑ _I ∈ F, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro I hi
          have h : I \ C ∈ roots := Finset.mem_image_of_mem _ hi
          simp [h]
        _ = _ := by simp

end
```
