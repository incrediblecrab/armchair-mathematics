```lean
namespace BatchRestore

open scoped Classical

noncomputable def bucket {I J C : Type} [Fintype J]
    (W : J → Finset I) (a : J → C) (c : C) : Finset I := by
  classical
  exact (Finset.univ.filter fun j => a j = c).biUnion W

private theorem anchor {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (u : ℕ)
    (hu : ∀ y, f y = f x → sensitivityAt f y ≤ u) (U : Finset I) :
    ∃ A : Finset I, A ⊆ U ∧ f (flip x A) = f x ∧ (U \ A).card ≤ u := by
  classical
  let D := U.powerset.filter fun A => f (flip x A) = f x
  have hzero : flip x (∅ : Finset I) = x := by
    funext j
    simp [flip]
  have hD : (∅ : Finset I) ∈ D := by simp [D, hzero]
  obtain ⟨A, ha, hmax⟩ := Finset.exists_max_image D (fun A => A.card) ⟨_, hD⟩
  obtain ⟨hsub, hred⟩ := Finset.mem_filter.mp ha
  have hAU := Finset.mem_powerset.mp hsub
  refine ⟨A, hAU, hred, le_trans ?_ (hu _ hred)⟩
  unfold sensitivityAt
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjU, hjA⟩ := Finset.mem_sdiff.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have move : flip (flip x A) {j} = flip x (insert j A) := by
    funext v
    by_cases hv : v = j
    · subst v; simp [flip, hjA]
    · simp [flip, hv]
  rw [move]
  intro same
  have hnew : insert j A ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hjU, hAU⟩),
      same.trans hred⟩
  have h := hmax (insert j A) hnew
  simp [hjA] at h

private theorem recolor_count {J C : Type} [Fintype J] [Fintype C] [Nonempty C]
    (v : (J → C) → J → C → ℕ) (lo cap : ℕ)
    (indep : ∀ (a : J → C) i c d, v (Function.update a i d) i c = v a i c)
    (low : ∀ a i, lo ≤ ∑ c, v a i c)
    (diag : ∀ a, (∑ i, v a i (a i)) ≤ cap) :
    Fintype.card J * lo ≤ Fintype.card C * cap := by
  classical
  have interchange (i : J) :
      (∑ a : J → C, ∑ c : C, v a i c) =
        ∑ a : J → C, ∑ _ : C, v a i (a i) := by
    let τ : ((J → C) × C) → ((J → C) × C) :=
      fun p => (Function.update p.1 i p.2, p.1 i)
    have inv : Function.Involutive τ := by
      rintro ⟨a, c⟩
      apply Prod.ext
      · funext j
        by_cases hj : j = i
        · subst j; simp [τ]
        · simp [τ, Function.update_of_ne hj]
      · simp [τ]
    let E : ((J → C) × C) ≃ ((J → C) × C) := ⟨τ, τ, inv, inv⟩
    let g (p : (J → C) × C) := v p.1 i (p.1 i)
    have eq : (∑ p : (J → C) × C, v p.1 i p.2) =
        ∑ p : (J → C) × C, g p := by
      calc
        _ = ∑ p : (J → C) × C, g (E p) := by
          apply Finset.sum_congr rfl
          rintro ⟨a, c⟩ _
          change v a i c = v (Function.update a i c) i ((Function.update a i c) i)
          rw [Function.update_self, indep]
        _ = _ := Equiv.sum_comp E g
    simpa only [Fintype.sum_prod_type, g] using eq
  let N := Fintype.card (J → C)
  have pos : 0 < N := Fintype.card_pos
  have bound : N * (Fintype.card J * lo) ≤ N * (Fintype.card C * cap) := calc
    _ = ∑ _a : J → C, ∑ _i : J, lo := by simp [N]
    _ ≤ ∑ a : J → C, ∑ i : J, ∑ c : C, v a i c :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => low a i
    _ = ∑ i : J, ∑ a : J → C, ∑ c : C, v a i c := Finset.sum_comm
    _ = ∑ i : J, ∑ a : J → C, ∑ _ : C, v a i (a i) := by simp_rw [interchange]
    _ = ∑ a : J → C, ∑ i : J, ∑ _ : C, v a i (a i) := Finset.sum_comm
    _ = ∑ a : J → C, Fintype.card C * ∑ i : J, v a i (a i) := by
      simp [Finset.mul_sum]
    _ ≤ ∑ _a : J → C, Fintype.card C * cap :=
      Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (diag a)
    _ = _ := by simp [N]
  by_contra! h
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_left h pos)

/-- If `m(k+1) > t²u` for an `m`-row packing and `t` batch labels, one
opposite-colored row endpoint has restorations in all but `k` batches.
Their exterior supports are disjoint, and each restoration fills its
entire batch except for at most `u` coordinates. Only the sensitivity
on the base-color side is used. -/
theorem parallel_restorations {I J C : Type} [Fintype I] [Fintype J]
    [Fintype C] [Nonempty C]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : J → Finset I)
    (hd : Pairwise fun i j => Disjoint (W i) (W j))
    (hit : ∀ i, f (flip x (W i)) ≠ f x)
    (u k : ℕ) (hu : ∀ y, f y = f x → sensitivityAt f y ≤ u)
    (large : Fintype.card C ^ 2 * u < Fintype.card J * (k + 1)) :
    ∃ (a : J → C) (i : J) (G : Finset C) (A : C → Finset I),
      Fintype.card C ≤ G.card + k ∧
      (Pairwise fun c d => Disjoint (A c \ W i) (A d \ W i)) ∧
      ∀ c ∈ G, W i ⊆ A c ∧ A c ≠ W i ∧
        A c ⊆ W i ∪ bucket W a c ∧ f (flip x (A c)) = f x ∧
        ((W i ∪ bucket W a c) \ A c).card ≤ u := by
  classical
  choose top sub red holes using anchor f x u hu
  let zone (a : J → C) (i : J) (c : C) := W i ∪ bucket W a c
  let v (a : J → C) (i : J) (c : C) : ℕ :=
    if W i ⊆ top (zone a i c) then 0 else 1
  have ind (a : J → C) (i : J) (c d : C) :
      v (Function.update a i d) i c = v a i c := by
    have eq : zone (Function.update a i d) i c = zone a i c := by
      ext z
      by_cases hz : z ∈ W i
      · simp [zone, hz]
      · simp only [zone, Finset.mem_union, hz, false_or, bucket, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨j, hj, hm⟩ <;> refine ⟨j, ?_, hm⟩
        all_goals have ne : j ≠ i := by rintro rfl; exact hz hm
        · simpa [Function.update_of_ne ne] using hj
        · simpa [Function.update_of_ne ne] using hj
    simp only [v, eq]
  have own (a : J → C) (c : C) :
      (∑ i : J, if a i = c then v a i c else 0) ≤ u := by
    let U := bucket W a c
    let S := Finset.univ.filter fun i : J => a i = c ∧ ¬ W i ⊆ top U
    have inside (i : J) (h : a i = c) : W i ⊆ U := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hz⟩
    have miss (i : S) : ∃ z, z ∈ W i.val ∧ z ∈ U \ top U := by
      obtain ⟨hi, hn⟩ := (Finset.mem_filter.mp i.property).2
      have ex : ∃ z ∈ W i.val, z ∉ top U := by
        by_contra! h
        exact hn (fun _ hz => h _ hz)
      obtain ⟨z, hz, hno⟩ := ex
      exact ⟨z, hz, Finset.mem_sdiff.mpr ⟨inside _ hi hz, hno⟩⟩
    choose p hp hm using miss
    let pick (i : S) : ↥(U \ top U) := ⟨p i, hm i⟩
    have inj : Function.Injective pick := by
      intro i j he
      by_contra ne
      have diff : i.val ≠ j.val := fun h => ne (Subtype.ext h)
      have same : p i = p j := congrArg Subtype.val he
      exact Finset.disjoint_left.mp (hd diff) (hp i) (same ▸ hp j)
    calc
      _ = ∑ _i ∈ S, (1 : ℕ) := by
        dsimp only [S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : a i = c
        · have ez : zone a i c = U := Finset.union_eq_right.mpr (inside i h)
          by_cases hs : W i ⊆ top U <;> simp [v, h, ez, hs]
        · simp [h]
      _ = S.card := by simp
      _ ≤ (U \ top U).card := by simpa using Fintype.card_le_of_injective pick inj
      _ ≤ u := holes U
  have diag (a : J → C) : (∑ i, v a i (a i)) ≤ Fintype.card C * u := calc
    _ = ∑ i : J, ∑ c : C, if a i = c then v a i c else 0 := by simp
    _ = ∑ c : C, ∑ i : J, if a i = c then v a i c else 0 := Finset.sum_comm
    _ ≤ ∑ _c : C, u := Finset.sum_le_sum fun c _ => own a c
    _ = _ := by simp
  have ex : ∃ (a : J → C) (i : J), (∑ c, v a i c) ≤ k := by
    by_contra! h
    have bad := recolor_count v (k+1) (Fintype.card C * u) ind h diag
    exact (not_le_of_gt large) (by simpa [pow_two, Nat.mul_assoc] using bad)
  obtain ⟨a, i, hi⟩ := ex
  let G := Finset.univ.filter fun c : C => W i ⊆ top (zone a i c)
  have count : G.card + (∑ c : C, v a i c) = Fintype.card C := by
    have eg : G.card = ∑ c : C, if W i ⊆ top (zone a i c) then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp [G]
    rw [eg, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _c : C, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : W i ⊆ top (zone a i c) <;> simp [v, h]
      _ = _ := by simp
  refine ⟨a, i, G, fun c => top (zone a i c), by omega, ?_, ?_⟩
  · intro c d hcd
    apply Finset.disjoint_left.mpr
    intro z hc hd'
    have get (b : C) (hb : z ∈ top (zone a i b) \ W i) :
        ∃ j : J, a j = b ∧ z ∈ W j := by
      obtain ⟨hz, hout⟩ := Finset.mem_sdiff.mp hb
      have hbucket := (Finset.mem_union.mp (sub _ hz)).resolve_left hout
      simpa only [bucket, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and] using hbucket
    obtain ⟨j, hj, hz⟩ := get c hc
    obtain ⟨l, hl, hw⟩ := get d hd'
    have ne : j ≠ l := by rintro rfl; exact hcd (hj.symm.trans hl)
    exact Finset.disjoint_left.mp (hd ne) hz hw
  · intro c hc
    refine ⟨(Finset.mem_filter.mp hc).2, ?_, sub _, red _, holes _⟩
    intro eq
    exact hit i (eq ▸ red (zone a i c))

end BatchRestore
```
