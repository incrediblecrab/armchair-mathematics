```lean
namespace RestorationPolynomial

open scoped BigOperators

variable {I K : Type} [Fintype I] [Fintype K]

def Restores (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) (j : K) (T : Finset K) : Prop :=
  ∃ A ⊆ T.biUnion W, f (flip (flip x (W j)) A) = f x

noncomputable def cores (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) (j : K) : Finset (Finset K) := by
  classical
  exact Finset.univ.filter fun T =>
    j ∉ T ∧ Restores f x W j T ∧
      ∀ V ⊆ T, Restores f x W j V → T.card ≤ V.card

theorem contains_core (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) (j : K) {T : Finset K}
    (hj : j ∉ T) (hr : Restores f x W j T) :
    ∃ V ∈ cores f x W j, V ⊆ T := by
  classical
  let L := T.powerset.filter (Restores f x W j)
  have ht : T ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hr⟩
  obtain ⟨V, hV, hmin⟩ := Finset.exists_min_image L Finset.card ⟨T, ht⟩
  obtain ⟨hv, hrest⟩ := Finset.mem_filter.mp hV
  have sub := Finset.mem_powerset.mp hv
  refine ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hj (sub h),
    hrest, ?_⟩, sub⟩
  intro Z hZ hz
  exact hmin Z (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hZ.trans sub), hz⟩)

theorem survivors (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) (hd : Pairwise fun j k => Disjoint (W j) (W k))
    (S : Finset K) :
    (S.filter fun j => ∀ T ∈ cores f x W j, ¬ T ⊆ S).card ≤ sensitivity f := by
  classical
  let G := S.filter fun j => ∀ T ∈ cores f x W j, ¬ T ⊆ S
  let U := S.biUnion W
  let L := U.powerset.filter fun D => f (flip x D) = f x
  have he : flip x (∅ : Finset I) = x := by
    funext i
    simp [flip]
  have hempty : ∅ ∈ L := by simp [L, he]
  obtain ⟨D, hm, hmax⟩ := Finset.exists_max_image L Finset.card ⟨∅, hempty⟩
  obtain ⟨hdU, hc⟩ := Finset.mem_filter.mp hm
  have hDU := Finset.mem_powerset.mp hdU
  have cap : (U \ D).card ≤ sensitivity f := by
    refine le_trans (b := sensitivityAt f (flip x D)) (Finset.card_le_card ?_)
      (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _))
    intro i hi
    obtain ⟨hiU, hiD⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have move : flip (flip x D) {i} = flip x (insert i D) := by
      funext k
      by_cases e : k = i
      · subst k; simp [flip, hiD]
      · simp [flip, e]
    intro same
    have hins : insert i D ⊆ U := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hiU
      · exact hDU hk
    have h := hmax (insert i D) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hins, move ▸ same.trans hc⟩)
    simp [hiD] at h
  have missing (j : ↥G) : ∃ i ∈ W j, i ∉ D := by
    by_contra! allin
    have move : flip (flip x (W j)) (D \ W j) = flip x D := by
      funext i
      by_cases h : i ∈ W j
      · simp [flip, h, allin i h]
      · simp [flip, h]
    have rest : Restores f x W j (S.erase j) := by
      refine ⟨D \ W j, ?_, move ▸ hc⟩
      intro i hi
      obtain ⟨hiD, hn⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp (hDU hiD)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr
        ⟨fun e => hn (e ▸ hik), hk⟩, hik⟩
    obtain ⟨V, hv, hs⟩ := contains_core f x W j (Finset.notMem_erase _ _) rest
    exact (Finset.mem_filter.mp j.property).2 V hv
      (hs.trans (Finset.erase_subset _ _))
  choose pick hpick hout using missing
  let loc : ↥G → ↥(U \ D) := fun j =>
    ⟨pick j, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
      ⟨j, (Finset.mem_filter.mp j.property).1, hpick j⟩, hout j⟩⟩
  have inj : Function.Injective loc := by
    intro a b heq
    apply Subtype.ext
    by_contra ne
    have e : pick a = pick b := congrArg Subtype.val heq
    exact Finset.disjoint_left.mp (hd ne) (hpick a) (e.symm ▸ hpick b)
  have size : G.card ≤ (U \ D).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective loc inj
  exact size.trans cap

private def Aff {J : Type} [DecidableEq J] (F : (J → ℝ) → ℝ) : Prop :=
  ∀ p a, F p = (1 - p a) * F (Function.update p a 0) +
    p a * F (Function.update p a 1)

private theorem aff_sum {J H : Type} [DecidableEq J] (V : Finset H)
    (g : H → (J → ℝ) → ℝ) (hg : ∀ j ∈ V, Aff (g j)) :
    Aff (fun p => ∑ j ∈ V, g j p) := by
  intro p a
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => hg j hj p a

private theorem aff_prod {J : Type} [DecidableEq J] (T : Finset J) :
    Aff (fun p => ∏ i ∈ T, p i) := by
  intro p a
  change (∏ i ∈ T, p i) =
    (1 - p a) * (∏ i ∈ T, Function.update p a 0 i) +
    p a * (∏ i ∈ T, Function.update p a 1 i)
  by_cases ha : a ∈ T
  · have aux (v : ℝ) : (∏ i ∈ T, Function.update p a v i) =
        v * ∏ i ∈ T.erase a, p i := by
      rw [← Finset.mul_prod_erase T (Function.update p a v) ha,
        Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi =>
        Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [aux 0, aux 1, ← Finset.mul_prod_erase T p ha]
    ring
  · have aux (v : ℝ) : (∏ i ∈ T, Function.update p a v i) = ∏ i ∈ T, p i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hia : i ≠ a := by
        intro e
        subst i
        exact ha hi
      exact Function.update_of_ne hia _ _
    rw [aux 0, aux 1]
    ring

private theorem box {J : Type} [Fintype J] [DecidableEq J]
    (F : (J → ℝ) → ℝ) (aff : Aff F)
    (corner : ∀ S : Finset J, 0 ≤ F (fun i => if i ∈ S then 1 else 0))
    (p : J → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : 0 ≤ F p := by
  suffices h : ∀ T : Finset J, ∀ v : J → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      (∀ i ∉ T, v i = 0 ∨ v i = 1) → 0 ≤ F v by
    exact h Finset.univ p hp (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro v _ h
    let S := Finset.univ.filter fun i => v i = 1
    have eq : v = fun i => if i ∈ S then 1 else 0 := by
      funext i
      rcases h i (by simp) with hi | hi <;> simp [S, hi]
    rw [eq]
    exact corner S
  | @insert a T _ ih =>
    intro v hv h
    have side (b : ℝ) (hb : b = 0 ∨ b = 1) :
        0 ≤ F (Function.update v a b) := by
      apply ih
      · intro i
        by_cases e : i = a
        · subst i; rcases hb with rfl | rfl <;> simp
        · simpa [Function.update_of_ne e] using hv i
      · intro i hi
        by_cases e : i = a
        · subst i; simpa using hb
        · simpa [Function.update_of_ne e] using h i (by simp [e, hi])
    rw [aff v a]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hv a).2) (side 0 (Or.inl rfl)))
      (mul_nonneg (hv a).1 (side 1 (Or.inr rfl)))

private theorem corner_prod {J : Type} [DecidableEq J] (T S : Finset J) :
    (∏ i ∈ T, if i ∈ S then (1 : ℝ) else 0) =
      if T ⊆ S then 1 else 0 := by
  by_cases h : T ⊆ S
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i hi => if_pos (h hi)
  · rw [if_neg h]
    obtain ⟨i, hi, hn⟩ : ∃ i ∈ T, i ∉ S := by
      by_contra! allin
      exact h allin
    exact Finset.prod_eq_zero hi (if_neg hn)

theorem restoration_polynomial (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) (hd : Pairwise fun j k => Disjoint (W j) (W k))
    (p : K → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∑ j, p j ≤ (sensitivity f : ℝ) +
      ∑ j, ∑ T ∈ cores f x W j, ∏ i ∈ insert j T, p i := by
  classical
  let L (v : K → ℝ) := ∑ j, v j
  let R (v : K → ℝ) :=
    ∑ j, ∑ T ∈ cores f x W j, ∏ i ∈ insert j T, v i
  have hl : Aff L := by
    apply aff_sum
    intro j _
    simpa using aff_prod ({j} : Finset K)
  have hr : Aff R := by
    apply aff_sum
    intro j _
    apply aff_sum
    intro T _
    exact aff_prod _
  let F (v : K → ℝ) := (sensitivity f : ℝ) + R v - L v
  have af : Aff F := by
    intro v a
    unfold F
    linear_combination hr v a - hl v a
  apply sub_nonneg.mp
  apply box F af _ p hp
  intro S
  let G := S.filter fun j => ∀ T ∈ cores f x W j, ¬ T ⊆ S
  let cost (j : K) (T : Finset K) : ℝ := if insert j T ⊆ S then 1 else 0
  have non (j : K) (T : Finset K) : 0 ≤ cost j T := by
    unfold cost; split <;> norm_num
  have per (j : K) :
      (if j ∈ S then (1 : ℝ) else 0) ≤
        (if j ∈ G then 1 else 0) + ∑ T ∈ cores f x W j, cost j T := by
    have hn := Finset.sum_nonneg (s := cores f x W j) (fun T _ => non j T)
    by_cases hj : j ∈ S
    · by_cases hg : j ∈ G
      · simpa [hj, hg] using hn
      · obtain ⟨T, ht, hsub⟩ : ∃ T ∈ cores f x W j, T ⊆ S := by
          by_contra! h
          exact hg (Finset.mem_filter.mpr ⟨hj, h⟩)
        have hi : insert j T ⊆ S := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hj
          · exact hsub hk
        have h1 := Finset.single_le_sum (fun Z (_ : Z ∈ cores f x W j) => non j Z) ht
        simpa only [hj, hg, if_true, if_false, zero_add, cost, hi] using h1
    · have hg : j ∉ G := fun h => hj (Finset.mem_filter.mp h).1
      simpa [hj, hg] using hn
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun j _ => per j)
  have hG : (G.card : ℝ) ≤ sensitivity f := by
    exact_mod_cast survivors f x W hd S
  apply sub_nonneg.mpr
  change (∑ j, if j ∈ S then (1 : ℝ) else 0) ≤
    (sensitivity f : ℝ) + ∑ j, ∑ T ∈ cores f x W j,
      ∏ i ∈ insert j T, if i ∈ S then 1 else 0
  simp_rw [corner_prod]
  rw [Finset.sum_add_distrib] at sum
  have count : (∑ j, if j ∈ G then (1 : ℝ) else 0) = G.card := by
    simp
  rw [count] at sum
  exact sum.trans (add_le_add hG le_rfl)

end RestorationPolynomial
```
