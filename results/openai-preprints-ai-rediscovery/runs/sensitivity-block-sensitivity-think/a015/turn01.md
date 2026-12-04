```lean
namespace CeilingSeed

variable {I : Type} [Fintype I] [DecidableEq I]

def roof (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun i => f (insert i X) = true

def down (f : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => f (X.erase i) ≠ f X

variable {f : Finset I → Bool}

private theorem memRoof {i : I} {X : Finset I} :
    i ∈ roof f X ↔ f (insert i X) = true := by
  simp [roof]

private theorem selfRoof {X : Finset I} (hx : f X = true) : X ⊆ roof f X := by
  intro i hi
  exact memRoof.mpr (by simpa only [Finset.insert_eq_of_mem hi] using hx)

private def Frozen (f : Finset I → Bool) : Prop :=
  ∀ (X : Finset I) (i : I), i ∈ X → f X = false → f (X.erase i) = true →
    roof f X = ∅ ∧ down f X = {i}

private theorem frozen_of_budget {s : ℕ} (hs : 0 < s)
    (h0 : ∀ X, f X = false → (roof f X).card + s * (down f X).card ≤ s) :
    Frozen f := by
  intro X i hi hx he
  have hm : i ∈ down f X := by simp [down, hi, hx, he]
  have h1 : 1 ≤ (down f X).card := Finset.card_pos.mpr ⟨i, hm⟩
  have hm1 := Nat.mul_le_mul_left s h1
  simp only [Nat.mul_one] at hm1
  have hb := h0 X hx
  have h2 : (down f X).card ≤ 1 := by
    by_contra! hn
    have hm2 := Nat.mul_le_mul_left s (show 2 ≤ (down f X).card by omega)
    rw [Nat.mul_two] at hm2
    omega
  refine ⟨Finset.card_eq_zero.mp (by omega), ?_⟩
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm)
    (by simpa using h2)).symm

private theorem roof_step (fr : Frozen f) {X : Finset I} {i : I}
    (hx : f X = true) (hy : f (insert i X) = true) :
    roof f (insert i X) = roof f X := by
  by_cases hi : i ∈ X
  · rw [Finset.insert_eq_of_mem hi]
  ext j
  rw [memRoof, memRoof]
  by_cases hj : j ∈ X
  · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (a := i) hj),
        Finset.insert_eq_of_mem hj, hy, hx]
  by_cases hji : j = i
  · subst j
    simp [hy]
  have hij := Ne.symm hji
  have ej : (insert j (insert i X)).erase j = insert i X := by simp [hji, hj]
  have ei : (insert j (insert i X)).erase i = insert j X := by
    rw [Finset.insert_comm j i]
    simp [hij, hi]
  constructor
  · intro hboth
    by_contra hn
    have hz : f (insert j X) = false := by cases e : f (insert j X) <;> simp_all
    have dead := fr (insert j X) j (Finset.mem_insert_self _ _) hz
      (by simpa [hj] using hx)
    have hm : i ∈ roof f (insert j X) := memRoof.mpr (by
      rw [Finset.insert_comm i j]
      exact hboth)
    simpa [dead.1] using hm
  · intro hz
    by_contra hn
    have hb : f (insert j (insert i X)) = false := by
      cases e : f (insert j (insert i X)) <;> simp_all
    have dead := fr (insert j (insert i X)) j (Finset.mem_insert_self _ _) hb
      (by simpa only [ej] using hy)
    have him : i ∈ insert j (insert i X) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hm : i ∈ down f (insert j (insert i X)) := by
      simp [down, him, ei, hz, hb]
    rw [dead.2] at hm
    exact hij (Finset.mem_singleton.mp hm)

private theorem interval_true (fr : Frozen f) {A U : Finset I}
    (ha : f A = true) (hAU : A ⊆ U) (hu : U ⊆ roof f A) :
    f U = true ∧ roof f U = roof f A := by
  have grow (D : Finset I) : D ⊆ roof f A →
      f (D ∪ A) = true ∧ roof f (D ∪ A) = roof f A := by
    induction D using Finset.induction_on with
    | empty =>
      intro _
      simpa using And.intro ha (rfl : roof f A = roof f A)
    | @insert i D _ ih =>
      intro hd
      obtain ⟨hx, hr⟩ := ih ((Finset.subset_insert i D).trans hd)
      have hi : i ∈ roof f (D ∪ A) := by
        rw [hr]
        exact hd (Finset.mem_insert_self _ _)
      have hy := memRoof.mp hi
      simpa only [Finset.insert_union] using And.intro hy ((roof_step fr hx hy).trans hr)
  simpa only [Finset.union_eq_left.mpr hAU] using grow U hu

private theorem near_roof (fr : Frozen f) {A U : Finset I}
    (ha : f A = true) (hu : f U = true) (hau : A ⊆ U)
    (hc : (U \ roof f A).card ≤ 1) : roof f U = roof f A := by
  by_cases hsub : U ⊆ roof f A
  · exact (interval_true fr ha hau hsub).2
  obtain ⟨i, hi, hn⟩ : ∃ i ∈ U, i ∉ roof f A := by
    by_contra! h
    exact hsub (by intro j hj; exact h j hj)
  have he : U \ roof f A = {i} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hi, hn⟩))
      (by simpa using hc)).symm
  let V := U ∩ roof f A
  have hav : A ⊆ V := by
    intro k hk
    exact Finset.mem_inter.mpr ⟨hau hk, selfRoof ha hk⟩
  have hvr : V ⊆ roof f A := by intro k hk; exact (Finset.mem_inter.mp hk).2
  obtain ⟨hv, hr⟩ := interval_true fr ha hav hvr
  have ins : insert i V = U := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [hi]
    · have hnot : k ∉ U \ roof f A := by rw [he]; simpa using hki
      simp only [Finset.mem_insert, V, Finset.mem_inter]
      constructor
      · rintro (h | h)
        · exact (hki h).elim
        · exact h.1
      · intro hk
        refine Or.inr ⟨hk, ?_⟩
        by_contra hk'
        exact hnot (Finset.mem_sdiff.mpr ⟨hk, hk'⟩)
  have hs := roof_step fr hv (show f (insert i V) = true by simpa only [ins] using hu)
  rw [ins] at hs
  exact hs.trans hr

private theorem two_conflicts (fr : Frozen f) {A B : Finset I}
    (ha : f A = true) (hb : f B = true) (hne : roof f A ≠ roof f B) :
    2 ≤ ((Finset.univ \ roof f A) ∩ B).card + ((Finset.univ \ roof f B) ∩ A).card := by
  let U := A ∪ B
  have hAU : A ⊆ U := by intro i hi; exact Finset.mem_union_left _ hi
  have hBU : B ⊆ U := by intro i hi; exact Finset.mem_union_right _ hi
  have clean (X Y : Finset I) (hx : f X = true) :
      (X ∪ Y) \ roof f X = (Finset.univ \ roof f X) ∩ Y := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
      Finset.mem_univ, true_and]
    have h : i ∈ X → i ∈ roof f X := fun hi => selfRoof hx hi
    tauto
  have eA : U \ roof f A = (Finset.univ \ roof f A) ∩ B := clean A B ha
  have eB : U \ roof f B = (Finset.univ \ roof f B) ∩ A := by
    change (A ∪ B) \ roof f B = _
    rw [Finset.union_comm A B]
    exact clean B A hb
  rw [← eA, ← eB]
  by_contra! hn
  have sub (X : Finset I) (hz : (U \ roof f X).card = 0) : U ⊆ roof f X := by
    intro i hi
    by_contra h
    have hm : i ∈ U \ roof f X := Finset.mem_sdiff.mpr ⟨hi, h⟩
    simpa [Finset.card_eq_zero.mp hz] using hm
  have hz : (U \ roof f A).card = 0 ∨ (U \ roof f B).card = 0 := by omega
  have hu : f U = true := by
    rcases hz with h | h
    · exact (interval_true fr ha hAU (sub A h)).1
    · exact (interval_true fr hb hBU (sub B h)).1
  exact hne ((near_roof fr ha hu hAU (by omega)).symm.trans
    (near_roof fr hb hu hBU (by omega)))

private theorem roof_cover (fr : Frozen f) {s : ℕ} (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (roof f X).card + s * (down f X).card ≤ s)
    (T : Finset I) :
    ∃ H : Finset I, H.card ≤ s ∧
      ∀ A, f A = true → roof f A = T → (H ∩ A).Nonempty := by
  classical
  let Q := Finset.univ.filter fun X : Finset I => X ⊆ T ∧ f X = false
  have q0 : ∅ ∈ Q := by simp [Q, hroot]
  obtain ⟨X, hX, hmax⟩ := Q.exists_max_image (fun X => X.card) ⟨∅, q0⟩
  have ht : X ⊆ T ∧ f X = false := (Finset.mem_filter.mp hX).2
  refine ⟨T \ X, ?_, ?_⟩
  · have sub : T \ X ⊆ roof f X := by
      intro i hi
      obtain ⟨hiT, hiX⟩ := Finset.mem_sdiff.mp hi
      apply memRoof.mpr
      by_contra hn
      have hz : f (insert i X) = false := by cases e : f (insert i X) <;> simp_all
      have hsub : insert i X ⊆ T := by
        intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · simpa only [h] using hiT
        · exact ht.1 h
      have hq : insert i X ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hz⟩
      have hh := hmax (insert i X) hq
      simpa [hiX] using hh
    exact (Finset.card_le_card sub).trans (by have h := h0 X ht.2; omega)
  · intro A ha hr
    by_contra hnone
    have hAX : A ⊆ X := by
      intro i hi
      by_contra hn
      have hiT : i ∈ T := by rw [← hr]; exact selfRoof ha hi
      exact hnone ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiT, hn⟩, hi⟩⟩
    have hXR : X ⊆ roof f A := by rw [hr]; exact ht.1
    have hx := (interval_true fr ha hAX hXR).1
    simp [ht.2] at hx

private theorem guard_bound (fr : Frozen f) {s : ℕ} (hroot : f ∅ = false)
    (h1 : ∀ X, f X = true →
      (Finset.univ \ roof f X).card + s * (down f X).card ≤ s ^ 2) :
    ∀ A, f A = true → (Finset.univ \ roof f A).card + s ≤ s ^ 2 := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro ha; simp [hroot] at ha
  | @insert i X hi ih =>
    intro hy
    by_cases hx : f X = true
    · rw [roof_step fr hx hy]
      exact ih hx
    · have hm : i ∈ down f (insert i X) := by simp [down, hi, hy, hx]
      have hc : 1 ≤ (down f (insert i X)).card := Finset.card_pos.mpr ⟨i, hm⟩
      have hmul := Nat.mul_le_mul_left s hc
      simp only [Nat.mul_one] at hmul
      exact (Nat.add_le_add_left hmul _).trans (h1 _ hy)

private theorem count_load {J : Type} [Fintype J] (B : J → Finset I) (w : J → ℝ)
    (hl : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) (T : Finset I) :
    (∑ j, w j * ((T ∩ B j).card : ℝ)) ≤ T.card := by
  classical
  have eqn (j : J) : w j * ((T ∩ B j).card : ℝ) =
      ∑ i ∈ T, if i ∈ B j then w j else 0 := by
    rw [← Finset.sum_filter]
    have he : T.filter (fun i => i ∈ B j) = T ∩ B j := by ext i; simp
    simp [he, nsmul_eq_mul, mul_comm]
  calc
    _ = ∑ j, ∑ i ∈ T, if i ∈ B j then w j else 0 :=
      Finset.sum_congr rfl fun j _ => eqn j
    _ = ∑ i ∈ T, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum fun i _ => hl i
    _ = _ := by simp

/-- At side-price ratio `q = L = s`, no table has fractional packing mass
strictly above `s²`. In particular this excludes the remaining `(3,3)` budget.
The accepting blocks need not be disjoint, distinct, or minimal. -/
theorem no_ceiling_seed {J : Type} [Fintype J] (s : ℕ) (hs : 0 < s)
    (f : Finset I → Bool) (hroot : f ∅ = false)
    (h0 : ∀ X, f X = false → (roof f X).card + s * (down f X).card ≤ s)
    (h1 : ∀ X, f X = true →
      (Finset.univ \ roof f X).card + s * (down f X).card ≤ s ^ 2)
    (B : J → Finset I) (hb : ∀ j, f (B j) = true)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hl : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    (∑ j, w j) ≤ (s : ℝ) ^ 2 := by
  classical
  have fr := frozen_of_budget hs h0
  choose H hH hit using fun j : J => roof_cover fr hroot h0 (roof f (B j))
  let G (j : J) := Finset.univ \ roof f (B j)
  let C (j k : J) : ℝ := ((G j ∩ B k).card : ℝ) + ((H j ∩ B k).card : ℝ)
  have row (j : J) : (∑ k, w k * C j k) ≤ (s : ℝ) ^ 2 := by
    have cap : (G j).card + (H j).card ≤ s ^ 2 :=
      (Nat.add_le_add_left (hH j) _).trans (guard_bound fr hroot h1 _ (hb j))
    dsimp only [C]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    exact (add_le_add (count_load B w hl (G j)) (count_load B w hl (H j))).trans
      (by exact_mod_cast cap)
  have pair (j k : J) : (2 : ℝ) ≤ C j k + C k j := by
    by_cases h : roof f (B k) = roof f (B j)
    · have a : 1 ≤ (H j ∩ B k).card := Finset.card_pos.mpr (hit j _ (hb k) h)
      have b : 1 ≤ (H k ∩ B j).card := Finset.card_pos.mpr (hit k _ (hb j) h.symm)
      have ar : (1 : ℝ) ≤ ((H j ∩ B k).card : ℝ) := by exact_mod_cast a
      have br : (1 : ℝ) ≤ ((H k ∩ B j).card : ℝ) := by exact_mod_cast b
      dsimp only [C]
      linarith [Nat.cast_nonneg (α := ℝ) (G j ∩ B k).card,
        Nat.cast_nonneg (α := ℝ) (G k ∩ B j).card]
    · have a : 2 ≤ (G j ∩ B k).card + (G k ∩ B j).card :=
        two_conflicts fr (hb j) (hb k) (Ne.symm h)
      have ar : (2 : ℝ) ≤ ((G j ∩ B k).card : ℝ) + ((G k ∩ B j).card : ℝ) := by
        exact_mod_cast a
      dsimp only [C]
      linarith [Nat.cast_nonneg (α := ℝ) (H j ∩ B k).card,
        Nat.cast_nonneg (α := ℝ) (H k ∩ B j).card]
  let W := ∑ j, w j
  let S := ∑ j, w j * ∑ k, w k * C j k
  have cross : (∑ j, w j * ∑ k, w k * C k j) = S := by
    dsimp only [S]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have dbl : W * (W * 2) ≤ S + S := by
    calc
      _ = ∑ j, w j * ∑ k, w k * 2 := by simp only [W, Finset.sum_mul]
      _ ≤ ∑ j, w j * ∑ k, w k * (C j k + C k j) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hw j)
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pair j k) (hw k)
      _ = S + (∑ j, w j * ∑ k, w k * C k j) := by
        simp only [S, mul_add, Finset.sum_add_distrib]
      _ = S + S := by rw [cross]
  have cap : S ≤ W * (s : ℝ) ^ 2 := by
    dsimp only [S, W]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (row j) (hw j)
  change W ≤ (s : ℝ) ^ 2
  by_contra! hn
  have hp : 0 < W := lt_of_le_of_lt (sq_nonneg _) hn
  have hlt := mul_lt_mul_of_pos_left hn hp
  nlinarith only [dbl, cap, hlt]

end CeilingSeed
```
