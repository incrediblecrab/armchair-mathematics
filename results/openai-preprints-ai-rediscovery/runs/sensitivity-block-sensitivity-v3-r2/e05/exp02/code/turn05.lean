import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

theorem syn_floor_teach {A Z : Type} (F : A → Z → Bool) (q : ℕ)
    (T : Finset A) (ht : T.Nonempty) (hn : T.card < 2 ^ (q + 1)) :
    ∃ t ∈ T, ∃ Q : Finset Z, Q.card ≤ q ∧
      ∀ u ∈ T, (∀ z ∈ Q, F t z = F u z) → F t = F u := by
  classical
  induction q generalizing T with
  | zero =>
    obtain ⟨a, ha⟩ := ht
    refine ⟨a, ha, ∅, by simp, ?_⟩
    intro u hu _
    have h1 : T.card ≤ 1 := by norm_num at hn; omega
    exact congrArg F (Finset.card_le_one.mp h1 a ha u hu)
  | succ q ih =>
    obtain ⟨a, ha⟩ := ht
    by_cases same : ∀ u ∈ T, F a = F u
    · exact ⟨a, ha, ∅, by simp, fun u hu _ => same u hu⟩
    push Not at same
    obtain ⟨v, hv, hav⟩ := same
    obtain ⟨z, hz⟩ : ∃ z, F a z ≠ F v z := by
      by_contra! h
      exact hav (funext h)
    let U := T.filter fun t => F t z = F a z
    let V := T.filter fun t => F t z ≠ F a z
    have hd : Disjoint U V := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_filter.mp h').2 (Finset.mem_filter.mp h).2
    have huv : U ∪ V = T := by
      ext t
      by_cases h : F t z = F a z <;> simp [U, V, h]
    have hs := Finset.card_union_of_disjoint hd
    rw [huv] at hs
    rw [pow_succ] at hn
    obtain ⟨W, hw, hwcard, hwsub, hwtest⟩ :
        ∃ W : Finset A, W.Nonempty ∧ W.card < 2 ^ (q + 1) ∧ W ⊆ T ∧
          ∀ t ∈ W, ∀ u ∈ T, F t z = F u z → u ∈ W := by
      by_cases he : U.card ≤ V.card
      · refine ⟨U, ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩, by omega,
          Finset.filter_subset _ _, ?_⟩
        intro t ht u hu h
        exact Finset.mem_filter.mpr ⟨hu, h ▸ (Finset.mem_filter.mp ht).2⟩
      · refine ⟨V, ⟨v, Finset.mem_filter.mpr ⟨hv, Ne.symm hz⟩⟩, by omega,
          Finset.filter_subset _ _, ?_⟩
        intro t ht u hu h
        exact Finset.mem_filter.mpr ⟨hu, h ▸ (Finset.mem_filter.mp ht).2⟩
    obtain ⟨t, htw, Q, hq, htest⟩ := ih W hw hwcard
    refine ⟨t, hwsub htw, insert z Q, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hq)
    · intro u hu huq
      apply htest u (hwtest t htw u hu (huq z (Finset.mem_insert_self _ _)))
      exact fun w h => huq w (Finset.mem_insert_of_mem h)

noncomputable def syn_rel {G I : Type} [AddCommGroup G] [Fintype I]
    (g : G → Bool) (H : I → G) : Finset I :=
  Finset.univ.filter fun i => ∃ z, g (z + H i) ≠ g z

noncomputable def syn_cell {G : Type} [AddCommGroup G] [Fintype G]
    (g : G → Bool) (h : G) (b : Bool) : Finset G :=
  Finset.univ.filter fun t => g t = b ∧ g (t + h) ≠ g t

theorem syn_small_cell {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (q k : ℕ)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ k)
    (h : G) (b : Bool) (hn : (syn_cell g h b).Nonempty)
    (hs : (syn_cell g h b).card < 2 ^ (q + 1)) :
    (syn_rel g H).card ≤ (q + 2) * k := by
  classical
  obtain ⟨t, ht, Q, hQ, htest⟩ := syn_floor_teach (fun t z : G => g (z + t)) q
    (syn_cell g h b) hn hs
  let S (z : G) := Finset.univ.filter fun i => g (z + t + H i) ≠ g (z + t)
  let Q' : Finset G := insert 0 (insert h Q)
  have hQ' : Q'.card ≤ q + 2 := by
    have h1 := Finset.card_insert_le (0 : G) (insert h Q)
    have h2 := Finset.card_insert_le h Q
    dsimp only [Q']
    omega
  have hc : syn_rel g H ⊆ Q'.biUnion S := by
    intro i hi
    apply Finset.mem_biUnion.mpr
    by_contra! hmiss
    have hag (z : G) (hz : z ∈ Q') : g (z + t) = g (z + (t + H i)) := by
      simpa [S, add_assoc, eq_comm] using hmiss z hz
    obtain ⟨htb, htv⟩ := (Finset.mem_filter.mp ht).2
    have h0 : g t = g (t + H i) := by simpa using hag 0 (by simp [Q'])
    have hh : g (t + h) = g ((t + H i) + h) := by
      simpa [add_comm, add_left_comm, add_assoc] using hag h (by simp [Q'])
    have hm : t + H i ∈ syn_cell g h b := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h0.symm.trans htb, fun he => htv (hh.trans (he.trans h0.symm))⟩
    have he := htest (t + H i) hm (fun z hz =>
      hag z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)))
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hi).2
    exact hz (by simpa only [← add_assoc, sub_add_cancel] using (congrFun he (z - t)).symm)
  calc
    _ ≤ (Q'.biUnion S).card := Finset.card_le_card hc
    _ ≤ ∑ z ∈ Q', (S z).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ Q', k := Finset.sum_le_sum fun z _ => cap (z + t)
    _ = Q'.card * k := by simp
    _ ≤ (q + 2) * k := Nat.mul_le_mul_right k hQ'

theorem syn_dense_column {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (hcol : ∀ i, H i + H i = 0) (q k : ℕ)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ k)
    (hN : (q + 2) * k < (syn_rel g H).card) (i : I) (hi : i ∈ syn_rel g H) :
    2 ^ (q + 1) * 2 ≤ (Finset.univ.filter fun z => g (z + H i) ≠ g z).card := by
  classical
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hi).2
  have pos (b : Bool) : (syn_cell g (H i) b).Nonempty := by
    by_cases hb : g z = b
    · exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hz⟩⟩
    · have other : ∀ v w c : Bool, v ≠ w → w ≠ c → v = c := by decide
      refine ⟨z + H i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, other _ _ _ hz hb, ?_⟩⟩
      simpa only [add_assoc, hcol i, add_zero] using Ne.symm hz
  have lower (b : Bool) : 2 ^ (q + 1) ≤ (syn_cell g (H i) b).card := by
    by_contra! hh
    exact (Nat.not_le_of_lt hN) (syn_small_cell g H q k cap (H i) b (pos b) hh)
  let A := syn_cell g (H i) false
  let B := syn_cell g (H i) true
  have hd : Disjoint A B := Finset.disjoint_left.mpr (by
    intro t ha hb
    have hf : g t = false := (Finset.mem_filter.mp ha).2.1
    have ht : g t = true := (Finset.mem_filter.mp hb).2.1
    cases hf.symm.trans ht)
  have he : A ∪ B = Finset.univ.filter fun t => g (t + H i) ≠ g t := by
    ext t
    cases e : g t <;> simp [A, B, syn_cell, e]
  have hc := Finset.card_union_of_disjoint hd
  rw [he] at hc
  have ha : 2 ^ (q + 1) ≤ A.card := lower false
  have hb : 2 ^ (q + 1) ≤ B.card := lower true
  omega

theorem syn_rare_tradeoff {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (hcol : ∀ i, H i + H i = 0) (q k : ℕ)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ k)
    (hN : (q + 2) * k < (syn_rel g H).card) :
    (syn_rel g H).card * (2 ^ (q + 1) * 2) ≤ Fintype.card G * k := by
  classical
  let d (i : I) (z : G) : ℕ := if g (z + H i) ≠ g z then 1 else 0
  calc
    _ = ∑ _i ∈ syn_rel g H, (2 ^ (q + 1) * 2 : ℕ) := by simp
    _ ≤ ∑ i ∈ syn_rel g H, ∑ z : G, d i z := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [d, ← Finset.sum_filter] using syn_dense_column g H hcol q k cap hN i hi
    _ ≤ ∑ i : I, ∑ z : G, d i z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intros
      exact Nat.zero_le _
    _ = ∑ z : G, ∑ i : I, d i z := Finset.sum_comm
    _ ≤ ∑ _z : G, k := by
      apply Finset.sum_le_sum
      intro z _
      simpa [d, ← Finset.sum_filter] using cap z
    _ = _ := by simp

theorem syn_seven_relevant {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (hcol : ∀ i, H i + H i = 0)
    (hr : Fintype.card G ≤ 128)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ 3) :
    (syn_rel g H).card ≤ 15 := by
  by_contra! large
  have h := syn_rare_tradeoff g H hcol 3 3 cap (by omega)
  norm_num at h
  omega

theorem syn_charge_relevant {G I : Type} [AddCommGroup G] [Fintype I]
    (g : G → Bool) (H : I → G) (a : G) (J : Finset (Finset I))
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hs : ∀ B ∈ J, g (a + ∑ i ∈ B, H i) ≠ g a) :
    2 * J.card ≤ (syn_rel g H).card +
      (Finset.univ.filter fun i => g (a + H i) ≠ g a).card := by
  classical
  let R := syn_rel g H
  let D := Finset.univ.filter fun i => g (a + H i) ≠ g a
  have norm (B : Finset I) (z : G) :
      g (z + ∑ i ∈ B, H i) = g (z + ∑ i ∈ B ∩ R, H i) := by
    induction B using Finset.induction_on generalizing z with
    | empty => simp
    | @insert i B hi ih =>
      by_cases hir : i ∈ R
      · have he : insert i B ∩ R = insert i (B ∩ R) := by
          ext j
          by_cases h : j = i <;> simp [h, hir]
        have hi' : i ∉ B ∩ R := fun h => hi (Finset.mem_inter.mp h).1
        rw [he, Finset.sum_insert hi, Finset.sum_insert hi', ← add_assoc, ← add_assoc]
        exact ih (z + H i)
      · have he : insert i B ∩ R = B ∩ R := by
          ext j
          by_cases h : j = i <;> simp [h, hir]
        have hfix (w : G) : g (w + H i) = g w := by
          by_contra hn
          exact hir (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hn⟩)
        have hadd : z + (H i + ∑ j ∈ B, H j) = (z + ∑ j ∈ B, H j) + H i := by abel
        rw [he, Finset.sum_insert hi, hadd, hfix]
        exact ih z
  have htwo (B : Finset I) (hB : B ∈ J) : 2 ≤ (B ∩ R).card + (B ∩ D).card := by
    have hne := hs B hB
    rw [norm B a] at hne
    have hpos : (B ∩ R).Nonempty := by
      by_contra hn
      simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hne
    obtain ⟨i, hi⟩ := hpos
    by_cases h2 : 2 ≤ (B ∩ R).card
    · omega
    · have h1 : (B ∩ R).card ≤ 1 := by omega
      have he : B ∩ R = {i} := by
        ext j
        constructor
        · intro hj
          exact Finset.mem_singleton.mpr (Finset.card_le_one.mp h1 j hj i hi)
        · intro hj
          rcases Finset.mem_singleton.mp hj with rfl
          exact hi
      have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [he] using hne⟩
      have hp := Finset.card_pos.mpr
        (show (B ∩ D).Nonempty from ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, hiD⟩⟩)
      simpa [he] using (show 2 ≤ 1 + (B ∩ D).card by omega)
  have charge (A : Finset I) : ∑ B ∈ J, (B ∩ A).card ≤ A.card := by
    calc
      _ = (J.biUnion fun B => B ∩ A).card := by
        symm
        apply Finset.card_biUnion
        intro B hB C hC hne
        exact (hd B hB C hC hne).mono Finset.inter_subset_left Finset.inter_subset_left
      _ ≤ A.card := Finset.card_le_card (by
        intro i hi
        obtain ⟨B, _, hm⟩ := Finset.mem_biUnion.mp hi
        exact (Finset.mem_inter.mp hm).2)
  calc
    2 * J.card = ∑ _B ∈ J, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ B ∈ J, ((B ∩ R).card + (B ∩ D).card) := Finset.sum_le_sum htwo
    _ = (∑ B ∈ J, (B ∩ R).card) + ∑ B ∈ J, (B ∩ D).card := Finset.sum_add_distrib
    _ ≤ R.card + D.card := add_le_add (charge R) (charge D)

theorem syn_seven_private {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (hcol : ∀ i, H i + H i = 0)
    (hr : Fintype.card G ≤ 128)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ 3)
    (a : G) (J : Finset (Finset I))
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hs : ∀ B ∈ J, g (a + ∑ i ∈ B, H i) ≠ g a) : J.card ≤ 9 := by
  have hR := syn_seven_relevant g H hcol hr cap
  have hJ := syn_charge_relevant g H a J hd hs
  have hD := cap a
  omega



end Problem
