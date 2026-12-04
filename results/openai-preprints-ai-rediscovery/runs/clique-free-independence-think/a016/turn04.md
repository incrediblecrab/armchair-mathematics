```lean
private theorem balanced_cut_collision_cost (a t : ℕ) (hta : t ≤ a) :
    (2*a).choose a ≤ 4^(if t ≤ 1 then 0 else t) *
      min ((2*a).choose a) (2 * (2*a-t).choose a) := by
  by_cases h : (2*a).choose a ≤ 2 * (2*a-t).choose a
  · rw [min_eq_left h]
    have hp : 1 ≤ (4 : ℕ)^(if t ≤ 1 then 0 else t) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    simpa only [one_mul] using Nat.mul_le_mul_right ((2*a).choose a) hp
  rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
  by_cases ht : t ≤ 1
  · rw [if_pos ht, pow_zero, one_mul]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.sub_zero] <;> omega
    · cases a with
      | zero => omega
      | succ b =>
        have hs := Nat.choose_symm (show b ≤ 2*b+1 by omega)
        rw [show 2*b+1-b = b+1 by omega] at hs
        have he : (2*(b+1)).choose (b+1) = 2 * (2*b+1).choose (b+1) := by
          rw [show 2*(b+1) = (2*b+1)+1 by omega, Nat.choose_succ_succ]
          omega
        simpa only [show 2*(b+1)-1 = 2*b+1 by omega] using he.le
  rw [if_neg ht]
  have grow (b u : ℕ) : ∀ j : ℕ, (2*b+u).choose j ≤ 2^u * (2*b).choose b := by
    induction u with
    | zero =>
      intro j
      have hm : (2*b).choose j ≤ (2*b).choose ((2*b)/2) := by
        first | exact Nat.choose_le_middle _ _ | exact?
      simpa [show 2*b/2 = b by omega] using hm
    | succ u ih =>
      intro j
      cases j with
      | zero =>
        have hh := ih 0
        simp only [Nat.choose_zero_right, pow_succ] at hh ⊢
        nlinarith
      | succ j =>
        rw [Nat.add_succ, Nat.choose_succ_succ, pow_succ]
        nlinarith [ih j, ih (j+1)]
  let b := a - t
  have hb : b+t = a := Nat.sub_add_cancel hta
  have hg := grow b (2*t) a
  rw [show 2*b+2*t = 2*a by omega, pow_mul] at hg
  have hl := Problem.overlay_choose_product (2*b) t b t
  rw [Nat.choose_self, Nat.mul_one, show 2*b+t = 2*a-t by omega, hb] at hl
  exact hg.trans (Nat.mul_le_mul_left (4^t) (by omega))

/-- Lower bound on the budget of the balanced block-cut witness. Each `T ∈ R`
can be pruned to a `k`-set without overfilling a half-block. Its collision load
charges nothing for singleton intersections and charges each vertex of every
larger intersection. If the bound below forces the budget to reach the total
number of cuts, the first-moment certificate cannot work on this host. -/
theorem balanced_block_cut_budget_floor {V I : Type} [DecidableEq V] [Fintype I]
    (F : I → Finset V) (a : I → ℕ) (hbal : ∀ i, (F i).card = 2 * a i)
    (W : Finset V) (R : Finset (Finset V)) (k m M : ℕ)
    (hR : ∀ T ∈ R, T ⊆ W ∧ T.card = m)
    (hprune : ∀ T ∈ R, k + (∑ i : I, ((F i ∩ T).card - a i)) ≤ T.card)
    (hload : ∀ T ∈ R,
      (∑ i : I, if (F i ∩ T).card ≤ 1 then 0 else (F i ∩ T).card) ≤ M) :
    R.card * (∏ i : I, (F i).card.choose (a i)) ≤
      4^M * ((W.card-k).choose (m-k) *
        ∑ S ∈ W.powersetCard k, ∏ i : I, min ((F i).card.choose (a i))
          (2 * (F i \ S).card.choose (a i))) := by
  classical
  let w (j : ℕ) := if j ≤ 1 then 0 else j
  have wm {u v : ℕ} (h : u ≤ v) : w u ≤ w v := by
    dsimp only [w]
    split_ifs <;> omega
  have monoI (A : Finset V) {X Y : Finset V} (h : X ⊆ Y) : A ∩ X ⊆ A ∩ Y := by
    intro v hv
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, h (Finset.mem_inter.mp hv).2⟩
  have prune (T : Finset V) (J : Finset I) :
      ∃ X ⊆ T, (∀ i ∈ J, (F i ∩ X).card ≤ a i) ∧
        T.card ≤ X.card + ∑ i ∈ J, ((F i ∩ T).card - a i) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨T, fun _ h => h, by simp, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨X, hXT, hcap, hsize⟩ := ih
      let E := F i ∩ X
      obtain ⟨D, hDE, hD⟩ : ∃ D ⊆ E, D.card = E.card - a i := by
        first
        | exact Finset.exists_subset_card_eq (Nat.sub_le _ _)
        | exact Finset.exists_subset_card_eq E (Nat.sub_le _ _)
      have hEX : E ⊆ X := fun _ h => (Finset.mem_inter.mp h).2
      have hDX : D ⊆ X := fun _ h => hEX (hDE h)
      have hrem : X \ D ⊆ X := fun _ h => (Finset.mem_sdiff.mp h).1
      refine ⟨X \ D, fun _ h => hXT (hrem h), ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have he : F i ∩ (X \ D) = E \ D := by
            ext v
            simp only [E, Finset.mem_inter, Finset.mem_sdiff]
            tauto
          rw [he, Finset.card_sdiff_of_subset hDE, hD]
          omega
        · exact (Finset.card_le_card (monoI _ hrem)).trans (hcap j hj)
      · have hx := Finset.card_le_card hEX
        have ht : E.card ≤ (F i ∩ T).card := Finset.card_le_card (monoI _ hXT)
        rw [Finset.card_sdiff_of_subset hDX, hD, Finset.sum_insert hi]
        omega
  let C := W.powersetCard k
  let B := ∏ i : I, (F i).card.choose (a i)
  let cost (S : Finset V) (i : I) :=
    min ((F i).card.choose (a i)) (2 * (F i \ S).card.choose (a i))
  let f (S : Finset V) := ∏ i : I, cost S i
  have row (T : Finset V) (hT : T ∈ R) :
      B ≤ 4^M * ∑ S ∈ C, if S ⊆ T then f S else 0 := by
    obtain ⟨X, hXT, hcapX, hs⟩ := prune T Finset.univ
    have hp := hprune T hT
    have hk : k ≤ X.card := by omega
    obtain ⟨S, hSX, hSk⟩ : ∃ S ⊆ X, S.card = k := by
      first | exact Finset.exists_subset_card_eq hk | exact Finset.exists_subset_card_eq X hk
    have hST : S ⊆ T := fun _ h => hXT (hSX h)
    have hSC : S ∈ C := Finset.mem_powersetCard.mpr
      ⟨fun _ h => (hR T hT).1 (hST h), hSk⟩
    have each (i : I) :
        (F i).card.choose (a i) ≤ 4^(w (F i ∩ S).card) * cost S i := by
      have hc := (Finset.card_le_card (monoI (F i) hSX)).trans (hcapX i (Finset.mem_univ _))
      have he : F i \ S = F i \ (F i ∩ S) := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hd : (F i \ S).card = 2*a i - (F i ∩ S).card := by
        rw [he, Finset.card_sdiff_of_subset
          (show F i ∩ S ⊆ F i from fun _ h => (Finset.mem_inter.mp h).1), hbal i]
      simpa only [cost, w, hbal i, hd] using balanced_cut_collision_cost _ _ hc
    have hm : (∑ i : I, w (F i ∩ S).card) ≤ M :=
      (Finset.sum_le_sum fun i _ => wm (Finset.card_le_card (monoI (F i) hST))).trans
        (hload T hT)
    have hpow (J : Finset I) :
        (∏ i ∈ J, (4 : ℕ)^(w (F i ∩ S).card)) = 4^(∑ i ∈ J, w (F i ∩ S).card) := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert i J hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
    have hsingle := Finset.single_le_sum (f := fun A => if A ⊆ T then f A else 0)
      (fun _ _ => Nat.zero_le _) hSC
    calc
      B ≤ ∏ i : I, (4^(w (F i ∩ S).card) * cost S i) :=
        Finset.prod_le_prod' fun i _ => each i
      _ = 4^(∑ i : I, w (F i ∩ S).card) * f S := by
        rw [Finset.prod_mul_distrib, hpow]
      _ ≤ 4^M * f S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm)
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [if_pos hST] using hsingle)
  have column (S : Finset V) (hS : S ∈ C) :
      (∑ T ∈ R, if S ⊆ T then f S else 0) ≤ (W.card-k).choose (m-k) * f S := by
    obtain ⟨hSW, hSk⟩ := Finset.mem_powersetCard.mp hS
    have lift : R.filter (fun T => S ⊆ T) ⊆
        ((W \ S).powersetCard (m-k)).image (fun D => S ∪ D) := by
      intro T hT
      obtain ⟨hTR, hST⟩ := Finset.mem_filter.mp hT
      refine Finset.mem_image.mpr ⟨T \ S, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro v hv
        exact Finset.mem_sdiff.mpr
          ⟨(hR T hTR).1 (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
      · rw [Finset.card_sdiff_of_subset hST, (hR T hTR).2, hSk]
      · ext v
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact hST h
          · exact h
        · intro h
          by_cases hv : v ∈ S
          · exact Or.inl hv
          · exact Or.inr ⟨h, hv⟩
    have hn := (Finset.card_le_card lift).trans Finset.card_image_le
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hSW, hSk] at hn
    rw [← Finset.sum_filter]
    simpa using Nat.mul_le_mul_right (f S) hn
  change R.card * B ≤ 4^M * ((W.card-k).choose (m-k) * ∑ S ∈ C, f S)
  calc
    R.card * B = ∑ _T ∈ R, B := by simp
    _ ≤ ∑ T ∈ R, 4^M * ∑ S ∈ C, if S ⊆ T then f S else 0 := Finset.sum_le_sum row
    _ = 4^M * ∑ S ∈ C, ∑ T ∈ R, if S ⊆ T then f S else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4^M * ∑ S ∈ C, (W.card-k).choose (m-k) * f S :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum column)
    _ = _ := by rw [← Finset.mul_sum]
```
