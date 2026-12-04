```lean
private theorem tripod_swap {A B : Type*} (X : Finset A) (Y : Finset B)
    (p : A → B → Prop) [∀ x y, Decidable (p x y)] :
    (∑ x ∈ X, (Y.filter (fun y => p x y)).card) =
      ∑ y ∈ Y, (X.filter (fun x => p x y)).card := by
  calc
    _ = ∑ x ∈ X, ∑ y ∈ Y, if p x y then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ y ∈ Y, ∑ x ∈ X, if p x y then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter]
      simp

private theorem tripod_subcount {V : Type*} [DecidableEq V]
    (W B : Finset V) (t : ℕ) (h : B ⊆ W) :
    ((W.powersetCard t).filter (fun T => T ⊆ B)).card = B.card.choose t := by
  have he : (W.powersetCard t).filter (fun T => T ⊆ B) = B.powersetCard t := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun z => ⟨z.2, z.1.2⟩, fun z => ⟨⟨z.1.trans h, z.2⟩, z.1⟩⟩
  rw [he, Finset.card_powersetCard]

private theorem tripod_choose_tangent (a d s : ℕ) :
    a.choose (s+1) + d * a.choose s ≤ d.choose (s+1) + a * a.choose s := by
  have gap (b j : ℕ) :
      b.choose (s+1) + j * b.choose s ≤ (b+j).choose (s+1) ∧
      (b+j).choose (s+1) ≤ b.choose (s+1) + j * (b+j).choose s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ : b.choose s ≤ (b+j).choose s := Nat.choose_le_choose _ (by omega)
      have h₂ : (b+j).choose s ≤ (b+j+1).choose s := Nat.choose_le_choose _ (by omega)
      have h₃ := Nat.mul_le_mul_left j h₂
      simp only [Nat.add_succ, Nat.choose_succ_succ, Nat.succ_mul]
      simp only [Nat.add_zero, Nat.succ_eq_add_one] at *
      omega
  rcases le_total a d with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hg := (gap a j).1
    rw [Nat.add_mul]
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hg := (gap d j).2
    rw [Nat.add_mul]
    omega

private theorem tripod_choose_upper (h s : ℕ) :
    h.choose (s+1) ≤ h * h.choose s := by
  induction h with
  | zero => simp
  | succ h ih =>
    have he : h.choose s ≤ (h+1).choose s := Nat.choose_le_choose _ (by omega)
    have hm := Nat.mul_le_mul_left h he
    rw [Nat.choose_succ_succ, Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at *
    omega

private theorem tripod_link {V : Type*} [DecidableEq V] (W : Finset V)
    (M : V → Finset V) (hM : ∀ x ∈ W, M x ⊆ W) (a s u : ℕ)
    (hd : a * W.card < ∑ x ∈ W, (M x).card)
    (hc : (u-1) * W.card.choose s < a.choose (s+1)) :
    ∃ A ∈ W.powersetCard (s+1), u ≤ (W.filter (fun x => A ⊆ M x)).card := by
  classical
  have hp : 0 < W.card := by
    by_contra! h
    have he : W = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he] at hd
  have hj : W.card * a.choose (s+1) ≤ ∑ x ∈ W, (M x).card.choose (s+1) := by
    have hh : W.card * a.choose (s+1) + (∑ x ∈ W, (M x).card) * a.choose s ≤
        (∑ x ∈ W, (M x).card.choose (s+1)) + W.card * (a * a.choose s) := by
      calc
        _ = ∑ x ∈ W, (a.choose (s+1) + (M x).card * a.choose s) := by
          simp [Finset.sum_add_distrib, Finset.sum_mul, nsmul_eq_mul]
        _ ≤ ∑ x ∈ W, ((M x).card.choose (s+1) + a * a.choose s) :=
          Finset.sum_le_sum (fun x _ => tripod_choose_tangent a (M x).card s)
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    have hm : W.card * (a * a.choose s) ≤ (∑ x ∈ W, (M x).card) * a.choose s := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right (a.choose s) hd.le
    omega
  by_contra hn
  have hb (A : Finset V) (hA : A ∈ W.powersetCard (s+1)) :
      (W.filter (fun x => A ⊆ M x)).card ≤ u-1 := by
    have h : ¬ u ≤ (W.filter (fun x => A ⊆ M x)).card := fun hu => hn ⟨A, hA, hu⟩
    omega
  have hbad : W.card * a.choose (s+1) ≤ (u-1) * W.card.choose (s+1) := by
    calc
      _ ≤ _ := hj
      _ = ∑ x ∈ W, ((W.powersetCard (s+1)).filter (fun A => A ⊆ M x)).card :=
        Finset.sum_congr rfl (fun x hx => (tripod_subcount W (M x) _ (hM x hx)).symm)
      _ = ∑ A ∈ W.powersetCard (s+1), (W.filter (fun x => A ⊆ M x)).card :=
        tripod_swap W (W.powersetCard (s+1)) (fun x A => A ⊆ M x)
      _ ≤ ∑ _A ∈ W.powersetCard (s+1), (u-1) := Finset.sum_le_sum hb
      _ = _ := by simp [Nat.mul_comm]
  apply (not_lt_of_ge hbad)
  calc
    (u-1) * W.card.choose (s+1) ≤ (u-1) * (W.card * W.card.choose s) :=
      Nat.mul_le_mul_left _ (tripod_choose_upper _ _)
    _ = W.card * ((u-1) * W.card.choose s) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left hc hp

theorem weighted_books_force_tripod {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (hsym : ∀ {v w}, w ∈ N v → v ∈ N w)
    (t s u a D : ℕ) (ht : 0 < t) (hD : ∀ x, (N x).card ≤ D)
    (hkst : (u-1) * D.choose s < a.choose (s+1))
    (hbooks : a * (∑ x : V, (N x).card.choose t) <
      ∑ x : V, ∑ y ∈ N x, (N x ∩ N y).card.choose t) :
    ∃ T A B : Finset V, T.card = t ∧ A.card = s+1 ∧ u ≤ B.card ∧
      (∀ x ∈ A, T ⊆ N x) ∧ (∀ x ∈ B, T ⊆ N x ∧ A ⊆ N x) := by
  classical
  let S := (Finset.univ : Finset V).powersetCard t
  let W (T : Finset V) := Finset.univ.filter (fun x => T ⊆ N x)
  let M (T : Finset V) (x : V) := (N x).filter (fun y => T ⊆ N y)
  have hroot : (∑ T ∈ S, (W T).card) = ∑ x : V, (N x).card.choose t := by
    calc
      _ = ∑ x : V, (S.filter (fun T => T ⊆ N x)).card :=
        tripod_swap S Finset.univ (fun T x => T ⊆ N x)
      _ = _ := Finset.sum_congr rfl
        (fun x _ => tripod_subcount Finset.univ (N x) t (Finset.subset_univ _))
  have inter (T X Y : Finset V) : T ⊆ X ∩ Y ↔ T ⊆ X ∧ T ⊆ Y := by
    exact ⟨fun h => ⟨fun _ hz => (Finset.mem_inter.mp (h hz)).1,
      fun _ hz => (Finset.mem_inter.mp (h hz)).2⟩,
      fun ⟨h, k⟩ _ hz => Finset.mem_inter.mpr ⟨h hz, k hz⟩⟩
  have hper (x : V) :
      (∑ y ∈ N x, (N x ∩ N y).card.choose t) =
        ∑ T ∈ S, if T ⊆ N x then (M T x).card else 0 := by
    calc
      _ = ∑ y ∈ N x, (S.filter (fun T => T ⊆ N x ∩ N y)).card :=
        Finset.sum_congr rfl (fun y _ =>
          (tripod_subcount Finset.univ (N x ∩ N y) t (Finset.subset_univ _)).symm)
      _ = ∑ T ∈ S, ((N x).filter (fun y => T ⊆ N x ∩ N y)).card :=
        tripod_swap (N x) S (fun y T => T ⊆ N x ∩ N y)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T _
        by_cases h : T ⊆ N x <;> simp [inter, h, M]
  have hmass : (∑ x : V, ∑ y ∈ N x, (N x ∩ N y).card.choose t) =
      ∑ T ∈ S, ∑ x ∈ W T, (M T x).card := by
    calc
      _ = ∑ x : V, ∑ T ∈ S, if T ⊆ N x then (M T x).card else 0 :=
        Finset.sum_congr rfl (fun x _ => hper x)
      _ = ∑ T ∈ S, ∑ x : V, if T ⊆ N x then (M T x).card else 0 := Finset.sum_comm
      _ = _ := by simp only [W, Finset.sum_filter]
  have hex : ∃ T ∈ S, a * (W T).card < ∑ x ∈ W T, (M T x).card := by
    by_contra hn
    apply (not_lt_of_ge ?_) hbooks
    rw [hmass, ← hroot, Finset.mul_sum]
    exact Finset.sum_le_sum (fun T hT => le_of_not_gt (fun h => hn ⟨T, hT, h⟩))
  obtain ⟨T, hT, hrich⟩ := hex
  have htc := (Finset.mem_powersetCard.mp hT).2
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hW : (W T).card ≤ D := by
    apply le_trans (Finset.card_le_card (t := N z) ?_) (hD z)
    intro x hx
    exact hsym ((Finset.mem_filter.mp hx).2 hz)
  have hM (x : V) (_ : x ∈ W T) : M T x ⊆ W T := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  have hc := (Nat.mul_le_mul_left (u-1) (Nat.choose_le_choose s hW)).trans_lt hkst
  obtain ⟨A, hA, hab⟩ := tripod_link (W T) (M T) hM a s u hrich hc
  obtain ⟨hAW, hac⟩ := Finset.mem_powersetCard.mp hA
  refine ⟨T, A, (W T).filter (fun x => A ⊆ M T x), htc, hac, hab,
    fun x hx => (Finset.mem_filter.mp (hAW hx)).2, ?_⟩
  intro x hx
  obtain ⟨hxW, hAM⟩ := Finset.mem_filter.mp hx
  exact ⟨(Finset.mem_filter.mp hxW).2,
    fun y hy => (Finset.mem_filter.mp (hAM hy)).1⟩
```
