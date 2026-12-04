```lean
theorem sweep_charge {R I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (dir : R ↪ I) (D : Finset R)
    (hd : ∀ r ∈ D, f (flip x {dir r}) ≠ f x) :
    D.card ≤ sensitivity f := by
  classical
  have hsub : D.map dir ⊆
      Finset.univ.filter (fun i => f (flip x {i}) ≠ f x) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd r hr⟩
  have hle : D.card ≤ sensitivityAt f x := by
    simpa [sensitivityAt] using Finset.card_le_card hsub
  exact hle.trans (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x))

theorem sweep_reaches_layer {R I : Type} [Fintype R] [Fintype I]
    (f : (I → Bool) → Bool) (pt : Finset R → (I → Bool)) (dir : R ↪ I)
    (step : ∀ S r, r ∉ S → pt (insert r S) = flip (pt S) {dir r})
    {k h : ℕ} (hk : sensitivity f ≤ k) (hh : h + k ≤ Fintype.card R) :
    ∃ S : Finset R, S.card = h ∧ f (pt S) = f (pt ∅) := by
  classical
  induction h with
  | zero => exact ⟨∅, Finset.card_empty, rfl⟩
  | succ h ih =>
    obtain ⟨S, hS, hcolor⟩ := ih (by omega)
    have hnext : ∃ r ∈ Sᶜ, f (pt (insert r S)) = f (pt S) := by
      by_contra! hno
      have hle := sweep_charge f (pt S) dir Sᶜ (by
        intro r hr
        rw [← step S r (Finset.mem_compl.mp hr)]
        exact hno r hr)
      rw [Finset.card_compl, hS] at hle
      omega
    obtain ⟨r, hr, he⟩ := hnext
    exact ⟨insert r S, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hr), hS],
      he.trans hcolor⟩

theorem sweep_mixed_interval {R I : Type} [Fintype R] [Fintype I]
    (f : (I → Bool) → Bool) (pt : Finset R → (I → Bool)) (dir : R ↪ I)
    (step : ∀ S r, r ∉ S → pt (insert r S) = flip (pt S) {dir r})
    {k h : ℕ} (hk : sensitivity f ≤ k)
    (hlo : k ≤ h) (hhi : h + k ≤ Fintype.card R)
    (hopp : f (pt ∅) ≠ f (pt Finset.univ)) :
    ∃ A B : Finset R, A.card = h ∧ B.card = h ∧ f (pt A) ≠ f (pt B) := by
  classical
  obtain ⟨A, hA, ha⟩ := sweep_reaches_layer f pt dir step hk hhi
  let rev := fun S : Finset R => pt Sᶜ
  have hsrev (S : Finset R) (r : R) (hr : r ∉ S) :
      rev (insert r S) = flip (rev S) {dir r} := by
    have hr' : r ∉ (insert r S)ᶜ := by simp
    have hu : insert r (insert r S)ᶜ = Sᶜ := by
      ext t
      by_cases ht : t = r <;> simp [ht, hr]
    have he := step _ r hr'
    rw [hu] at he
    change pt (insert r S)ᶜ = flip (pt Sᶜ) {dir r}
    rw [he]
    funext i
    by_cases hi : i = dir r <;> simp [flip, hi]
  obtain ⟨T, hT, ht⟩ := sweep_reaches_layer f rev dir hsrev
    (h := Fintype.card R - h) hk (by omega)
  refine ⟨A, Tᶜ, hA, ?_, ?_⟩
  · rw [Finset.card_compl, hT]
    omega
  · change f (pt Tᶜ) = f (pt (∅ : Finset R)ᶜ) at ht
    simpa [ha, ht] using hopp

theorem sweep_flip_step {R I : Type} (x : I → Bool) (dir : R ↪ I)
    (S : Finset R) (r : R) (hr : r ∉ S) :
    flip x ((insert r S).map dir) = flip (flip x (S.map dir)) {dir r} := by
  classical
  funext i
  by_cases he : i = dir r
  · subst i
    simp [flip, Finset.map_insert, hr]
  · simp [flip, Finset.map_insert, he]

noncomputable def sweepLevel {R : Type} {w : ℕ} (D : Finset R)
    (pos : R → Equiv.Perm (Fin w)) (t : ℕ) : R × Fin w → Bool :=
  fun p => decide (p.1 ∉ D ∨ (pos p.1 p.2).val < t)

def sweepColumnDir {R : Type} {w : ℕ} (D : Finset R)
    (pos : R → Equiv.Perm (Fin w)) (c : Fin w) : ↥D ↪ R × Fin w where
  toFun r := (r.val, (pos r.val).symm c)
  inj' := fun _ _ he => Subtype.ext (congrArg Prod.fst he)

theorem sweepColumnFull {R : Type} {w : ℕ} (D : Finset R)
    (pos : R → Equiv.Perm (Fin w)) (c : Fin w) :
    flip (sweepLevel D pos c.val) (Finset.univ.map (sweepColumnDir D pos c)) =
      sweepLevel D pos (c.val + 1) := by
  classical
  funext p
  rcases p with ⟨r, j⟩
  have hm : (r, j) ∈ Finset.univ.map (sweepColumnDir D pos c) ↔
      r ∈ D ∧ pos r j = c := by
    constructor
    · intro hi
      obtain ⟨⟨s, hs⟩, _, he⟩ := Finset.mem_map.mp hi
      change (s, (pos s).symm c) = (r, j) at he
      cases he
      exact ⟨hs, (pos _).apply_symm_apply _⟩
    · rintro ⟨hr, hj⟩
      refine Finset.mem_map.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, ?_⟩
      change (r, (pos r).symm c) = (r, j)
      rw [← hj, Equiv.symm_apply_apply]
  simp only [flip, hm]
  by_cases hr : r ∈ D
  · by_cases hj : pos r j = c
    · simp [sweepLevel, hr, hj]
    · have hne : (pos r j).val ≠ c.val := fun he => hj (Fin.ext he)
      have hh : (pos r j).val < c.val + 1 ↔ (pos r j).val < c.val := by omega
      simp [sweepLevel, hr, hj, hh]
  · simp [sweepLevel, hr]

theorem sweep_exists_change {v : ℕ → Bool} {w : ℕ} (h : v 0 ≠ v w) :
    ∃ c : Fin w, v c.val ≠ v (c.val + 1) := by
  by_contra! hno
  have hh (i : ℕ) (hi : i ≤ w) : v 0 = v i := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (hno ⟨i, by omega⟩)
  exact h (hh w le_rfl)

theorem sweep_aligned_change {R : Type} [Fintype R] {w : ℕ}
    (f : (R × Fin w → Bool) → Bool) (keep : R)
    (pos : R → Equiv.Perm (Fin w))
    (hopp : f (fun _ => false) ≠ f (fun p => decide (p.1 = keep))) :
    ∃ D : Finset R, (D = Finset.univ ∨ D = Finset.univ.erase keep) ∧
      ∃ c : Fin w, f (sweepLevel D pos c.val) ≠ f (sweepLevel D pos (c.val + 1)) := by
  classical
  let U : Finset R := Finset.univ
  let V := U.erase keep
  have hU : sweepLevel U pos 0 = fun _ => false := by
    funext p
    simp [sweepLevel, U]
  have hV : sweepLevel V pos 0 = fun p => decide (p.1 = keep) := by
    funext p
    simp [sweepLevel, V, U]
  have htop (D : Finset R) : sweepLevel D pos w = fun _ => true := by
    funext p
    simp [sweepLevel, Fin.is_lt]
  by_cases h : f (sweepLevel U pos 0) = f (sweepLevel U pos w)
  · refine ⟨V, Or.inr rfl, sweep_exists_change (v := fun i => f (sweepLevel V pos i)) ?_⟩
    rw [hU, htop] at h
    rw [hV, htop]
    exact fun he => hopp (h.trans he.symm)
  · exact ⟨U, Or.inl rfl, sweep_exists_change (v := fun i => f (sweepLevel U pos i)) h⟩

noncomputable def sweepCell {R : Type} {w : ℕ} (D : Finset R)
    (pos : R → Equiv.Perm (Fin w)) (c : Fin w) (S : Finset ↥D) :
    R × Fin w → Bool :=
  flip (sweepLevel D pos c.val) (S.map (sweepColumnDir D pos c))

theorem sweep_aligned_mixed {R : Type} [Fintype R] {w k : ℕ}
    (f : (R × Fin w → Bool) → Bool) (keep : R)
    (pos : R → Equiv.Perm (Fin w)) (hk : sensitivity f ≤ k)
    (hopp : f (fun _ => false) ≠ f (fun p => decide (p.1 = keep))) :
    ∃ D : Finset R, (D = Finset.univ ∨ D = Finset.univ.erase keep) ∧
      ∃ c : Fin w, ∀ h : ℕ, k ≤ h → h + k ≤ D.card →
        ∃ A B : Finset ↥D, A.card = h ∧ B.card = h ∧
          f (sweepCell D pos c A) ≠ f (sweepCell D pos c B) := by
  classical
  obtain ⟨D, hD, c, hc⟩ := sweep_aligned_change f keep pos hopp
  refine ⟨D, hD, c, ?_⟩
  intro h hlo hhi
  apply sweep_mixed_interval f (sweepCell D pos c) (sweepColumnDir D pos c)
    (fun S r hr => sweep_flip_step _ _ S r hr) hk hlo (by simpa using hhi)
  have he : sweepCell D pos c ∅ = sweepLevel D pos c.val := by
    funext p
    simp [sweepCell, flip]
  rw [he]
  change f (sweepLevel D pos c.val) ≠
    f (flip (sweepLevel D pos c.val) (Finset.univ.map (sweepColumnDir D pos c)))
  rwa [sweepColumnFull]
```
