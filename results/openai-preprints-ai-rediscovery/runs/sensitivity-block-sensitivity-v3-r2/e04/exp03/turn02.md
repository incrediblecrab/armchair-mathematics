```lean
theorem sweep_flip_step {R I : Type} (x : I → Bool) (dir : R ↪ I)
    (S : Finset R) (r : R) (hr : r ∉ S) :
    flip x ((insert r S).map dir) = flip (flip x (S.map dir)) {dir r} := by
  classical
  have hn : dir r ∉ S.map dir := by simpa using hr
  funext i
  by_cases he : i = dir r
  · subst i
    simp [flip, Finset.map_insert, hn]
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
  by_cases hr : r ∈ D
  · by_cases hj : pos r j = c
    · simp [flip, hm, sweepLevel, hr, hj]
    · have hne : (pos r j).val ≠ c.val := fun he => hj (Fin.ext he)
      have hh : (pos r j).val < c.val + 1 ↔ (pos r j).val < c.val := by omega
      simp [flip, hm, sweepLevel, hr, hj, hh]
  · simp [flip, hm, sweepLevel, hr]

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
