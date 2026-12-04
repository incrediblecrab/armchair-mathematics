```lean
namespace RepairCharge

private def down {I : Type} [DecidableEq I] (g : Finset I → Bool) (X : Finset I) :=
  X.filter fun i => g (X.erase i) = true

private def up {I : Type} [DecidableEq I] (g : Finset I → Bool) (J X : Finset I) :=
  (J \ X).filter fun i => g (insert i X) = true

private theorem cone {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (J : Finset I) (b : ℕ)
    (bound : ∀ X ⊆ J, g X = false → (down g X).card ≤ b)
    (small : ∀ X ⊆ J, X.card ≤ b → g X = true) : g J = true := by
  suffices all : ∀ X : Finset I, X ⊆ J → g X = true from all J Finset.Subset.rfl
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro xs
    cases col : g X with
    | true => rfl
    | false =>
      have inc : X ⊆ down g X := fun i hi => Finset.mem_filter.mpr
        ⟨hi, ih _ (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans xs)⟩
      have hc := small X xs ((Finset.card_le_card inc).trans (bound X xs col))
      simp [col] at hc

private theorem cone_one {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (J : Finset I) (bound : ∀ X ⊆ J, g X = false → (down g X).card ≤ 1)
    (base : g ∅ = true) (one : ∀ i ∈ J, g {i} = true) : g J = true := by
  apply cone g J 1 bound
  intro X xs low
  by_cases e : X = ∅
  · simpa only [e] using base
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show X.card = 1 by omega)
  exact one i (xs (Finset.mem_singleton_self _))

private theorem reverse_cone {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (J A : Finset I) (aj : A ⊆ J) (top : g J = true)
    (bound : ∀ X ⊆ J, g X = false → (up g J X).card ≤ 1)
    (kept : ∀ i ∈ J, g (J.erase i) = false → i ∈ A) : g A = true := by
  let h (X : Finset I) := g (J \ X)
  have e : J \ (J \ A) = A := by
    ext j
    by_cases hj : j ∈ A
    · simp [hj, aj hj]
    · simp [hj]
  suffices h (J \ A) = true by simpa only [h, e] using this
  apply cone_one
  · intro X xs bad
    have sub : down h X ⊆ up g J (J \ X) := by
      intro i hi
      obtain ⟨ix, col⟩ := Finset.mem_filter.mp hi
      have ij := (Finset.mem_sdiff.mp (xs ix)).1
      have eq : J \ X.erase i = insert i (J \ X) := by
        ext t
        by_cases ht : t = i
        · subst t; simp [ij]
        · simp [ht]
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ij, fun z =>
        (Finset.mem_sdiff.mp z).2 ix⟩, ?_⟩
      simpa only [h, eq] using col
    exact (Finset.card_le_card sub).trans
      (bound _ (fun i hi => (Finset.mem_sdiff.mp hi).1) bad)
  · simpa [h] using top
  · intro i hi
    have eq : J \ {i} = J.erase i := by
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      tauto
    change g (J \ {i}) = true
    rw [eq]
    cases col : g (J.erase i) with
    | true => rfl
    | false => exact ((Finset.mem_sdiff.mp hi).2
        (kept i (Finset.mem_sdiff.mp hi).1 col)).elim

/-- On a face with rejecting sensitivity at most one, if both opposite
corners accept but some first step rejects, at least three coordinates
reject both on the first step and on the corresponding last step. -/
private theorem opposite {I : Type} [DecidableEq I] (h : Finset I → Bool)
    (J : Finset I) (base : h ∅ = true) (top : h J = true)
    (hit : ∃ i ∈ J, h {i} = false)
    (cap : ∀ X ⊆ J, h X = false → (down h X).card + (up h J X).card ≤ 1) :
    3 ≤ (J.filter fun i => h {i} = false ∧ h (J.erase i) = false).card := by
  classical
  let F := J.filter fun i => h {i} = false
  let H := J.filter fun i => h (J.erase i) = false
  let Q := H \ F
  let C := H ∩ F
  have cj : C = J.filter fun i => h {i} = false ∧ h (J.erase i) = false := by
    ext i
    simp only [C, H, F, Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [← cj]
  have fj : F ⊆ J := Finset.filter_subset _ _
  have hj : H ⊆ J := Finset.filter_subset _ _
  have qj : Q ⊆ J := fun i hi => hj (Finset.mem_sdiff.mp hi).1
  have nq : ∀ i ∈ Q, i ∉ F := fun _ hi => (Finset.mem_sdiff.mp hi).2
  have clean (X : Finset I) (xj : X ⊆ J) (quiet : ∀ i ∈ X, i ∉ F) : h X = true := by
    apply cone_one h X _ base
    · intro Y yx bad
      have := cap Y (yx.trans xj) bad
      omega
    · intro i hi
      cases col : h {i} with
      | true => rfl
      | false => exact (quiet i hi (Finset.mem_filter.mpr ⟨xj hi, col⟩)).elim
  have lock (X : Finset I) (xj : X ⊆ J) (bad : h X = false)
      (i : I) (ix : i ∈ X) (good : h (X.erase i) = true)
      (k : I) (kj : k ∈ J) (nk : k ∉ X) : h (insert k X) = false := by
    cases col : h (insert k X) with
    | false => rfl
    | true =>
      have d : 0 < (down h X).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨ix, good⟩⟩
      have u : 0 < (up h J X).card := Finset.card_pos.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨kj, nk⟩, col⟩⟩
      have := cap X xj bad
      omega
  have first (i : I) (fi : i ∈ F) :
      ∀ X : Finset I, X ⊆ J → (∀ t ∈ X, t ∉ F) → h (insert i X) = false := by
    intro X
    induction X using Finset.induction_on with
    | empty => exact fun _ _ => (Finset.mem_filter.mp fi).2
    | @insert t X nt ih =>
      intro xj quiet
      have xs := (Finset.subset_insert t X).trans xj
      have qs : ∀ j ∈ X, j ∉ F := fun j hj' => quiet j (Finset.mem_insert_of_mem hj')
      have ni : i ∉ X := fun ix => qs i ix fi
      have ti : t ≠ i := fun e => quiet t (Finset.mem_insert_self _ _) (e ▸ fi)
      have good : h ((insert i X).erase i) = true := by simpa [ni] using clean X xs qs
      rw [Finset.insert_comm i t]
      exact lock _ (Finset.insert_subset_iff.mpr ⟨fj fi, xs⟩) (ih xs qs)
        i (Finset.mem_insert_self _ _) good t (xj (Finset.mem_insert_self _ _))
        (by simp [ti, nt])
  have upper (X : Finset I) (xj : X ⊆ J) (hx : H ⊆ X) : h X = true := by
    apply reverse_cone h J X xj top
    · intro Y yj bad
      have := cap Y yj bad
      omega
    · exact fun i ij bad => hx (Finset.mem_filter.mpr ⟨ij, bad⟩)
  have cover (X : Finset I) (qx : Q ⊆ X) (cx : C ⊆ X) : H ⊆ X := by
    intro i hi
    by_cases fi : i ∈ F
    · exact cx (Finset.mem_inter.mpr ⟨hi, fi⟩)
    · exact qx (Finset.mem_sdiff.mpr ⟨hi, fi⟩)
  have impossible (i : I) (fi : i ∈ F) (sub : C ⊆ insert i Q) : False := by
    have good := upper _ (Finset.insert_subset_iff.mpr ⟨fj fi, qj⟩)
      (cover _ (Finset.subset_insert _ _) sub)
    rw [first i fi Q qj nq] at good
    contradiction
  by_contra! low
  by_cases cz : C = ∅
  · obtain ⟨i, ij, col⟩ := hit
    exact impossible i (Finset.mem_filter.mpr ⟨ij, col⟩) (by simp [cz])
  obtain ⟨i, ic⟩ := Finset.nonempty_iff_ne_empty.mpr cz
  have fi := (Finset.mem_inter.mp ic).2
  by_cases ez : C.erase i = ∅
  · apply impossible i fi
    intro j jc
    by_cases e : j = i
    · simp [e]
    have mem := Finset.mem_erase.mpr ⟨e, jc⟩
    rw [ez] at mem
    exact (Finset.notMem_empty j mem).elim
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ez)
  have bal := Finset.card_erase_add_one ic
  obtain ⟨j, ej⟩ := Finset.card_eq_one.mp (show (C.erase i).card = 1 by omega)
  have je : j ∈ C.erase i := by simp [ej]
  obtain ⟨ji, jc⟩ := Finset.mem_erase.mp je
  have fj' := (Finset.mem_inter.mp jc).2
  have ni : i ∉ Q := fun m => nq i m fi
  have nj : j ∉ Q := fun m => nq j m fj'
  have ijQ : insert i Q ⊆ J := Finset.insert_subset_iff.mpr ⟨fj fi, qj⟩
  have bad := lock (insert i Q) ijQ (first i fi Q qj nq) i (Finset.mem_insert_self _ _)
    (by simpa [ni] using clean Q qj nq) j (fj fj') (by simp [ji, nj])
  have sub : C ⊆ insert j (insert i Q) := by
    intro a ac
    by_cases ai : a = i
    · simp [ai]
    have ae : a ∈ C.erase i := Finset.mem_erase.mpr ⟨ai, ac⟩
    rw [ej] at ae
    simp [Finset.mem_singleton.mp ae]
  have good := upper _ (Finset.insert_subset_iff.mpr ⟨fj fj', ijQ⟩)
    (cover _ ((Finset.subset_insert i Q).trans (Finset.subset_insert j _)) sub)
  rw [bad] at good
  contradiction

/-- A repair-or-charge test at an accepting endpoint, with coordinates
oriented relative to that endpoint. Suppose there are no failed steps or
pairs on `J`. The coordinate `k` is initially quiet but fails with some
partner in `J`. If it is quiet again after all of `J` is flipped, at least
three distinct failed partners are sensitive deletions at the repaired
accepting input. Only the rejecting sensitivity bound is assumed. -/
theorem repaired_extension_costs_three {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (J : Finset I) (k : I) (nk : k ∉ J)
    (localGood : ∀ X ⊆ J, X.card ≤ 2 → g X = true)
    (quiet : g {k} = true) (repaired : g (insert k J) = true)
    (failed : ∃ i ∈ J, g (insert k {i}) = false)
    (cap : ∀ X ⊆ insert k J, g X = false →
      (X.filter fun i => g (X.erase i) = true).card +
      (((insert k J) \ X).filter fun i => g (insert i X) = true).card ≤ 2) :
    3 ≤ (J.filter fun i =>
      g (insert k {i}) = false ∧ g (insert k (J.erase i)) = false).card := by
  classical
  let h (X : Finset I) := g (insert k X)
  have sheet (X : Finset I) (xj : X ⊆ J) : g X = true := by
    apply cone g X 2
    · intro Y yx bad
      have lim := cap Y ((yx.trans xj).trans (Finset.subset_insert _ _)) bad
      change (down g Y).card + (up g (insert k J) Y).card ≤ 2 at lim
      omega
    · exact fun Y yx => localGood Y (yx.trans xj)
  apply opposite h J (by simpa [h] using quiet) repaired failed
  intro X xj bad
  have kx : k ∉ X := fun m => nk (xj m)
  have dim : insert k X ⊆ insert k J := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_insert_self _ _, xj.trans (Finset.subset_insert _ _)⟩
  have ds : insert k (down h X) ⊆ down g (insert k X) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | m
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by
        simpa [kx] using sheet X xj⟩
    · obtain ⟨ix, good⟩ := Finset.mem_filter.mp m
      have ik : i ≠ k := fun e => kx (e ▸ ix)
      have eq : (insert k X).erase i = insert k (X.erase i) := by
        ext t
        by_cases ht : t = k
        · subst t; simp [Ne.symm ik]
        · simp [ht]
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ix, by
        simpa only [eq, h] using good⟩
  have us : up h J X ⊆ up g (insert k J) (insert k X) := by
    intro i hi
    obtain ⟨diff, good⟩ := Finset.mem_filter.mp hi
    obtain ⟨ij, ix⟩ := Finset.mem_sdiff.mp diff
    have ik : i ≠ k := fun e => nk (e ▸ ij)
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_insert_of_mem ij, by simp [ik, ix]⟩, ?_⟩
    simpa only [h, Finset.insert_comm k i] using good
  have nd : k ∉ down h X := fun m => kx (Finset.mem_filter.mp m).1
  have d := Finset.card_le_card ds
  rw [Finset.card_insert_of_notMem nd] at d
  have u := Finset.card_le_card us
  have lim := cap _ dim bad
  change (down g (insert k X)).card + (up g (insert k J) (insert k X)).card ≤ 2 at lim
  omega

end RepairCharge
```
