```lean
theorem block_sum_partition_determinants
    {I J R : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [CommRing R] [CharP R 2]
    (B : J → Type) [∀ j, Fintype (B j)]
    (hcard : ∀ j, (Fintype.card (B j) : R) = 0)
    (w : ∀ (_ : I) (j : J), B j → R) :
    ∃ (K : Finset (Setoid I)) (rep : K → I → J),
      (∀ k, Function.Surjective (rep k) ∧ Setoid.ker (rep k) = k.val) ∧
      (∀ g : I → J, Function.Surjective g → Setoid.ker g ∈ K) ∧
      (∑ e : (j : J) → B j, ∏ i : I, ∑ j : J, w i j (e j)) =
        ∑ k : K, (Matrix.of fun a b : J =>
          ∑ z : B b, ∏ i ∈ Finset.univ.filter (fun i => rep k i = a), w i b z).det := by
  classical
  let U := (Finset.univ : Finset (I → J)).filter Function.Surjective
  let K := U.image (fun g => Setoid.ker g)
  have pick (k : K) : ∃ g ∈ U, Setoid.ker g = k.val :=
    Finset.mem_image.mp k.property
  let rep (k : K) : I → J := (pick k).choose
  have hr (k : K) : Function.Surjective (rep k) ∧ Setoid.ker (rep k) = k.val :=
    ⟨(Finset.mem_filter.mp (pick k).choose_spec.1).2, (pick k).choose_spec.2⟩
  have covers (g : I → J) (hg : Function.Surjective g) : Setoid.ker g ∈ K :=
    Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩
  refine ⟨K, rep, hr, covers, ?_⟩

  let mass (g : I → J) : R :=
    ∑ e : (j : J) → B j, ∏ i : I, w i (g i) (e (g i))
  let M (g : I → J) : Matrix J J R := Matrix.of fun a b =>
    ∑ z : B b, ∏ i ∈ Finset.univ.filter (fun i => g i = a), w i b z
  have regroup (g : I → J) (v : I → R) :
      (∏ j : J, ∏ i ∈ Finset.univ.filter (fun i => g i = j), v i) = ∏ i, v i := by
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
    simp
  have diagMass (g : I → J) : mass g = ∏ j : J, M g j j := by
    let H (j : J) (z : B j) : R :=
      ∏ i ∈ Finset.univ.filter (fun i => g i = j), w i j z
    change mass g = ∏ j : J, ∑ z : B j, H j z
    calc
      _ = ∑ e : (j : J) → B j, ∏ j : J, H j (e j) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← regroup g (fun i => w i (g i) (e (g i)))]
        apply Finset.prod_congr rfl
        intro j _
        apply Finset.prod_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by
        symm
        first | apply Fintype.prod_sum | apply Finset.prod_univ_sum | exact?
  have zeroMass (g : I → J) (hg : ¬ Function.Surjective g) : mass g = 0 := by
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hg
    rw [diagMass]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have emptyFiber : Finset.univ.filter (fun i : I => g i = j) = ∅ := by
      ext i
      simp [show g i ≠ j from fun h => hj ⟨i, h⟩]
    simp [M, emptyFiber, hcard j]

  have permMass (g : I → J) (σ : Equiv.Perm J) :
      mass (σ ∘ g) = ∏ a : J, M g a (σ a) := by
    calc
      _ = ∏ b : J, M (σ ∘ g) b b := diagMass _
      _ = ∏ a : J, M (σ ∘ g) (σ a) (σ a) := (σ.prod_comp _).symm
      _ = _ := by simp [M, Function.comp_def]
  have signTrivial (s : ℤˣ) (x : R) : s • x = x := by
    rcases Int.units_eq_one_or s with h | h
    · simp [h]
    · rw [h]
      change (-1 : ℤ) • x = x
      have hx : -x = x := by
        calc
          -x = -x + (x + x) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = x := by abel
      simpa using hx
  have orbitDet (g : I → J) :
      (∑ σ : Equiv.Perm J, mass (σ ∘ g)) = (M g).det := by
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    simpa only [signTrivial] using permMass g σ

  have kerPerm (g : I → J) (σ : Equiv.Perm J) :
      Setoid.ker (σ ∘ g) = Setoid.ker g := by
    apply Setoid.ext
    intro a b
    exact σ.injective.eq_iff
  have relabel {f g : I → J} (hf : Function.Surjective f) (hg : Function.Surjective g)
      (hk : Setoid.ker f = Setoid.ker g) : ∃ σ : Equiv.Perm J, σ ∘ f = g := by
    let s (j : J) : I := (hf j).choose
    have hs (j : J) : f (s j) = j := (hf j).choose_spec
    have same (a b : I) : f a = f b ↔ g a = g b := by
      change (Setoid.ker f).r a b ↔ (Setoid.ker g).r a b
      rw [hk]
    let u (j : J) := g (s j)
    have hu (i : I) : u (f i) = g i := (same _ _).mp (hs _)
    have hinj : Function.Injective u := by
      intro a b hab
      simpa only [hs] using (same (s a) (s b)).mpr hab
    have hsurj : Function.Surjective u := by
      intro j
      obtain ⟨i, rfl⟩ := hg j
      exact ⟨f i, hu i⟩
    exact ⟨Equiv.ofBijective u ⟨hinj, hsurj⟩, funext hu⟩

  have indexSum :
      (∑ p : K × Equiv.Perm J, mass (p.2 ∘ rep p.1)) = ∑ g ∈ U, mass g := by
    apply Finset.sum_bij (fun (p : K × Equiv.Perm J) _ => p.2 ∘ rep p.1)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.surjective.comp (hr p.1).1⟩
    · rintro ⟨k, σ⟩ _ ⟨l, τ⟩ _ h
      change σ ∘ rep k = τ ∘ rep l at h
      have H := congrArg (fun g : I → J => Setoid.ker g) h
      change Setoid.ker (σ ∘ rep k) = Setoid.ker (τ ∘ rep l) at H
      have hkl : k = l := Subtype.ext (by simpa only [kerPerm, (hr k).2, (hr l).2] using H)
      subst l
      have hστ : σ = τ := by
        apply Equiv.ext
        intro j
        obtain ⟨i, rfl⟩ := (hr k).1 j
        exact congrFun h i
      rw [hστ]
    · intro g hg
      have hsurj := (Finset.mem_filter.mp hg).2
      let k : K := ⟨Setoid.ker g, covers g hsurj⟩
      obtain ⟨σ, hσ⟩ := relabel (hr k).1 hsurj (hr k).2
      exact ⟨(k, σ), Finset.mem_univ _, hσ⟩
    · intro p _
      rfl

  change _ = ∑ k : K, (M (rep k)).det
  calc
    _ = ∑ e : (j : J) → B j, ∑ g : I → J, ∏ i : I, w i (g i) (e (g i)) := by
      apply Finset.sum_congr rfl
      intro e _
      first | apply Fintype.prod_sum | apply Finset.prod_univ_sum | exact?
    _ = ∑ g : I → J, mass g := Finset.sum_comm
    _ = ∑ g ∈ U, mass g := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro g _ hg
      exact zeroMass g (fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    _ = ∑ p : K × Equiv.Perm J, mass (p.2 ∘ rep p.1) := indexSum.symm
    _ = ∑ k : K, ∑ σ : Equiv.Perm J, mass (σ ∘ rep k) := by rw [Fintype.sum_prod_type]
    _ = _ := Finset.sum_congr rfl fun k _ => orbitDet (rep k)
```
