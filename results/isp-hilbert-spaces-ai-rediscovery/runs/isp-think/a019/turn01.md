```lean
theorem notP_of_one_coordinate_decoder
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H) (u v : H) (hu : orbitClosure T u = ⊤)
    (hvu : inner ℂ v u = 0) (hvTu : inner ℂ v (T u) ≠ 0)
    (hdecode : ∀ x : H, inner ℂ v x ≠ 0 → u ∈ orbitClosure T x) : ¬ P := by
  classical
  let K := orbitClosure T.adjoint v
  haveI : IsClosed (K : Set H) := orbitClosure_closed T.adjoint v
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  let A : K →L[ℂ] K := by
    first
    | exact (T.adjoint.comp K.subtypeL).codRestrict K
        (fun z => orbitClosure_invariant T.adjoint v z.property)
    | exact T.adjoint.restrict (fun z hz => orbitClosure_invariant T.adjoint v hz)
  have suborbit (x z : H) (hz : z ∈ orbitClosure T x) :
      orbitClosure T z ≤ orbitClosure T x :=
    orbitClosure_le_of_invariant T z _ (orbitClosure_closed T x)
      (fun _ hy => orbitClosure_invariant T x hy) hz
  have pair (n : ℕ) (a b : H) :
      inner ℂ (((T.adjoint : H → H)^[n]) a) b =
        inner ℂ a (((T : H → H)^[n]) b) := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (T.adjoint : H → H), T.adjoint_inner_left,
        ih, Function.iterate_succ_apply]
  have lift_iter (n : ℕ) (m : K) :
      (((A : K → K)^[n]) m : H) = ((T.adjoint : H → H)^[n]) (m : H) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (A : K → K),
        Function.iterate_succ_apply' (T.adjoint : H → H)]
      exact congrArg (fun z : H => T.adjoint z) ih
  -- A noncyclic vector must be invisible to every iterate of the detector.
  have ambient (w : K) (hw : w ≠ 0) : orbitClosure T (w : H) = ⊤ := by
    by_contra hn
    have invisible (n : ℕ) : inner ℂ v (((T : H → H)^[n]) (w : H)) = 0 := by
      by_contra h
      have hmem : u ∈ orbitClosure T (w : H) :=
        suborbit _ _ (iterate_mem_orbitClosure T (w : H) n) (hdecode _ h)
      have hle := suborbit (w : H) u hmem
      rw [hu] at hle
      exact hn (le_antisymm le_top hle)
    let f : H →L[ℂ] ℂ := (InnerProductSpace.toDual ℂ H) (w : H)
    have hle : K ≤ LinearMap.ker f.toLinearMap := by
      apply orbitClosure_le_of_iterates_mem T.adjoint v _ f.isClosed_ker
      intro n
      change inner ℂ (w : H) (((T.adjoint : H → H)^[n]) v) = 0
      apply norm_eq_zero.mp
      rw [norm_inner_symm, pair, invisible, norm_zero]
    have hz : inner ℂ (w : H) (w : H) = 0 := hle w.property
    exact hw (Subtype.ext (by simpa using hz))
  have transitive (m : K) (hm : m ≠ 0) : orbitClosure A m = ⊤ := by
    by_contra hn
    let M := orbitClosure A m
    haveI : IsClosed (M : Set K) := orbitClosure_closed A m
    letI : CompleteSpace M := IsClosed.completeSpace_coe
    have ho : Mᗮ ≠ ⊥ := fun h => hn (Submodule.orthogonal_eq_bot_iff.mp h)
    obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Mᗮ, w ≠ (0 : K) := by
      by_contra! h
      apply ho
      refine le_antisymm ?_ bot_le
      intro z hz
      simpa using h z hz
    let g : H →L[ℂ] ℂ := (InnerProductSpace.toDual ℂ H) (m : H)
    have hle : orbitClosure T (w : H) ≤ LinearMap.ker g.toLinearMap := by
      apply orbitClosure_le_of_iterates_mem _ _ _ g.isClosed_ker
      intro n
      change inner ℂ (m : H) (((T : H → H)^[n]) (w : H)) = 0
      rw [← pair, ← lift_iter n m]
      exact (M.mem_orthogonal w).mp hw _ (iterate_mem_orbitClosure A m n)
    rw [ambient w hw0] at hle
    have hz : inner ℂ (m : H) (m : H) = 0 :=
      hle (show (m : H) ∈ (⊤ : Submodule ℂ H) from trivial)
    exact hm (Subtype.ext (by simpa using hz))
  -- The two scalar moments rule out the finite-dimensional eigenline case.
  let d : K := ⟨v, iterate_mem_orbitClosure T.adjoint v 0⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hvTu (by simp)
  letI : Nontrivial K :=
    ⟨⟨d, 0, fun h => hv0 (congrArg (fun z : K => (z : H)) h)⟩⟩
  have hdim : ¬ FiniteDimensional ℂ K := by
    intro hfin
    letI : FiniteDimensional ℂ K := hfin
    obtain ⟨c, hc⟩ : ∃ c : ℂ, Module.End.HasEigenvalue A.toLinearMap c := by
      first | exact Module.End.exists_eigenvalue A.toLinearMap | exact?
    obtain ⟨m, hm, hm0⟩ : ∃ m ∈ Module.End.eigenspace A.toLinearMap c,
        m ≠ (0 : K) := by
      first
      | exact hc.exists_hasEigenvector
      | by_contra! h
        apply hc
        refine le_antisymm ?_ bot_le
        intro z hz
        simpa using h z hz
    have hmA : A m = c • m := Module.End.mem_eigenspace_iff.mp hm
    let D := A - c • ContinuousLinearMap.id ℂ K
    have hle : orbitClosure A m ≤ LinearMap.ker D.toLinearMap := by
      apply orbitClosure_le_of_invariant _ _ _ D.isClosed_ker
      · intro z hz
        change A z - c • z = 0 at hz
        change A (A z) - c • A z = 0
        apply sub_eq_zero.mpr
        simpa only [map_smul] using congrArg (fun q : K => A q) (sub_eq_zero.mp hz)
      · exact sub_eq_zero.mpr hmA
    rw [transitive m hm0] at hle
    have hd : A d - c • d = 0 := hle (show d ∈ (⊤ : Submodule ℂ K) from trivial)
    have hvA : T.adjoint v = c • v :=
      congrArg (fun z : K => (z : H)) (sub_eq_zero.mp hd)
    apply hvTu
    rw [← T.adjoint_inner_left, hvA, inner_smul_left, hvu, mul_zero]
  intro hP
  exact ((no_invariant_iff_all_nonzero_cyclic A).mpr transitive) (hP K hdim A)
```
