```lean
def ShiftMinimal {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ (∀ x ∈ M, B x ∈ M) ∧
    ∀ N : Submodule ℂ H, N ≤ M → IsClosed (N : Set H) → N ≠ ⊥ →
      (∀ x ∈ N, B x ∈ N) → N = M

def ShiftEigenline {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∃ (x : H) (c : ℂ), x ≠ 0 ∧ B x = c • x ∧ M = ℂ ∙ x

theorem shift_minimal_eigenline_of_P
    (hP : P) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) (hm : ShiftMinimal B M) :
    ShiftEigenline B M := by
  classical
  obtain ⟨hc, hn, hi, hmin⟩ := hm
  haveI : IsClosed (M : Set H) := hc
  haveI : CompleteSpace M := IsClosed.completeSpace_coe
  haveI : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hn
  let A : M →L[ℂ] M := B.restrict hi
  haveI : FiniteDimensional ℂ M := by
    by_contra hd
    obtain ⟨K, hKc, hKn, hKt, hKi⟩ := hP M hd A
    let N := K.map M.subtype
    have memN (v : M) : (v : H) ∈ N ↔ v ∈ K := by
      constructor
      · rintro ⟨w, hw, hwv⟩
        exact (Subtype.ext hwv : w = v) ▸ hw
      · intro hv
        exact ⟨v, hv, rfl⟩
    have hNc : IsClosed (N : Set H) :=
      hc.isClosedEmbedding_subtypeVal.isClosedMap (K : Set M) hKc
    have hNn : N ≠ ⊥ := by
      intro he
      apply hKn
      refine le_antisymm ?_ bot_le
      intro v hv
      have hh := (memN v).mpr hv
      rw [he] at hh
      exact (Subtype.ext (show (v : H) = 0 from hh) : v = 0)
    have hNi : ∀ x ∈ N, B x ∈ N := by
      rintro x ⟨v, hv, rfl⟩
      exact (memN (A v)).mpr (hKi v hv)
    have he := hmin N (M.map_subtype_le K) hNc hNn hNi
    apply hKt
    apply top_unique
    intro v _
    apply (memN v).mp
    rw [he]
    exact v.property
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue A.toLinearMap
  obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
  have hv0 : (v : H) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have heig : B (v : H) = c • (v : H) :=
    congrArg (fun y : M => (y : H)) hv.apply_eq_smul
  let L : Submodule ℂ H := ℂ ∙ (v : H)
  have hvL : (v : H) ∈ L := Submodule.subset_span (by simp)
  have hLn : L ≠ ⊥ := by
    intro he
    rw [he] at hvL
    exact hv0 hvL
  have hLM : L ≤ M := by
    apply Submodule.span_le.mpr
    simpa using v.property
  have hLi : ∀ x ∈ L, B x ∈ L := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, heig]
    exact L.smul_mem a (L.smul_mem c hvL)
  exact ⟨v, c, hv0, heig, (hmin L hLM L.closed_of_finiteDimensional hLn hLi).symm⟩

example {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (b : HilbertBasis ι ℂ H) : FiniteDimensional ℂ H :=
  Module.Finite.of_basis b.toOrthonormalBasis.toBasis
```
