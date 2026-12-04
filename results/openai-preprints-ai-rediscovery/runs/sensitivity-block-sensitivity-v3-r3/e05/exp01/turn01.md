```lean
namespace WidthAmp

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def MinRow {I : Type} (f : (I → Bool) → Bool) (S : Finset I) : Prop :=
  ∀ T ⊆ S, f (bits T) = decide (T = S)

def comp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I × J → Bool) : Bool := f fun i => g fun j => x (i,j)

noncomputable def slice {I J : Type} [Fintype J] (T : Finset (I × J)) (i : I) :
    Finset J := Finset.univ.filter fun j => (i,j) ∈ T

@[simp] theorem mem_slice {I J : Type} [Fintype J] (T : Finset (I × J))
    (i : I) (j : J) : j ∈ slice T i ↔ (i,j) ∈ T := by
  classical
  simp [slice]

theorem rect_min {I J : Type} [Fintype J]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {B : Finset I} {A : Finset J} (hf : MinRow f B) (hg : MinRow g A)
    (gz : g (bits ∅) = false) : MinRow (comp f g) (B.product A) := by
  classical
  intro T hT
  let D := B.filter fun i => slice T i = A
  have hD : D ⊆ B := Finset.filter_subset _ _
  have row (i : I) : (fun j => bits T (i,j)) = bits (slice T i) := by
    funext j
    simp [bits]
  have decoded : (fun i => g fun j => bits T (i,j)) = bits D := by
    funext i
    rw [row]
    by_cases hi : i ∈ B
    · have hsub : slice T i ⊆ A := by
        intro j hj
        exact (Finset.mem_product.mp (hT (by simpa using hj))).2
      rw [hg _ hsub]
      simp [bits, D, hi]
    · have he : slice T i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (Finset.mem_product.mp (hT (by simpa using hj))).1
      simp [he, gz, bits, D, hi]
  have iff_full : D = B ↔ T = B.product A := by
    constructor
    · intro h
      apply Finset.Subset.antisymm hT
      rintro ⟨i,j⟩ hij
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      have him : i ∈ D := h.symm ▸ hi
      have hs := (Finset.mem_filter.mp him).2
      exact (mem_slice T i j).mp (hs.symm ▸ hj)
    · intro h
      apply Finset.Subset.antisymm hD
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨hi, ?_⟩
      ext j
      simp [h, hi]
  unfold comp
  rw [decoded, hf _ hD]
  simp [iff_full]

end WidthAmp
```
