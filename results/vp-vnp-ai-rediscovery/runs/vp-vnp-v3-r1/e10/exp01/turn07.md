```lean
namespace LBFiber

theorem det_separate {K S I Q : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype Q] [DecidableEq Q]
    (M : S → S → Matrix (I ⊕ Q) (I ⊕ Q) K)
    (h : S → Q → K) (U : S → (I ⊕ Q) → (I ⊕ Q) → K)
    (V : S → (I ⊕ Q) → Q → K)
    (hI : ∀ p t a i, M p t a (.inl i) = U t a (.inl i))
    (hQ : ∀ p t a j, M p t a (.inr j) = h p j * V t a j + U t a (.inr j)) :
    ∃ B : Finset Q → S → K, ∀ p t,
      (M p t).det = ∑ T : Finset Q, (∏ j ∈ T, h p j) * B T t := by
  classical
  let c (σ : Equiv.Perm (I ⊕ Q)) (t : S) : K :=
    (Equiv.Perm.sign σ : ℤ) * ∏ i : I, U t (σ (.inl i)) (.inl i)
  let d (σ : Equiv.Perm (I ⊕ Q)) (T : Finset Q) (t : S) : K :=
    ((∏ j ∈ T, V t (σ (.inr j)) j) *
      ∏ j ∈ Finset.univ \ T, U t (σ (.inr j)) (.inr j))
  refine ⟨fun T t => ∑ σ, c σ t * d σ T t, ?_⟩
  intro p t
  have oneTerm (σ : Equiv.Perm (I ⊕ Q)) :
      (Equiv.Perm.sign σ : ℤ) * (∏ i, M p t (σ i) i) =
        ∑ T : Finset Q, (∏ j ∈ T, h p j) * (c σ t * d σ T t) := by
    rw [Fintype.prod_sum_type]
    simp only [hI, hQ, ← mul_assoc]
    change c σ t * (∏ j : Q, (h p j * V t (σ (.inr j)) j + U t (σ (.inr j)) (.inr j))) = _
    rw [Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_mul_distrib]
    dsimp [d]
    ring
  calc
    (M p t).det = ∑ σ : Equiv.Perm (I ⊕ Q),
        (↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, M p t (σ i) i := Matrix.det_apply' _
    _ = ∑ σ : Equiv.Perm (I ⊕ Q), ∑ T : Finset Q,
        (∏ j ∈ T, h p j) * (c σ t * d σ T t) := Finset.sum_congr rfl fun σ _ => oneTerm σ
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

theorem simpleFiber {K S I Q : Type} [Field K] [Fintype S] [Fintype I] [DecidableEq I]
    [Fintype Q] [DecidableEq Q]
    (M : S → S → Matrix (I ⊕ Q) (I ⊕ Q) K)
    (h : S → Q → K) (U : S → (I ⊕ Q) → (I ⊕ Q) → K)
    (V : S → (I ⊕ Q) → Q → K)
    (hI : ∀ p t a i, M p t a (.inl i) = U t a (.inl i))
    (hQ : ∀ p t a j, M p t a (.inr j) = h p j * V t a j + U t a (.inr j))
    (nonzero : ∀ t, (M t t).det ≠ 0)
    (zero : ∀ p t, p ≠ t → (M p t).det = 0) :
    Fintype.card S ≤ 2 ^ Fintype.card Q := by
  classical
  obtain ⟨B, hB⟩ := det_separate M h U V hI hQ
  let L : Matrix S (Finset Q) K := fun p T => ∏ j ∈ T, h p j
  let R : Matrix (Finset Q) S K := fun T t => B T t * ((M t t).det)⁻¹
  have hid : L * R = 1 := by
    ext p t
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ T : Finset Q, (∏ j ∈ T, h p j) * (B T t * _)) = _
    simp only [← mul_assoc, ← Finset.sum_mul, ← hB]
    by_cases he : p = t
    · subst p
      simp [nonzero]
    · simp [he, zero p t he]
  calc
    Fintype.card S = (L*R).rank := by rw [hid, Matrix.rank_one]
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Finset Q) := Matrix.rank_le_card_width _
    _ = _ := Fintype.card_finset

end LBFiber
```
