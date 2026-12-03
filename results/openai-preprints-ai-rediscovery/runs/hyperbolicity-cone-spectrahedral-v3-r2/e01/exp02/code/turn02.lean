import Mathlib

namespace Problem

noncomputable def linePolynomial {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p

def IsHyperbolic {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  (∃ d : ℕ, p.IsHomogeneous d) ∧ MvPolynomial.eval e p ≠ 0 ∧
    ∀ (x : ι → ℝ) (t : ℂ), Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0

def hyperbolicityCone {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0 ∧ 0 ≤ t.re}

def IsSpectrahedral {ι : Type} [Fintype ι] (K : Set (ι → ℝ)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ A : ι → Matrix (Fin N) (Fin N) ℝ, (∀ i, (A i).IsSymm) ∧
    K = {x : ι → ℝ | (∑ i, x i • A i).PosSemidef}

def P : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ),
    IsHyperbolic p e → IsSpectrahedral (hyperbolicityCone p e)


open Matrix

private theorem block_scalar_suff {b D E F s : ℝ}
    (hG : ∀ a c : ℝ, 0 ≤ D * a^2 + 2*E*a*c + F*c^2)
    (hb : 0 ≤ b) (hD : D ≤ b^2) :
    0 ≤ b*s^2 + 2*s*E + b*F := by
  rcases hb.eq_or_lt with h | h
  · subst b
    have h₀ := hG 1 0
    have hD₀ : D = 0 := by nlinarith
    have h₁ := hG (-(F+1)) (2*E)
    rw [hD₀] at h₁
    have hE : E = 0 := by nlinarith [sq_nonneg E]
    simp [hE]
  · have h₁ := hG s b
    have h₂ := mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg s)
    by_contra! hneg
    nlinarith [mul_neg_of_pos_of_neg h hneg]

private theorem block_scalar_necessity {b D : ℝ}
    (h : ∀ s a : ℝ, 0 ≤ b*s^2 + 2*s*a*D + b*a^2*D) :
    0 ≤ b ∧ D ≤ b^2 := by
  have hb : 0 ≤ b := by simpa using h 1 0
  refine ⟨hb, ?_⟩
  rcases hb.eq_or_lt with he | hp
  · subst b
    nlinarith [h 1 (-1)]
  · by_contra! hlt
    nlinarith [h b (-1), mul_pos hp (sub_pos.mpr hlt)]

noncomputable def quadBlock {ι : Type} [Fintype ι] (G : Matrix ι ι ℝ)
    (b : ℝ) (x : ι → ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (fun _ _ => b) (fun _ i => G.mulVec x i)
    (fun i _ => G.mulVec x i) (b • G)

private theorem gram_smul {ι : Type} [Fintype ι] (G : Matrix ι ι ℝ)
    (a : ℝ) (x : ι → ℝ) : G.mulVec (a • x) = a • G.mulVec x := by
  funext i
  exact dotProduct_smul a (G i) x

private theorem gram_swap {ι : Type} [Fintype ι] {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) (x y : ι → ℝ) :
    x ⬝ᵥ G.mulVec y = y ⬝ᵥ G.mulVec x := by
  have hs (i j : ι) : G j i = G i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG.isHermitian i) j
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]
  ring

private theorem quadBlock_form {ι : Type} [Fintype ι] (G : Matrix ι ι ℝ)
    (b : ℝ) (x : ι → ℝ) (z : Unit ⊕ ι → ℝ) :
    z ⬝ᵥ (quadBlock G b x).mulVec z =
      b * z (.inl ()) ^ 2 +
      2 * z (.inl ()) * ((z ∘ Sum.inr) ⬝ᵥ G.mulVec x) +
      b * ((z ∘ Sum.inr) ⬝ᵥ G.mulVec (z ∘ Sum.inr)) := by
  let y := z ∘ Sum.inr
  let s := z (.inl ())
  have sp (u : Unit → ℝ) (v : ι → ℝ) :
      z ⬝ᵥ Sum.elim u v = s * u () + y ⬝ᵥ v := by
    simp [s, y, dotProduct, Fintype.sum_sum_type, Function.comp_def]
  have hc : Matrix.mulVec (fun i (_ : Unit) => G.mulVec x i) (z ∘ Sum.inl) =
      s • G.mulVec x := by
    funext i
    simp [Matrix.mulVec, dotProduct, s, mul_comm, Function.comp_def]
  have hd : (b • G).mulVec y = b • G.mulVec y := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [quadBlock, Matrix.fromBlocks_mulVec, sp, hc, hd, dotProduct_add,
    dotProduct_smul, dotProduct_smul]
  change s * ((∑ k : Unit, b * z (.inl k)) + (G.mulVec x ⬝ᵥ y)) +
    (s * (y ⬝ᵥ G.mulVec x) + b * (y ⬝ᵥ G.mulVec y)) = _
  rw [Fintype.sum_unique, dotProduct_comm (G.mulVec x) y]
  dsimp only [s, y]
  ring

theorem quadBlock_psd_iff {ι : Type} [Fintype ι] {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) (b : ℝ) (x : ι → ℝ) :
    (quadBlock G b x).PosSemidef ↔ 0 ≤ b ∧ x ⬝ᵥ G.mulVec x ≤ b^2 := by
  constructor
  · intro h
    apply block_scalar_necessity
    intro s a
    have H := h.dotProduct_mulVec_nonneg (Sum.elim (fun _ => s) (a • x))
    rw [star_trivial, quadBlock_form] at H
    change 0 ≤ b*s^2 + 2*s*((a • x) ⬝ᵥ G.mulVec x) +
      b*((a • x) ⬝ᵥ G.mulVec (a • x)) at H
    simp only [gram_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at H
    nlinarith only [H]
  · rintro ⟨hb, hD⟩
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · have hs (i j : ι) : G j i = G i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG.isHermitian i) j
      ext i j
      cases i <;> cases j <;>
        simp [Matrix.conjTranspose_apply, quadBlock, Matrix.fromBlocks, hs]
    · intro z
      rw [star_trivial, quadBlock_form]
      apply block_scalar_suff _ hb hD
      intro a c
      let y := z ∘ Sum.inr
      have H := hG.dotProduct_mulVec_nonneg (a • x + c • y)
      have hm : G.mulVec (a • x + c • y) = a • G.mulVec x + c • G.mulVec y := by
        funext i
        change G i ⬝ᵥ (a • x + c • y) = _
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
        rfl
      simp only [star_trivial, hm, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at H
      rw [gram_swap hG x y] at H
      change 0 ≤ (x ⬝ᵥ G.mulVec x)*a^2 + 2*(y ⬝ᵥ G.mulVec x)*a*c +
        (y ⬝ᵥ G.mulVec y)*c^2
      nlinarith only [H]

#check MvPolynomial.IsWeightedHomogeneous
#check MvPolynomial.weight_apply
#check MvPolynomial.isHomogeneous_iff
#check MvPolynomial.mem_support_iff
#check Finsupp.toMultiset_single
#check Multiset.toFinsupp
#check Finsupp.toMultiset_apply
#check Multiset.count_toMultiset
#check MvPolynomial.monomial_mul
#check MvPolynomial.C_mul_monomial
#check MvPolynomial.X_pow_eq_monomial
#check MvPolynomial.eval₂Hom
#check Matrix.sum_apply
#check Matrix.submatrix_submatrix
#check Pi.single
#check Finset.sum_pi_single



end Problem
