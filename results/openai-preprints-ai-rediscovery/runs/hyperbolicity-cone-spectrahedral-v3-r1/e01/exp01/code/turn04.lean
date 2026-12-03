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


#check MvPolynomial.as_sum
#check MvPolynomial.monomial_eq
#check Finset.card_powersetCard
#check Finset.mem_powersetCard
#check Nat.choose_pos

noncomputable def blockElem {ι : Type} (m k : ℕ) (i : ι) :
    MvPolynomial (ι × Fin m) ℝ :=
  MvPolynomial.C ((m.choose k : ℝ)⁻¹) *
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∏ j ∈ S, MvPolynomial.X (i, j)

theorem rename_blockElem {ι : Type} (m k : ℕ) (i : ι) (hk : k ≤ m) :
    MvPolynomial.rename Prod.fst (blockElem m k i) = MvPolynomial.X i ^ k := by
  classical
  let U := (Finset.univ : Finset (Fin m)).powersetCard k
  have hu : U.card = m.choose k := by simp [U, Finset.card_powersetCard]
  have hn : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have ht (S : Finset (Fin m)) (hs : S ∈ U) :
      MvPolynomial.rename Prod.fst (∏ j ∈ S, (MvPolynomial.X (i, j) : MvPolynomial _ ℝ)) =
        MvPolynomial.X i ^ k := by
    have hc : S.card = k := (Finset.mem_powersetCard.mp hs).2
    simp [map_prod, hc]
  rw [blockElem, map_mul, MvPolynomial.rename_C, map_sum, Finset.sum_congr rfl ht,
    Finset.sum_const, hu, nsmul_eq_mul, ← mul_assoc,
    ← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ),
    ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

noncomputable def blockPolarization {ι : Type} (m : ℕ) (p : MvPolynomial ι ℝ) :
    MvPolynomial (ι × Fin m) ℝ := by
  classical
  exact ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) *
    ∏ i ∈ d.support, blockElem m (d i) i

theorem rename_blockPolarization {ι : Type} (m : ℕ) (p : MvPolynomial ι ℝ)
    (h : ∀ d ∈ p.support, ∀ i, d i ≤ m) :
    MvPolynomial.rename Prod.fst (blockPolarization m p) = p := by
  classical
  rw [blockPolarization, map_sum]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.monomial_eq]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact rename_blockElem m (d i) i (h d hd i)

theorem exists_polarization_size {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ) :
    ∃ m : ℕ, 0 < m ∧ MvPolynomial.rename Prod.fst (blockPolarization m p) = p := by
  classical
  let b (d : ι →₀ ℕ) := Finset.univ.sup (fun i => d i)
  refine ⟨p.support.sup b + 1, Nat.zero_lt_succ _, rename_blockPolarization _ _ ?_⟩
  intro d hd i
  exact le_trans (Finset.le_sup (f := fun i => d i) (Finset.mem_univ i))
    (le_trans (Finset.le_sup (f := b) hd) (Nat.le_succ _))



end Problem
