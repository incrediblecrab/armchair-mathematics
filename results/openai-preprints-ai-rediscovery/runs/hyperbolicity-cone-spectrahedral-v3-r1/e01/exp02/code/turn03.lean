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
open scoped Matrix

theorem quadratic_block_form_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ u, 0 ≤ B u u)
    (x : V) (b : ℝ) :
    (∀ (s : ℝ) (y : V), 0 ≤ b * s^2 + 2 * s * B x y + b * B y y) ↔
      0 ≤ b ∧ B x x ≤ b^2 := by
  constructor
  · intro h
    have hb : 0 ≤ b := by simpa using h 1 0
    refine ⟨hb, ?_⟩
    by_cases hz : b = 0
    · have ht := h 1 (-x)
      simp [hz] at ht
      rw [hz]
      nlinarith
    · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
      have ht := h b (-x)
      simp only [map_neg, LinearMap.neg_apply, neg_neg] at ht
      by_contra! hgt
      nlinarith only [ht, mul_pos hb' (sub_pos.mpr hgt)]
  · rintro ⟨hb, hD⟩ s y
    by_cases hz : b = 0
    · have hxx : B x x = 0 := by
        rw [hz] at hD
        nlinarith [hp x]
      have hxy : B x y = 0 := by
        by_contra hn
        let t : ℝ := -(B y y + 1) / (2 * B x y)
        have ht : t * (2 * B x y) = -(B y y + 1) :=
          div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
        have htest := hp (t • x + y)
        simp [map_add, map_smul, smul_eq_mul, hs y x, hxx] at htest
        nlinarith only [htest, ht]
      simp [hz, hxy]
    · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
      have htest := hp (b • y + s • x)
      simp [map_add, map_smul, smul_eq_mul, hs y x] at htest
      by_contra! hneg
      nlinarith only [htest, mul_neg_of_pos_of_neg hb' hneg,
        mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg s)]

noncomputable def quadraticBlock {ι : Type} [Fintype ι]
    (H : Matrix ι ι ℝ) (x : ι → ℝ) (b : ℝ) :
    Matrix (Option ι) (Option ι) ℝ := fun i j =>
  match i, j with
  | none, none => b
  | none, some k => (H *ᵥ x) k
  | some k, none => (H *ᵥ x) k
  | some k, some l => b * H k l

theorem quadraticBlock_hermitian {ι : Type} [Fintype ι]
    (H : Matrix ι ι ℝ) (h : H.IsHermitian) (x : ι → ℝ) (b : ℝ) :
    (quadraticBlock H x b).IsHermitian := by
  have he (i j : ι) : H j i = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j
  change (quadraticBlock H x b)ᴴ = quadraticBlock H x b
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_apply, quadraticBlock, he]

theorem quadraticBlock_dot {ι : Type} [Fintype ι]
    (H : Matrix ι ι ℝ) (x : ι → ℝ) (b : ℝ) (v : Option ι → ℝ) :
    v ⬝ᵥ (quadraticBlock H x b *ᵥ v) =
      b * (v none)^2 + 2 * v none * ((fun i => v (some i)) ⬝ᵥ (H *ᵥ x)) +
        b * ((fun i => v (some i)) ⬝ᵥ (H *ᵥ fun i => v (some i))) := by
  classical
  let y : ι → ℝ := fun i => v (some i)
  have row0 : (quadraticBlock H x b *ᵥ v) none =
      b * v none + y ⬝ᵥ (H *ᵥ x) := by
    simp [mulVec, dotProduct, Fintype.sum_option, quadraticBlock, y, mul_comm]
  have rowi (i : ι) : (quadraticBlock H x b *ᵥ v) (some i) =
      (H *ᵥ x) i * v none + b * (H *ᵥ y) i := by
    simp [mulVec, dotProduct, Fintype.sum_option, quadraticBlock, y,
      Finset.mul_sum, mul_assoc]
  have term (i : ι) : v (some i) * (quadraticBlock H x b *ᵥ v) (some i) =
      v none * (y i * (H *ᵥ x) i) + b * (y i * (H *ᵥ y) i) := by
    rw [rowi]
    dsimp [y]
    ring
  change (∑ k, v k * (quadraticBlock H x b *ᵥ v) k) =
    b * (v none)^2 + 2 * v none * (y ⬝ᵥ (H *ᵥ x)) + b * (y ⬝ᵥ (H *ᵥ y))
  rw [Fintype.sum_option]
  simp only [row0, term, Finset.sum_add_distrib, ← Finset.mul_sum]
  change v none * (b * v none + y ⬝ᵥ (H *ᵥ x)) +
    (v none * (y ⬝ᵥ (H *ᵥ x)) + b * (y ⬝ᵥ (H *ᵥ y))) = _
  ring

theorem quadratic_toBilin_symm {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (h : H.IsHermitian) (v w : ι → ℝ) :
    H.toBilin' v w = H.toBilin' w v := by
  have he (i j : ι) : H j i = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j
  simp only [toBilin'_apply', mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [he i j]
  ring

theorem quadraticBlock_psd_iff {ι : Type} [Fintype ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (x : ι → ℝ) (b : ℝ) :
    (quadraticBlock H x b).PosSemidef ↔ 0 ≤ b ∧ x ⬝ᵥ (H *ᵥ x) ≤ b^2 := by
  classical
  have hh := posSemidef_iff_dotProduct_mulVec.mp hH
  have hs := quadratic_toBilin_symm H hh.1
  have hp (u : ι → ℝ) : 0 ≤ H.toBilin' u u := by
    simpa only [toBilin'_apply', star_trivial] using hh.2 u
  have ht (v : Option ι → ℝ) :
      v ⬝ᵥ (quadraticBlock H x b *ᵥ v) =
        b * (v none)^2 + 2 * v none * H.toBilin' x (fun i => v (some i)) +
          b * H.toBilin' (fun i => v (some i)) (fun i => v (some i)) := by
    rw [hs x (fun i => v (some i))]
    simpa only [toBilin'_apply'] using quadraticBlock_dot H x b v
  rw [← toBilin'_apply' H x x, ← quadratic_block_form_iff H.toBilin' hs hp x b,
    posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hm s y
    let v : Option ι → ℝ := fun o => o.elim s y
    have hv : 0 ≤ v ⬝ᵥ (quadraticBlock H x b *ᵥ v) := by
      simpa only [star_trivial] using hm.2 v
    rw [ht] at hv
    exact hv
  · intro hf
    refine ⟨quadraticBlock_hermitian H hh.1 x b, ?_⟩
    intro v
    simpa only [star_trivial, ht] using hf (v none) (fun i => v (some i))

noncomputable def quadraticCoeff {ι : Type}
    (H : Matrix ι ι ℝ) (a : ι → ℝ) (i : ι) :
    Matrix (Option ι) (Option ι) ℝ := fun j k =>
  match j, k with
  | none, none => a i
  | none, some l => H l i
  | some l, none => H l i
  | some l, some m => a i * H l m

theorem quadratic_block_set_isSpectrahedral {ι : Type} [Fintype ι]
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (a : ι → ℝ) :
    IsSpectrahedral {x : ι → ℝ | 0 ≤ a ⬝ᵥ x ∧ x ⬝ᵥ (H *ᵥ x) ≤ (a ⬝ᵥ x)^2} := by
  classical
  let N := Fintype.card (Option ι)
  let f : Fin N ≃ Option ι := (Fintype.equivFin (Option ι)).symm
  let A (i : ι) := (quadraticCoeff H a i).submatrix f f
  have hh := (posSemidef_iff_dotProduct_mulVec.mp hH).1
  have he (i j : ι) : H j i = H i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh i) j
  have hs (i : ι) (j k : Option ι) :
      quadraticCoeff H a i k j = quadraticCoeff H a i j k := by
    cases j <;> cases k <;> simp [quadraticCoeff, he]
  have hsum (x : ι → ℝ) :
      (∑ i, x i • A i) = (quadraticBlock H x (a ⬝ᵥ x)).submatrix f f := by
    ext j k
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply]
    cases hj : f j <;> cases hk : f k <;>
      simp [quadraticCoeff, quadraticBlock, mulVec, dotProduct, Finset.sum_mul,
        mul_comm, mul_assoc, mul_left_comm]
  refine ⟨N, Fintype.card_pos, A, ?_, ?_⟩
  · intro i
    change (A i)ᵀ = A i
    ext j k
    exact hs i (f j) (f k)
  · ext x
    change (0 ≤ a ⬝ᵥ x ∧ x ⬝ᵥ (H *ᵥ x) ≤ (a ⬝ᵥ x)^2) ↔ (∑ i, x i • A i).PosSemidef
    rw [hsum, ← quadraticBlock_psd_iff H hH x (a ⬝ᵥ x)]
    constructor
    · exact fun h => h.submatrix f
    · intro h
      have hcancel (M : Matrix (Option ι) (Option ι) ℝ) :
          (M.submatrix f f).submatrix f.symm f.symm = M := by
        ext u v
        simp [Matrix.submatrix_apply]
      simpa only [hcancel] using h.submatrix f.symm

example {ι : Type} (p : MvPolynomial ι ℝ) (hp : p.IsHomogeneous 2) : True := by
  unfold MvPolynomial.IsHomogeneous at hp
  try unfold MvPolynomial.IsWeightedHomogeneous at hp
  trace_state
  trivial

#check Finsupp.toMultiset
#check Finsupp.card_toMultiset
#check Multiset.card_eq_two
#check MvPolynomial.as_sum
#check MvPolynomial.monomial_add
#check MvPolynomial.eval₂_monomial



end Problem
