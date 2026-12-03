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

set_option maxHeartbeats 1600000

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
      simp [quadraticCoeff, quadraticBlock, mulVec, dotProduct, mul_comm, mul_left_comm] <;>
      rw [Finset.mul_sum]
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

theorem quadratic_discriminant_nonneg (b D : ℝ)
    (h : ∀ z : ℂ, (z - (b : ℂ))^2 = (D : ℂ) → z.im = 0) : 0 ≤ D := by
  by_contra! hn
  let r := Real.sqrt (-D)
  have hr : r^2 = -D := Real.sq_sqrt (by linarith)
  have hz : ((⟨b, r⟩ : ℂ) - (b : ℂ))^2 = (D : ℂ) := by
    apply Complex.ext <;>
      simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;>
      nlinarith only [hr]
  have hi : r = 0 := h _ hz
  exact (ne_of_gt (Real.sqrt_pos.2 (by linarith : 0 < -D))) hi

theorem quadratic_roots_sign (b D : ℝ) (hD : 0 ≤ D) :
    (∀ z : ℂ, (z - (b : ℂ))^2 = (D : ℂ) → z.im = 0 ∧ 0 ≤ z.re) ↔
      0 ≤ b ∧ D ≤ b^2 := by
  let r := Real.sqrt D
  have hr : r^2 = D := Real.sq_sqrt hD
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hc : (r : ℂ)^2 = (D : ℂ) := by exact_mod_cast hr
  have roots (z : ℂ) :
      (z - (b : ℂ))^2 = (D : ℂ) ↔
        z = ((b - r : ℝ) : ℂ) ∨ z = ((b + r : ℝ) : ℂ) := by
    rw [← hc]
    simp only [Complex.ofReal_sub, Complex.ofReal_add]
    constructor
    · intro he
      have hm : (z - (b - (r : ℂ))) * (z - (b + (r : ℂ))) = 0 := by
        linear_combination he
      exact (mul_eq_zero.mp hm).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl | rfl) <;> ring
  constructor
  · intro h
    have hminus := (h _ ((roots _).2 (Or.inl rfl))).2
    change 0 ≤ b - r at hminus
    constructor
    · linarith
    · nlinarith only [hr, mul_nonneg hminus (show 0 ≤ b + r by linarith)]
  · rintro ⟨hb, hDb⟩ z hz
    have hle : r ≤ b := by
      by_contra! hh
      nlinarith only [hr, hDb, mul_pos (sub_pos.mpr hh) (show 0 < r + b by linarith)]
    rcases (roots z).1 hz with h | h
    · subst z
      exact ⟨rfl, sub_nonneg.mpr hle⟩
    · subst z
      exact ⟨rfl, add_nonneg hb hr0⟩

noncomputable def quadraticPoly {ι : Type} [Fintype ι] (Q : Matrix ι ι ℝ) :
    MvPolynomial ι ℝ :=
  ∑ i, ∑ j, MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j

theorem quadraticPoly_add {ι : Type} [Fintype ι] (U V : Matrix ι ι ℝ) :
    quadraticPoly (U + V) = quadraticPoly U + quadraticPoly V := by
  simp [quadraticPoly, add_mul, Finset.sum_add_distrib]

theorem quadraticPoly_smul {ι : Type} [Fintype ι] (c : ℝ) (U : Matrix ι ι ℝ) :
    quadraticPoly (c • U) = MvPolynomial.C c * quadraticPoly U := by
  simp [quadraticPoly, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem quadraticPoly_transpose {ι : Type} [Fintype ι] (U : Matrix ι ι ℝ) :
    quadraticPoly Uᵀ = quadraticPoly U := by
  unfold quadraticPoly
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.transpose_apply]
  ring

theorem quadratic_weight_pair {ι : Type} (d : ι →₀ ℕ)
    (hd : Finsupp.weight (1 : ι → ℕ) d = 2) :
    ∃ i j, d = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  have card (v : ι →₀ ℕ) :
      (Finsupp.toMultiset v).card = Finsupp.weight (1 : ι → ℕ) v := by
    first
    | solve | simp [Finsupp.card_toMultiset, Finsupp.weight_apply, Finsupp.sum]
    | solve | induction v using Finsupp.induction <;> simp_all
    | solve | induction v using Finsupp.induction <;> simp_all [Finsupp.weight_single]
    | exact?
  obtain ⟨i, j, hm⟩ := Multiset.card_eq_two.mp ((card d).trans hd)
  refine ⟨i, j, ?_⟩
  first
  | solve
    | simpa [Multiset.cons_eq_add_singleton, add_comm] using
        congrArg (fun m : Multiset ι => m.toFinsupp) hm
  | solve
    | have hinj : Function.Injective (Finsupp.toMultiset (α := ι)) := by exact?
      apply hinj
      rw [hm, map_add]
      simp [Multiset.cons_eq_add_singleton, add_comm]
  | ext k
    have hc (v : ι →₀ ℕ) : (Finsupp.toMultiset v).count k = v k := by
      first
      | solve | simp
      | solve | exact?
      | induction v using Finsupp.induction <;> simp_all [Finsupp.single_apply]
    rw [← hc d, hm]
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [Multiset.count_cons, Finsupp.single_apply, hi, hj, eq_comm] <;> grind

theorem homogeneous_quadratic_matrix {ι : Type} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hp : p.IsHomogeneous 2) :
    ∃ Q : Matrix ι ι ℝ, Q.IsSymm ∧ p = quadraticPoly Q := by
  classical
  have atom (i j : ι) (c : ℝ) :
      quadraticPoly (fun u v => if u = i then if v = j then c else 0 else 0) =
        MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j := by
    unfold quadraticPoly
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro v _ hv
        simp [hv]
      · simp
    · intro u _ hu
      simp [hu]
    · simp
  have mono (d : ι →₀ ℕ) (h : d ∈ p.support) :
      ∃ Q : Matrix ι ι ℝ,
        MvPolynomial.monomial d (MvPolynomial.coeff d p) = quadraticPoly Q := by
    have hcoeff : MvPolynomial.coeff d p ≠ 0 := by
      first | exact MvPolynomial.mem_support_iff.mp h | exact Finsupp.mem_support_iff.mp h
    obtain ⟨i, j, hij⟩ := quadratic_weight_pair d (hp hcoeff)
    let c := MvPolynomial.coeff d p
    refine ⟨fun u v => if u = i then if v = j then c else 0 else 0, ?_⟩
    refine Eq.trans ?_ (atom i j c).symm
    change MvPolynomial.monomial d c =
      (MvPolynomial.monomial 0 c * MvPolynomial.monomial (Finsupp.single i 1) 1) *
        MvPolynomial.monomial (Finsupp.single j 1) 1
    simp only [MvPolynomial.monomial_mul, zero_add, mul_one, hij]
  have sums (s : Finset (ι →₀ ℕ)) (hs : ∀ d ∈ s, d ∈ p.support) :
      ∃ Q : Matrix ι ι ℝ,
        (∑ d ∈ s, MvPolynomial.monomial d (MvPolynomial.coeff d p)) = quadraticPoly Q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp [quadraticPoly]⟩
    | @insert d s hd ih =>
      obtain ⟨U, hU⟩ := mono d (hs d (by simp))
      obtain ⟨V, hV⟩ := ih (fun v hv => hs v (by simp [hv]))
      exact ⟨U + V, by rw [Finset.sum_insert hd, hU, hV, quadraticPoly_add]⟩
  obtain ⟨U, hU⟩ := sums p.support (fun _ hv => hv)
  have heq := p.as_sum.trans hU
  refine ⟨(2 : ℝ)⁻¹ • (U + Uᵀ), ?_, ?_⟩
  · ext i j
    simp [add_comm] <;> ring
  · rw [heq, quadraticPoly_smul, quadraticPoly_add, quadraticPoly_transpose]
    have hc : (MvPolynomial.C ((2 : ℝ)⁻¹) : MvPolynomial ι ℝ) * (1 + 1) = 1 := by
      simpa only [map_mul, map_add, map_one] using
        congrArg (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ)
          (show (2 : ℝ)⁻¹ * (1 + 1) = 1 by norm_num)
    linear_combination -(quadraticPoly U) * hc

theorem quadraticPoly_eval {ι : Type} [Fintype ι] (Q : Matrix ι ι ℝ) (v : ι → ℝ) :
    MvPolynomial.eval v (quadraticPoly Q) = v ⬝ᵥ (Q *ᵥ v) := by
  classical
  simp only [quadraticPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quadraticPoly_line_value {ι : Type} [Fintype ι] (Q : Matrix ι ι ℝ)
    (e x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePolynomial (quadraticPoly Q) e x) =
      ((e ⬝ᵥ (Q *ᵥ e) : ℝ) : ℂ) * z^2 -
        ((e ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ (Q *ᵥ e) : ℝ) : ℂ) * z +
        ((x ⬝ᵥ (Q *ᵥ x) : ℝ) : ℂ) := by
  classical
  have heval : Polynomial.aeval z (linePolynomial (quadraticPoly Q) e x) =
      ∑ i, ∑ j, (Q i j : ℂ) * ((e i : ℂ) * z - x i) * ((e j : ℂ) * z - x j) := by
    change Polynomial.aeval z ((MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) (quadraticPoly Q)) = _
    simp [quadraticPoly]
  rw [heval]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  push_cast
  simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem answer_P_degree_two {ι : Type} [Fintype ι]
    (p : MvPolynomial ι ℝ) (e : ι → ℝ) (hdeg : p.IsHomogeneous 2)
    (hp : IsHyperbolic p e) : IsSpectrahedral (hyperbolicityCone p e) := by
  classical
  obtain ⟨Q, hsym, hQ⟩ := homogeneous_quadratic_matrix p hdeg
  let c := MvPolynomial.eval e p
  have hc : c ≠ 0 := hp.2.1
  let T := c⁻¹ • Q
  have hT : quadraticPoly T = MvPolynomial.C c⁻¹ * p := by
    rw [hQ, ← quadraticPoly_smul]
  have hnorm : e ⬝ᵥ (T *ᵥ e) = 1 := by
    calc
      _ = MvPolynomial.eval e (quadraticPoly T) := (quadraticPoly_eval T e).symm
      _ = c⁻¹ * c := by rw [hT]; simp [c]
      _ = 1 := inv_mul_cancel₀ hc
  have hTeq (i j : ι) : T j i = T i j := by
    change c⁻¹ * Q j i = c⁻¹ * Q i j
    rw [show Q j i = Q i j from congrFun (congrFun hsym i) j]
  have normroot (x : ι → ℝ) (z : ℂ) :
      Polynomial.aeval z (linePolynomial p e x) = 0 ↔
        Polynomial.aeval z (linePolynomial (quadraticPoly T) e x) = 0 := by
    rw [hT]
    simp [linePolynomial, MvPolynomial.eval₂_mul, hc]
  let a := T *ᵥ e
  let H : Matrix ι ι ℝ := fun i j => a i * a j - T i j
  have hcross (x : ι → ℝ) : e ⬝ᵥ (T *ᵥ x) = x ⬝ᵥ (T *ᵥ e) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hTeq i j]
    ring
  have hD (x : ι → ℝ) : x ⬝ᵥ (H *ᵥ x) = (a ⬝ᵥ x)^2 - x ⬝ᵥ (T *ᵥ x) := by
    have hx (i : ι) : (H *ᵥ x) i = a i * (a ⬝ᵥ x) - (T *ᵥ x) i := by
      simp [H, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    simp only [dotProduct, hx, mul_sub, Finset.sum_sub_distrib, pow_two]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hex (x : ι → ℝ) (z : ℂ) :
      Polynomial.aeval z (linePolynomial p e x) = 0 ↔
        (z - ((a ⬝ᵥ x : ℝ) : ℂ))^2 = ((x ⬝ᵥ (H *ᵥ x) : ℝ) : ℂ) := by
    have hax : x ⬝ᵥ (T *ᵥ e) = a ⬝ᵥ x := by simp [a, dotProduct, mul_comm]
    rw [normroot x z, quadraticPoly_line_value, hnorm, hcross x, hax, hD]
    push_cast
    constructor <;> intro h <;> linear_combination h
  have hpos (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (H *ᵥ x) :=
    quadratic_discriminant_nonneg _ _ (fun z hz => hp.2.2 x z ((hex x z).2 hz))
  have hH : H.PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · change Hᴴ = H
      ext i j
      change a j * a i - T j i = a i * a j - T i j
      rw [hTeq i j, mul_comm (a j)]
    · intro x
      simpa only [star_trivial] using hpos x
  have hcone : hyperbolicityCone p e =
      {x : ι → ℝ | 0 ≤ a ⬝ᵥ x ∧ x ⬝ᵥ (H *ᵥ x) ≤ (a ⬝ᵥ x)^2} := by
    ext x
    change (∀ z : ℂ, Polynomial.aeval z (linePolynomial p e x) = 0 →
      z.im = 0 ∧ 0 ≤ z.re) ↔ _
    simp only [hex x]
    exact quadratic_roots_sign _ _ (hpos x)
  rw [hcone]
  exact quadratic_block_set_isSpectrahedral H hH a



end Problem
