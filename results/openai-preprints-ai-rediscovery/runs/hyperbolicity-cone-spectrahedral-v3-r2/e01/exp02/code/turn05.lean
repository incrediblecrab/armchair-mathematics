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
  Matrix.fromBlocks (Matrix.of fun _ _ => b) (Matrix.of fun _ i => G.mulVec x i)
    (Matrix.of fun i _ => G.mulVec x i) (b • G)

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
  have hc : Matrix.mulVec (Matrix.of fun i (_ : Unit) => G.mulVec x i) (z ∘ Sum.inl) =
      s • G.mulVec x := by
    funext i
    simp [Matrix.mulVec, dotProduct, s, mul_comm]
  have hd : (b • G).mulVec y = b • G.mulVec y := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  unfold quadBlock
  erw [Matrix.fromBlocks_mulVec]
  rw [sp, hc, hd, dotProduct_add, dotProduct_smul, dotProduct_smul]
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

theorem gramRegion_spectrahedral {ι : Type} [Fintype ι] {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) (u : ι → ℝ) :
    IsSpectrahedral {x : ι → ℝ | 0 ≤ x ⬝ᵥ u ∧ x ⬝ᵥ G.mulVec x ≤ (x ⬝ᵥ u)^2} := by
  classical
  let f := Fintype.equivFin (Unit ⊕ ι)
  let C (k : ι) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromBlocks
    (Matrix.of fun _ _ => u k) (Matrix.of fun _ j => G j k)
    (Matrix.of fun j _ => G j k) (u k • G)
  let A (k : ι) := (C k).submatrix f.symm f.symm
  have hs (i j : ι) : G j i = G i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG.isHermitian i) j
  refine ⟨_, Fintype.card_pos, A, ?_, ?_⟩
  · intro k
    ext i j
    change C k (f.symm j) (f.symm i) = C k (f.symm i) (f.symm j)
    cases f.symm i <;> cases f.symm j <;> simp [C, Matrix.fromBlocks, hs]
  · ext x
    have he : (∑ k, x k • A k) = (quadBlock G (x ⬝ᵥ u) x).submatrix f.symm f.symm := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A, Matrix.submatrix_apply]
      cases f.symm i <;> cases f.symm j <;>
        simp [C, quadBlock, Matrix.fromBlocks, Matrix.mulVec, dotProduct, Finset.mul_sum,
          mul_comm, mul_left_comm]
    change (0 ≤ x ⬝ᵥ u ∧ x ⬝ᵥ G.mulVec x ≤ (x ⬝ᵥ u)^2) ↔ _
    rw [← quadBlock_psd_iff hG, Set.mem_ofPred_eq, he]
    refine ⟨fun h => h.submatrix _, fun h => ?_⟩
    have hid (M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) :
        M.submatrix (fun i => i) (fun j => j) = M := by ext; rfl
    simpa [Matrix.submatrix_submatrix, Function.comp_def, hid] using h.submatrix f

private theorem discr_nonneg_of_real_roots (b D : ℝ)
    (h : ∀ t : ℂ, (t - (b:ℂ))^2 = (D:ℂ) → t.im = 0) : 0 ≤ D := by
  by_contra! hn
  let r := Real.sqrt (-D)
  have hr : r^2 = -D := Real.sq_sqrt (by linarith)
  have hp : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hz := h ((b:ℂ) + (r:ℂ)*Complex.I) (by
    rw [add_sub_cancel_left, mul_pow, Complex.I_sq]
    exact_mod_cast (show r^2 * (-1) = D by linarith))
  simp [Complex.mul_im, hp.ne'] at hz

private theorem quad_roots_nonneg_iff (b D : ℝ) (hD : 0 ≤ D) :
    (∀ t : ℂ, (t - (b:ℂ))^2 = (D:ℂ) → t.im = 0 ∧ 0 ≤ t.re) ↔
      0 ≤ b ∧ D ≤ b^2 := by
  let r := Real.sqrt D
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r^2 = D := Real.sq_sqrt hD
  have hc : (r:ℂ)^2 = (D:ℂ) := by exact_mod_cast hr₂
  constructor
  · intro h
    have hm := (h ((b:ℂ) - r) (by linear_combination hc)).2
    have hle : r ≤ b := by simpa using hm
    exact ⟨hr.trans hle, hr₂ ▸ (by gcongr : r^2 ≤ b^2)⟩
  · rintro ⟨hb, hsq⟩ t ht
    have hle : r ≤ b := (sq_le_sq₀ hr hb).mp (hr₂ ▸ hsq)
    have hf : (t - ((b:ℂ) - r)) * (t - ((b:ℂ) + r)) = 0 := by
      linear_combination ht - hc
    rcases mul_eq_zero.mp hf with h | h
    · rw [sub_eq_zero.mp h]
      simp [sub_nonneg.mpr hle]
    · rw [sub_eq_zero.mp h]
      simp [add_nonneg hb hr]

private theorem quad_monomials {ι : Type} {p : MvPolynomial ι ℝ}
    (hp : p.IsHomogeneous 2) {m : ι →₀ ℕ} (hm : m ∈ p.support) :
    ∃ i j : ι, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  have hw := hp (MvPolynomial.mem_support_iff.mp hm)
  have hcard : (Finsupp.toMultiset m).card = 2 := by
    simpa [Finsupp.card_toMultiset, Finsupp.weight_apply, Finsupp.sum] using hw
  obtain ⟨i,j,h⟩ := Multiset.card_eq_two.mp hcard
  refine ⟨i,j,?_⟩
  apply Multiset.toFinsupp.symm.injective
  simpa [Finsupp.toMultiset_single] using h

private def quadRep {ι : Type} [Fintype ι] (q : MvPolynomial ι ℝ) : Prop :=
  ∃ M : Matrix ι ι ℝ, M.IsSymm ∧
    (∀ x, MvPolynomial.eval x q = x ⬝ᵥ M.mulVec x) ∧
    ∀ e x (t : ℂ), Polynomial.aeval t (linePolynomial q e x) =
      (↑(e ⬝ᵥ M.mulVec e) : ℂ)*t^2 - 2*↑(x ⬝ᵥ M.mulVec e)*t + ↑(x ⬝ᵥ M.mulVec x)

private theorem squareRep {ι : Type} [Fintype ι] (i j : ι) (c : ℝ) :
    quadRep (MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X j)) := by
  classical
  let M := Matrix.single i j (c/2) + Matrix.single j i (c/2)
  have elem (k l : ι) (v w : ι → ℝ) :
      v ⬝ᵥ (Matrix.single k l (c/2)).mulVec w = v k * (c/2 * w l) := by
    rw [Matrix.single_mulVec]
    simp [dotProduct, Function.update_apply, mul_ite]
  have form (v w : ι → ℝ) : v ⬝ᵥ M.mulVec w =
      v i * (c/2 * w j) + v j * (c/2 * w i) := by
    simp only [M, Matrix.add_mulVec, dotProduct_add, elem]
  refine ⟨M, ?_, ?_, ?_⟩
  · change M.transpose = M
    first
    | simpa only [M, Matrix.transpose_add, Matrix.transpose_single] using
        (add_comm (Matrix.single j i (c/2)) (Matrix.single i j (c/2)))
    | ext k l
      simp [M, Matrix.single, eq_comm, and_comm, add_comm]
  · intro x
    rw [form]
    simp <;> ring
  · intro e x t
    simp only [form]
    simp [linePolynomial, MvPolynomial.eval₂_mul] <;> push_cast <;> ring

private theorem homogeneous_quadRep {ι : Type} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : p.IsHomogeneous 2) : quadRep p := by
  classical
  let S : AddSubmonoid (MvPolynomial ι ℝ) := {
    carrier := {q | quadRep q}
    zero_mem' := by
      refine ⟨0, rfl, ?_, ?_⟩
      · intro x; simp
      · intro e x t; simp [linePolynomial]
    add_mem' := by
      rintro q r ⟨B,hB,hBe,hBl⟩ ⟨C,hC,hCe,hCl⟩
      refine ⟨B+C,hB.add hC,?_,?_⟩
      · intro x
        simp [hBe, hCe, Matrix.add_mulVec, dotProduct_add]
      · intro e x t
        have hadd : linePolynomial (q+r) e x =
            linePolynomial q e x + linePolynomial r e x :=
          map_add (MvPolynomial.eval₂Hom Polynomial.C
            (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))) q r
        simp only [hadd, map_add, hBl, hCl, Matrix.add_mulVec, dotProduct_add,
          Complex.ofReal_add]
        ring }
  change p ∈ S
  rw [p.as_sum]
  apply S.sum_mem
  intro m hm
  obtain ⟨i,j,hij⟩ := quad_monomials hp hm
  have termRep (c : ℝ) : quadRep (MvPolynomial.monomial m c) := by
    have he : MvPolynomial.monomial m c =
        MvPolynomial.C c * (MvPolynomial.X i * MvPolynomial.X j) := by
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial,
        one_mul, mul_one, hij]
    rw [he]
    exact squareRep i j c
  exact termRep _

theorem quadratic_spectrahedral {ι : Type} [Fintype ι] {p : MvPolynomial ι ℝ}
    {e : ι → ℝ} (h : IsHyperbolic p e) (hp : p.IsHomogeneous 2) :
    IsSpectrahedral (hyperbolicityCone p e) := by
  classical
  obtain ⟨B,hB,hval,hline⟩ := homogeneous_quadRep hp
  let a := e ⬝ᵥ B.mulVec e
  have ha : a ≠ 0 := fun hzero => h.2.1 ((hval e).trans hzero)
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  let u := a⁻¹ • B.mulVec e
  let G := Matrix.vecMulVec u u - a⁻¹ • B
  have hu (x : ι → ℝ) : x ⬝ᵥ u = a⁻¹ * (x ⬝ᵥ B.mulVec e) := dotProduct_smul _ _ _
  have hq (x : ι → ℝ) : x ⬝ᵥ G.mulVec x =
      (x ⬝ᵥ u)^2 - a⁻¹ * (x ⬝ᵥ B.mulVec x) := by
    have ho : (Matrix.vecMulVec u u).mulVec x = (x ⬝ᵥ u) • u := by
      funext i
      change (∑ j, (u i * u j) * x j) = (x ⬝ᵥ u) * u i
      rw [dotProduct_comm x u, mul_comm _ (u i)]
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    simp only [G, Matrix.sub_mulVec, ho, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, pow_two]
  have root (x : ι → ℝ) (t : ℂ) :
      Polynomial.aeval t (linePolynomial p e x) = 0 ↔
        (t - ↑(x ⬝ᵥ u))^2 = ↑(x ⬝ᵥ G.mulVec x) := by
    have hf : Polynomial.aeval t (linePolynomial p e x) =
        (a:ℂ) * ((t - ↑(x ⬝ᵥ u))^2 - ↑(x ⬝ᵥ G.mulVec x)) := by
      rw [hline, hq, hu]
      change (a:ℂ)*t^2 - 2*↑(x ⬝ᵥ B.mulVec e)*t + ↑(x ⬝ᵥ B.mulVec x) = _
      push_cast
      field_simp [hac] <;> ring
    simp only [hf, mul_eq_zero, hac, false_or, sub_eq_zero]
  have hn (x : ι → ℝ) : 0 ≤ x ⬝ᵥ G.mulVec x :=
    discr_nonneg_of_real_roots _ _ (fun t ht => h.2.2 x t ((root x t).mpr ht))
  have hg : G.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      have hij : B j i = B i j := congrFun (congrFun hB i) j
      simp [Matrix.conjTranspose_apply, G, Matrix.vecMulVec, hij, mul_comm]
    · simpa only [star_trivial] using hn
  have heq : hyperbolicityCone p e =
      {x : ι → ℝ | 0 ≤ x ⬝ᵥ u ∧ x ⬝ᵥ G.mulVec x ≤ (x ⬝ᵥ u)^2} := by
    ext x
    change (∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 →
      t.im = 0 ∧ 0 ≤ t.re) ↔ (0 ≤ x ⬝ᵥ u ∧ x ⬝ᵥ G.mulVec x ≤ (x ⬝ᵥ u)^2)
    simp only [root]
    exact quad_roots_nonneg_iff _ _ (hn x)
  rw [heq]
  exact gramRegion_spectrahedral hg u



end Problem
