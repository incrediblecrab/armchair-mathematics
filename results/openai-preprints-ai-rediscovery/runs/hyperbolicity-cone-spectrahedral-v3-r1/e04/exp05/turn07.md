```lean
namespace BorderElim

abbrev Mat (n : Type) (R : Type*) := Matrix n n R
variable {R : Type*} [CommRing R]

def double {n : Type} [DecidableEq n] (x : R) (M : Mat n R) : Mat (n ⊕ n) R :=
  Matrix.fromBlocks (x • 1) M M (-(x • 1))

theorem double_square {n : Type} [Fintype n] [DecidableEq n]
    (x k : R) (M : Mat n R) (h : M * M = k • 1) :
    double x M * double x M = (x*x+k) • 1 := by
  classical
  rw [double, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, smul_smul, h, add_neg_cancel]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases he : i = j <;>
    simp [Matrix.fromBlocks, he, add_comm, smul_eq_mul]

theorem double_symm {n : Type} [DecidableEq n] (x : R) (M : Mat n R) (h : M.IsSymm) :
    (double x M).IsSymm := by
  change M.transpose = M at h
  change (double x M).transpose = double x M
  simp [double, Matrix.fromBlocks_transpose, h]

abbrev J := (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)
abbrev I := J ⊕ J
def H (v w q : R) : Mat J R := double v (double w (q • (1 : Mat (Fin 1) R)))
def G (u v w q : R) : Mat I R := double u (H v w q)
def s (u v w q : R) := u+v+w+q
def a (u v w q : R) := u*v + u*w + u*q + v*w + v*q + w*q
def b (u v w q : R) := u*v*w + u*v*q + u*w*q + v*w*q
def C (u v w q : R) : Mat I R := s u v w q • 1 + G u v w q
def adjC (u v w q : R) : Mat I R := s u v w q • 1 - G u v w q
def k : I := Sum.inl (Sum.inl (Sum.inl 0))

theorem H_square (v w q : R) :
    H v w q * H v w q = (v*v+(w*w+q*q)) • 1 := by
  apply double_square
  apply double_square
  simp [smul_smul]

theorem G_square (u v w q : R) :
    G u v w q * G u v w q = (u*u+(v*v+(w*w+q*q))) • 1 :=
  double_square _ _ _ (H_square ..)

theorem C_symm (u v w q : R) : (C u v w q).IsSymm := by
  have h : (G u v w q).IsSymm := by
    apply double_symm
    apply double_symm
    apply double_symm
    change (q • (1 : Mat (Fin 1) R)).transpose = _
    simp
  change (G u v w q).transpose = _ at h
  change (C u v w q).transpose = _
  simp [C, h]

theorem adjC_mul (u v w q : R) :
    adjC u v w q * C u v w q = (2 * a u v w q) • 1 := by
  have h : s u v w q * s u v w q - (u*u+(v*v+(w*w+q*q))) = 2*a u v w q := by
    unfold s a
    ring
  simp only [C, adjC, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_add, smul_smul, G_square]
  rw [← h, sub_smul]
  abel

theorem adjC_kk (u v w q : R) : adjC u v w q k k = s u v w q-u := by
  simp [adjC, G, double, k, Matrix.fromBlocks]

theorem scalar_blocks_det [IsDomain R] {n : Type} [DecidableEq n] [Fintype n]
    (l r c : R) (M : Mat n R) (hl : l ≠ 0) (hM : M*M = c • 1) :
    (Matrix.fromBlocks (l • (1 : Mat n R)) M M (r • 1)).det =
      (l*r-c)^(Fintype.card n) := by
  let E : Mat (n ⊕ n) R :=
    Matrix.fromBlocks (1 : Mat n R) (0 : Mat n R) (-M) (l • (1 : Mat n R))
  have he : E * Matrix.fromBlocks (l • (1 : Mat n R)) M M (r • 1) =
      Matrix.fromBlocks (l • (1 : Mat n R)) M (0 : Mat n R) ((l*r-c) • (1 : Mat n R)) := by
    dsimp only [E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hM, smul_smul, sub_eq_add_neg,
      smul_zero, zero_add, add_zero, smul_neg, neg_add_cancel, add_neg_cancel,
      add_smul, neg_smul, add_comm, mul_comm]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card n) hl)
  have hd := congrArg Matrix.det he
  simpa only [Matrix.det_mul, E, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Matrix.det_one, mul_one, one_mul] using hd

theorem det_C [IsDomain R] (u v w q : R) (hn : s u v w q + u ≠ 0) :
    (C u v w q).det = (2*a u v w q)^4 := by
  have he : C u v w q = Matrix.fromBlocks ((s u v w q+u) • (1 : Mat J R))
      (H v w q) (H v w q) ((s u v w q-u) • 1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [C, G, double, Matrix.fromBlocks, h, sub_eq_add_neg]
  rw [he, scalar_blocks_det _ _ _ _ hn (H_square ..)]
  have h : (s u v w q+u)*(s u v w q-u)-(v*v+(w*w+q*q)) = 2*a u v w q := by
    unfold s a
    ring
  rw [h]
  norm_num [J]

section Arrow
variable {n o : Type} [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]

def B (k : n) (c : o → R) : Matrix (Fin 1) (n × o) R :=
  Matrix.of fun _ j => if j.1 = k then c j.2 else 0

def Z (k : n) (c : o → R) (adj : o → Mat n R) : Matrix (Fin 1) (n × o) R :=
  Matrix.of fun _ j => c j.2 * adj j.2 k j.1

theorem Z_mul_D (k : n) (c : o → R) (adj D : o → Mat n R) (d : R)
    (h : ∀ j, adj j * D j = d • 1) :
    Z k c adj * Matrix.blockDiagonal D = d • B k c := by
  ext i ⟨j,t⟩
  have he : (Z k c adj * Matrix.blockDiagonal D) i (j,t) =
      c t * (adj t * D t) k j := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Z, Matrix.blockDiagonal_apply,
      mul_ite, Finset.mul_sum, mul_assoc]
  rw [he, h t]
  by_cases hkj : k = j
  · subst j
    simp [B, mul_comm]
  · simp [B, hkj, Ne.symm hkj]

theorem Z_dot (k : n) (c : o → R) (adj : o → Mat n R) :
    (Z k c adj * (B k c).transpose) 0 0 = ∑ t, (c t)^2 * adj t k k := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Z, B, mul_ite, Finset.sum_ite_irrel,
    pow_two, mul_assoc, mul_left_comm, mul_comm]

def arrow (l : R) (k : n) (c : o → R) (D : o → Mat n R) : Mat (Fin 1 ⊕ (n × o)) R :=
  Matrix.fromBlocks (l • (1 : Mat (Fin 1) R)) (B k c) (B k c).transpose (Matrix.blockDiagonal D)

theorem arrow_det_clear (l d : R) (k : n) (c : o → R) (adj D : o → Mat n R)
    (h : ∀ j, adj j * D j = d • 1) :
    d * (arrow l k c D).det =
      (d*l - ∑ t, (c t)^2 * adj t k k) * ∏ t, (D t).det := by
  let h0 := d*l - ∑ t, (c t)^2 * adj t k k
  let E : Mat (Fin 1 ⊕ (n × o)) R :=
    Matrix.fromBlocks (d • (1 : Mat (Fin 1) R)) (-(Z k c adj))
      (0 : Matrix (n × o) (Fin 1) R) (1 : Mat (n × o) R)
  have htop : (d*l) • (1 : Mat (Fin 1) R) + -(Z k c adj * (B k c).transpose) = h0 • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [h0, Z_dot, sub_eq_add_neg]
  have he : E * arrow l k c D = Matrix.fromBlocks (h0 • (1 : Mat (Fin 1) R))
      (0 : Matrix (Fin 1) (n × o) R) (B k c).transpose (Matrix.blockDiagonal D) := by
    dsimp only [E, arrow]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.neg_mul,
      Z_mul_D k c adj D d h, add_neg_cancel, Matrix.zero_mul, zero_add, htop]
  have hd := congrArg Matrix.det he
  simpa [E, h0, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fin_one, Matrix.det_blockDiagonal] using hd

end Arrow

def Ds (u v w q : R) : Fin 4 → Mat I R :=
  ![C u v w q, C v u w q, C w u v q, C q u v w]

def adjs (u v w q : R) : Fin 4 → Mat I R :=
  ![adjC u v w q, adjC v u w q, adjC w u v q, adjC q u v w]

def cs (u v w q : R) : Fin 4 → R := ![2*u, 2*v, 2*w, 2*q]

def pencil (u v w q z : R) : Mat (Fin 1 ⊕ (I × Fin 4)) R :=
  arrow (6*z+2*s u v w q) k (cs u v w q) (Ds u v w q)

theorem pencil_det [IsDomain R] (u v w q z : R) (hd : 2*a u v w q ≠ 0)
    (hu : s u v w q + u ≠ 0) (hv : s v u w q + v ≠ 0)
    (hw : s w u v q + w ≠ 0) (hq : s q u v w + q ≠ 0) :
    (pencil u v w q z).det =
      12 * (z*a u v w q+b u v w q) * (2*a u v w q)^15 := by
  let d := 2*a u v w q
  have av : a v u w q = a u v w q := by unfold a; ring
  have aw : a w u v q = a u v w q := by unfold a; ring
  have aq : a q u v w = a u v w q := by unfold a; ring
  have hm (j : Fin 4) : adjs u v w q j * Ds u v w q j = d • 1 := by
    fin_cases j <;> simp [adjs, Ds, adjC_mul, av, aw, aq, d]
  have hb : d * (6*z+2*s u v w q) -
      ∑ t, (cs u v w q t)^2 * adjs u v w q t k k =
        12 * (z*a u v w q+b u v w q) := by
    simp [d, cs, adjs, Fin.sum_univ_succ, adjC_kk, s, a, b] <;> ring
  have hp : (∏ t, (Ds u v w q t).det) = d^16 := by
    simp [Ds, Fin.prod_univ_succ, det_C _ _ _ _ hu, det_C _ _ _ _ hv,
      det_C _ _ _ _ hw, det_C _ _ _ _ hq, av, aw, aq, d] <;> ring
  have he := arrow_det_clear (6*z+2*s u v w q) d k (cs u v w q) (adjs u v w q)
    (Ds u v w q) hm
  rw [hb, hp] at he
  apply mul_left_cancel₀ hd
  calc
    _ = 12 * (z*a u v w q+b u v w q) * d^16 := he
    _ = _ := by dsimp [d]; ring

noncomputable def Y (i : Fin 5) : MvPolynomial (Fin 5) ℝ := .X i

theorem universal_det :
    (pencil (Y 0) (Y 1) (Y 2) (Y 3) (Y 4)).det =
      12 * (Y 4*a (Y 0) (Y 1) (Y 2) (Y 3)+b (Y 0) (Y 1) (Y 2) (Y 3)) *
        (2*a (Y 0) (Y 1) (Y 2) (Y 3))^15 := by
  apply pencil_det <;> intro h <;>
    have h' := congrArg (MvPolynomial.eval (fun _ : Fin 5 => (1:ℝ))) h <;>
    norm_num [s, a, Y] at h'

end BorderElim
```
