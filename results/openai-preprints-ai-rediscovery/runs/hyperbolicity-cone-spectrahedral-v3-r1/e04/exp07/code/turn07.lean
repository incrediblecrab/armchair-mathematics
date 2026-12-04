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


-- from e01/library/l00
open Problem

theorem linePolynomial_rename {ι J : Type} (f : J → ι)
    (Q : MvPolynomial J ℝ) (e x : ι → ℝ) :
    linePolynomial (MvPolynomial.rename f Q) e x =
      linePolynomial Q (e ∘ f) (x ∘ f) := by
  unfold linePolynomial
  simp only [MvPolynomial.eval₂_rename, Function.comp_def]

-- from e01/library/l01
open Problem

theorem hyperbolicityCone_rename {ι J : Type} (f : J → ι)
    (Q : MvPolynomial J ℝ) (e : ι → ℝ) :
    hyperbolicityCone (MvPolynomial.rename f Q) e =
      (fun x : ι → ℝ => x ∘ f) ⁻¹' hyperbolicityCone Q (e ∘ f) := by
  apply Set.ext
  intro x
  simp only [Set.mem_preimage, hyperbolicityCone, Set.mem_ofPred_eq, linePolynomial_rename]

-- from e01/library/l02
open Problem

theorem isSpectrahedral_rename {ι J : Type} [Fintype ι] [Fintype J]
    (f : J → ι) (Q : MvPolynomial J ℝ) (e : ι → ℝ)
    (h : IsSpectrahedral (hyperbolicityCone Q (e ∘ f))) :
    IsSpectrahedral (hyperbolicityCone (MvPolynomial.rename f Q) e) := by
  classical
  obtain ⟨N, hN, A, hA, hK⟩ := h
  let B (i : ι) : Matrix (Fin N) (Fin N) ℝ :=
    ∑ j : J, if f j = i then A j else 0
  have hsym (i : ι) : (B i).IsSymm := by
    change (B i).transpose = B i
    apply Matrix.ext
    intro a b
    change (B i) b a = (B i) a b
    simp only [B, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : f j = i
    · simp only [if_pos hj]
      exact congrFun (congrFun (hA j) a) b
    · simp [hj]
  have hsum (x : ι → ℝ) :
      (∑ i, x i • B i) = ∑ j, x (f j) • A j := by
    simp only [B, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (f j)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  refine ⟨N, hN, B, hsym, ?_⟩
  rw [hyperbolicityCone_rename, hK]
  apply Set.ext
  intro x
  change (∑ j, (x ∘ f) j • A j).PosSemidef ↔ (∑ i, x i • B i).PosSemidef
  simp only [hsum, Function.comp_apply]

-- from e01/library/l03
theorem graph_clear_denominators {R : Type} [CommRing R] (a b : R) (D : Polynomial R) :
    ∃ (n : ℕ) (c : R), ∀ (K : Type) [Field K] (f : R →+* K), f a ≠ 0 →
      D.eval₂ f (-(f b) / f a) * (f a) ^ n = f c := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, c, hc⟩ := hp
    obtain ⟨m, d, hd⟩ := hq
    refine ⟨n + m, c * a ^ m + d * a ^ n, ?_⟩
    intro K _ f ha
    simp only [Polynomial.eval₂_add, map_add, map_mul, map_pow, pow_add]
    rw [← hc K f ha, ← hd K f ha]
    ring
  | monomial n r =>
    refine ⟨n, r * (-b) ^ n, ?_⟩
    intro K _ f ha
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, map_neg, div_pow]
    field_simp [ha]

-- from e01/library/l04
theorem graph_root_transfer {ι : Type} (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : Polynomial (MvPolynomial ι ℝ))
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hD : ∀ x ∈ Set.univ.pi s,
      D.eval₂ (MvPolynomial.eval x) (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0)
    {K : Type} [Field K] (f : MvPolynomial ι ℝ →+* K) (hf : f a ≠ 0) :
    D.eval₂ f (-(f b) / f a) = 0 := by
  obtain ⟨n, c, h⟩ := graph_clear_denominators a b D
  have hc : c = 0 := by
    apply MvPolynomial.funext_set s hs
    intro x hx
    simpa only [hD x hx, zero_mul, map_zero] using (h ℝ (MvPolynomial.eval x) (ha x hx)).symm
  have he := h K f hf
  rw [hc, map_zero, mul_eq_zero] at he
  exact he.resolve_right (pow_ne_zero _ hf)

-- from e01/library/l05
theorem graph_linear_primitive {R : Type} [CommRing R] [IsDomain R]
    {a b : R} (hab : IsRelPrime a b) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).IsPrimitive := by
  intro r hr
  apply hab
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      using ((Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 1)
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      using ((Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0)

-- from e01/library/l06
theorem graph_map_dvd {R K : Type} [CommRing R] [Field K] (a b : R) (D : Polynomial R)
    (f : R →+* K) (ha : f a ≠ 0) (h : D.eval₂ f (-(f b) / f a) = 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).map f ∣ D.map f := by
  have hd : Polynomial.X - Polynomial.C (-(f b) / f a) ∣ D.map f := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simpa only [Polynomial.IsRoot, Polynomial.eval_map] using h
  obtain ⟨q, hq⟩ := hd
  refine ⟨Polynomial.C ((f a)⁻¹) * q, ?_⟩
  rw [hq, ← mul_assoc]
  congr 1
  have hu : Polynomial.C (f a) * Polynomial.C ((f a)⁻¹) = (1 : Polynomial K) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    add_mul, div_eq_mul_inv, neg_mul, map_neg, sub_neg_eq_add, map_mul]
  rw [mul_right_comm _ Polynomial.X _, hu, one_mul]

-- from e01/library/l07
theorem rational_graph_dvd {ι : Type} (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (D : Polynomial (MvPolynomial ι ℝ))
    (hab : IsRelPrime a b)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hD : ∀ x ∈ Set.univ.pi s,
      D.eval₂ (MvPolynomial.eval x) (-(MvPolynomial.eval x b) / MvPolynomial.eval x a) = 0) :
    Polynomial.C a * Polynomial.X + Polynomial.C b ∣ D := by
  classical
  let F := FractionRing (MvPolynomial ι ℝ)
  let f := algebraMap (MvPolynomial ι ℝ) F
  have ha0 : a ≠ 0 := by
    intro h
    let x := fun i => (hs i).nonempty.choose
    have hx : x ∈ Set.univ.pi s := fun i _ => (hs i).nonempty.choose_spec
    exact ha x hx (by simp [h])
  have hf : f a ≠ 0 := by
    intro h
    apply ha0
    apply IsFractionRing.injective (MvPolynomial ι ℝ) F
    change f a = f 0
    simpa only [map_zero] using h
  apply (graph_linear_primitive hab).dvd_of_fraction_map_dvd_fraction_map (K := F)
  exact graph_map_dvd a b D f hf (graph_root_transfer s hs a b D ha hD f hf)

-- from e01/library/l08
noncomputable def graphCubicA : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 1 * MvPolynomial.X 2

noncomputable def graphCubicB : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

-- from e01/library/l09
theorem graph_X_prime (i : Fin 3) : Prime (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) := by
  let f : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = i then 0 else MvPolynomial.X j)
  have fx (j : Fin 3) : f (MvPolynomial.X j) = (if j = i then 0 else MvPolynomial.X j) := by
    simp [f]
  have hk (p : MvPolynomial (Fin 3) ℝ) : MvPolynomial.X i ∣ p - f p := by
    induction p using MvPolynomial.induction_on
    · simp [f]
    · rename_i p q hp hq
      rw [map_add, show p + q - (f p + f q) = (p - f p) + (q - f q) by ring]
      exact dvd_add hp hq
    · rename_i p j hp
      by_cases h : j = i
      · subst j
        simp [fx]
      · rw [map_mul, fx, if_neg h, ← sub_mul]
        exact dvd_mul_of_dvd_left hp _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simpa using congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℝ))) h
  · intro h
    simpa [fx] using h.map f
  · intro p q hpq
    have hh : f p * f q = 0 := by simpa [fx] using map_dvd f hpq
    rcases mul_eq_zero.mp hh with h | h
    · exact Or.inl (by simpa only [h, sub_zero] using hk p)
    · exact Or.inr (by simpa only [h, sub_zero] using hk q)

-- from e01/library/l10
theorem graphCubic_coprime : IsRelPrime graphCubicA graphCubicB := by
  have hr (i : Fin 3) : IsRelPrime graphCubicA (MvPolynomial.X i) := by
    apply IsRelPrime.symm
    apply ((graph_X_prime i).irreducible.isRelPrime_iff_not_dvd).2
    intro hd
    let x := fun j : Fin 3 => if j = i then (0 : ℝ) else 1
    have hz : MvPolynomial.eval x graphCubicA = 0 := by
      simpa [x] using map_dvd (MvPolynomial.eval x) hd
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    have ho : MvPolynomial.eval x graphCubicA = 1 := by
      rcases hi with h | h | h <;>
        simp [graphCubicA, x, h, show (0 : Fin 3) ≠ 1 by decide,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide]
    exact one_ne_zero (ho.symm.trans hz)
  exact ((hr 0).mul_right (hr 1)).mul_right (hr 2)

-- from e01/library/l11
theorem graphCubicA_pos (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval x graphCubicA := by
  simp only [graphCubicA, map_add, map_mul, MvPolynomial.eval_X]
  exact add_pos (add_pos (mul_pos (hx 0) (hx 1)) (mul_pos (hx 0) (hx 2)))
    (mul_pos (hx 1) (hx 2))

-- from e01/library/l12
theorem graphCubic_dvd (D : Polynomial (MvPolynomial (Fin 3) ℝ))
    (hD : ∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
      D.eval₂ (MvPolynomial.eval x)
        (-(MvPolynomial.eval x graphCubicB) / MvPolynomial.eval x graphCubicA) = 0) :
    Polynomial.C graphCubicA * Polynomial.X + Polynomial.C graphCubicB ∣ D := by
  apply rational_graph_dvd (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0)
    graphCubicA graphCubicB D graphCubic_coprime
  · intro x hx
    exact (graphCubicA_pos x (fun i => hx i (Set.mem_univ i))).ne'
  · intro x hx
    exact hD x (fun i => hx i (Set.mem_univ i))

-- from e01/library/l13
noncomputable def graphCubicRay :
    Polynomial (MvPolynomial (Fin 3) ℝ) →+* Polynomial ℝ :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom Polynomial.C (fun _ => (Polynomial.X : Polynomial ℝ))) 0

theorem graphCubic_ray_bound (D : Polynomial (MvPolynomial (Fin 3) ℝ))
    (hd : Polynomial.C graphCubicA * Polynomial.X + Polynomial.C graphCubicB ∣ D)
    (hn : graphCubicRay D ≠ 0) : 3 ≤ (graphCubicRay D).natDegree := by
  have hb : graphCubicRay (Polynomial.C graphCubicA * Polynomial.X + Polynomial.C graphCubicB) =
      (Polynomial.X : Polynomial ℝ) ^ 3 := by
    simp [graphCubicRay, graphCubicB, pow_succ]
  have hr := map_dvd graphCubicRay hd
  rw [hb] at hr
  simpa using Polynomial.natDegree_le_of_dvd hr hn

-- from e01/library/l14
theorem graphCubic_det (u v w z : ℝ) :
    (!![u + z, z, z; z, v + z, z; z, z, w + z] : Matrix (Fin 3) (Fin 3) ℝ).det =
      u * v * w + z * (u * v + u * w + v * w) := by
  simp [Matrix.det_fin_three] <;> ring

noncomputable def splitTraceBlock {r k : Type} [Fintype r] [Fintype k]
    (H S : Matrix r r ℝ) (B : Matrix k k ℝ) (K : Matrix r k ℝ)
    (Y : Matrix k r ℝ) : ℝ :=
  (S.transpose * H * S + S.transpose * K * Y +
    Y.transpose * K.transpose * S + Y.transpose * B * Y).trace

theorem split_trace_minimum {r k : Type} [Fintype r] [Fintype k]
    (H S : Matrix r r ℝ) {B : Matrix k k ℝ} (hB : B.PosSemidef)
    (C : Matrix k r ℝ) :
    IsLeast (Set.range (splitTraceBlock H S B (C.transpose * B)))
      (S.transpose * (H - C.transpose * B * C) * S).trace := by
  have ht (V : Matrix k r ℝ) : V.conjTranspose = V.transpose := by
    ext i j
    simp
  have hbt : B.transpose = B := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.isHermitian i) j
  have h (Y : Matrix k r ℝ) :
      splitTraceBlock H S B (C.transpose * B) Y =
        (S.transpose * (H - C.transpose * B * C) * S).trace +
        ((Y + C * S).transpose * B * (Y + C * S)).trace := by
    unfold splitTraceBlock
    rw [← Matrix.trace_add]
    congr 1
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      hbt, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  constructor
  · exact ⟨-(C * S), by simp [h]⟩
  · rintro _ ⟨Y, rfl⟩
    rw [h]
    have hn := (hB.conjTranspose_mul_mul_same (Y + C * S)).trace_nonneg
    rw [ht] at hn
    linarith

theorem split_trace_schur_test {r k : Type} [Fintype r] [Fintype k]
    (H : Matrix r r ℝ) {B : Matrix k k ℝ} (hB : B.PosSemidef)
    (C : Matrix k r ℝ) :
    (∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      ∀ Y : Matrix k r ℝ, 0 ≤ splitTraceBlock H S B (C.transpose * B) Y) ↔
    (∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      0 ≤ (S.transpose * (H - C.transpose * B * C) * S).trace) := by
  constructor
  · intro h S hs hz
    obtain ⟨Y, hY⟩ := (split_trace_minimum H S hB C).1
    rw [← hY]
    exact h S hs hz Y
  · intro h S hs hz Y
    exact (h S hs hz).trans ((split_trace_minimum H S hB C).2 ⟨Y, rfl⟩)

theorem split_gram_trace_nonneg {a b : Type} [Fintype a] [Fintype b]
    (V : Matrix a b ℝ) : 0 ≤ (V.transpose * V).trace := by
  classical
  have ht : V.conjTranspose = V.transpose := by ext i j; simp
  simpa only [ht, Matrix.mul_one] using
    ((Matrix.PosSemidef.one : (1 : Matrix a a ℝ).PosSemidef).conjTranspose_mul_mul_same V).trace_nonneg

theorem split_trace_shift {r k : Type} [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (H S : Matrix r r ℝ) (B : Matrix k k ℝ)
    (K : Matrix r k ℝ) (Y : Matrix k r ℝ) (δ : ℝ) :
    splitTraceBlock (H + δ • 1) S (B + δ • 1) K Y =
      splitTraceBlock H S B K Y + δ * ((S.transpose * S).trace + (Y.transpose * Y).trace) := by
  have hr {a b c : Type} [Fintype b] (V : Matrix a b ℝ) (W : Matrix b c ℝ) :
      V * (δ • W) = δ • (V * W) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hl {a b c : Type} [Fintype b] (V : Matrix a b ℝ) (W : Matrix b c ℝ) :
      (δ • V) * W = δ • (V * W) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp only [splitTraceBlock, Matrix.mul_add, Matrix.add_mul, hr, hl, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

theorem split_trace_regularize {r k : Type} [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (H : Matrix r r ℝ) (B : Matrix k k ℝ)
    (K : Matrix r k ℝ) :
    (∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      ∀ Y : Matrix k r ℝ, 0 ≤ splitTraceBlock H S B K Y) ↔
    (∀ δ : ℝ, 0 < δ → ∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      ∀ Y : Matrix k r ℝ, 0 ≤ splitTraceBlock (H + δ • 1) S (B + δ • 1) K Y) := by
  constructor
  · intro h δ hδ S hs hz Y
    rw [split_trace_shift]
    exact add_nonneg (h S hs hz Y) (mul_nonneg hδ.le
      (add_nonneg (split_gram_trace_nonneg S) (split_gram_trace_nonneg Y)))
  · intro h S hs hz Y
    let q := splitTraceBlock H S B K Y
    let g := (S.transpose * S).trace + (Y.transpose * Y).trace
    have hg : 0 ≤ g := add_nonneg (split_gram_trace_nonneg S) (split_gram_trace_nonneg Y)
    change 0 ≤ q
    by_contra! hq
    have hd : 0 < -q / (g + 1) := div_pos (neg_pos.mpr hq) (by linarith)
    have hh := h _ hd S hs hz Y
    rw [split_trace_shift] at hh
    change 0 ≤ q + -q / (g + 1) * g at hh
    have hm := mul_nonneg hh (show 0 ≤ g + 1 by linarith)
    rw [add_mul, mul_right_comm (-q / (g + 1)) g, div_mul_cancel₀ _ (by linarith)] at hm
    linarith

theorem split_closed_schur_test {r k : Type} [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (H : Matrix r r ℝ) {B : Matrix k k ℝ}
    (hB : B.PosSemidef) (K : Matrix r k ℝ) :
    (∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      ∀ Y : Matrix k r ℝ, 0 ≤ splitTraceBlock H S B K Y) ↔
    (∀ δ : ℝ, 0 < δ → ∀ S : Matrix r r ℝ, S.IsSymm → S.trace = 0 →
      0 ≤ (S.transpose *
        (H + δ • 1 - K * (B + δ • 1)⁻¹ * K.transpose) * S).trace) := by
  rw [split_trace_regularize]
  apply forall_congr'
  intro δ
  apply forall_congr'
  intro hδ
  let T := B + δ • (1 : Matrix k k ℝ)
  have hT : T.PosDef := by
    change (B + δ • (1 : Matrix k k ℝ)).PosDef
    rw [add_comm]
    exact ((Matrix.PosDef.one : (1 : Matrix k k ℝ).PosDef).smul hδ).add_posSemidef hB
  have ht : T.transpose = T := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hT.isHermitian i) j
  let C := T⁻¹ * K.transpose
  have hc : T * C = K.transpose := by
    dsimp only [C]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT.det_pos.ne'),
      Matrix.one_mul]
  have hct : C.transpose * T = K := by
    simpa only [Matrix.transpose_mul, ht, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hc
  have htest := split_trace_schur_test (H + δ • 1) hT.posSemidef C
  rw [hct] at htest
  simpa only [C, T, Matrix.mul_assoc] using htest



end Problem
