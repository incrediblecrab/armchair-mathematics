import QuantumRACSharing.Bloch

/-!
# From the quantum model to a vector inequality (layer L1)

For receiver `i` let `Tᵢ` be the Pauli transfer matrix of the marginal channel `Λᵢ`,
`(Tᵢ)_{lk} = ½ Re Tr[Λᵢ(σ_k) σ_l]`, and let `oᵢ_y` be the Bloch vector of the observable
`Mᵢ_y(0) − Mᵢ_y(1)`. Then
* `‖T₁ a‖² + ‖T₂ b‖² ≤ 1` for orthonormal `a, b` (the two anticommuting observables
  `σ_aᵀ ⊗ σ_c ⊗ 𝟙` and `σ_bᵀ ⊗ 𝟙 ⊗ σ_d` on the Choi matrix), and
* `(S₁ + S₂)/2 ≤ 1/2 + E_x ‖Σ_y s_y(x) v_y‖ / (2n)` with `v_y = (T₁ᵀ o₁_y + T₂ᵀ o₂_y)/2` and
  `s_y(x) = ±1` the sign of `x_y`: the bias terms average out because `x` is uniform.
-/

open Matrix
open scoped Kronecker

namespace QuantumRAC

/-- `σ_k`, the Pauli matrices. -/
def sigma (k : Fin 3) : Op := pauli (Pi.single k 1)

/-- `Λ₁(A) = Tr_{B₂} Λ(A)`. -/
def chan1 (J : Op3) (A : Op) : Op := traceOutB2 (channel J A)

/-- `Λ₂(A) = Tr_{B₁} Λ(A)`. -/
def chan2 (J : Op3) (A : Op) : Op := traceOutB1 (channel J A)

/-- Pauli transfer matrix of `Λ₁`: `(T₁)_{lk} = ½ Re Tr[Λ₁(σ_k) σ_l]`. -/
noncomputable def transfer1 (J : Op3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun l k => (chan1 J (sigma k) * sigma l).trace.re / 2

/-- Pauli transfer matrix of `Λ₂`. -/
noncomputable def transfer2 (J : Op3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun l k => (chan2 J (sigma k) * sigma l).trace.re / 2

/-- The sign `(-1)^{x_y}`: `+1` for symbol `0`, `-1` for symbol `1`. -/
def sgn (b : Fin 2) : ℝ := if b = 0 then 1 else -1

/-- `E_x ‖Σ_y s_y(x) v_y‖` over uniform `x ∈ [2]ⁿ`. -/
noncomputable def meanNorm (n : ℕ) (v : Fin n → V3) : ℝ :=
  (1 / 2 ^ n) * ∑ x : Fin n → Fin 2,
    Real.sqrt ((∑ y, sgn (x y) • v y) ⬝ᵥ (∑ y, sgn (x y) • v y))

/-- The constraint the channel puts on the two transfer matrices. -/
def ChannelConstraint (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ a b : V3, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → a ⬝ᵥ b = 0 →
    (T₁ *ᵥ a) ⬝ᵥ (T₁ *ᵥ a) + (T₂ *ᵥ b) ⬝ᵥ (T₂ *ᵥ b) ≤ 1



open Matrix
open scoped BigOperators Kronecker

lemma pauli_eq_sum (a : V3) : pauli a = ∑ k, (a k : ℂ) • sigma k := by
  simp only [Fin.sum_univ_three, sigma, ← pauli_smul, ← pauli_add]
  apply congrArg pauli
  funext i
  fin_cases i <;>
    simp (config := { decide := true }) [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma chan1_add (J : Op3) (A B : Op) : chan1 J (A + B) = chan1 J A + chan1 J B := by
  funext i j
  simp only [chan1, traceOutB2, channel, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma chan1_smul (J : Op3) (r : ℂ) (A : Op) : chan1 J (r • A) = r • chan1 J A := by
  funext i j
  simp only [chan1, traceOutB2, channel, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]

lemma chan2_add (J : Op3) (A B : Op) : chan2 J (A + B) = chan2 J A + chan2 J B := by
  funext i j
  simp only [chan2, traceOutB1, channel, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma chan2_smul (J : Op3) (r : ℂ) (A : Op) : chan2 J (r • A) = r • chan2 J A := by
  funext i j
  simp only [chan2, traceOutB1, channel, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]

lemma re_trace_mul_pauli (X : Op) (o : V3) :
    (X * pauli o).trace.re = ∑ l, o l * (X * sigma l).trace.re := by
  rw [pauli_eq_sum o]
  simp [Fin.sum_univ_three, mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re]

lemma re_trace_chan1_pauli_mul (J : Op3) (a : V3) (B : Op) :
    (chan1 J (pauli a) * B).trace.re = ∑ k, a k * (chan1 J (sigma k) * B).trace.re := by
  rw [pauli_eq_sum a, Fin.sum_univ_three, Fin.sum_univ_three, chan1_add, chan1_add,
    chan1_smul, chan1_smul, chan1_smul]
  simp only [add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]

lemma re_trace_chan2_pauli_mul (J : Op3) (a : V3) (B : Op) :
    (chan2 J (pauli a) * B).trace.re = ∑ k, a k * (chan2 J (sigma k) * B).trace.re := by
  rw [pauli_eq_sum a, Fin.sum_univ_three, Fin.sum_univ_three, chan2_add, chan2_add,
    chan2_smul, chan2_smul, chan2_smul]
  simp only [add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]

lemma dot_transfer1 (J : Op3) (a c : V3) :
    c ⬝ᵥ (transfer1 J *ᵥ a) = (chan1 J (pauli a) * pauli c).trace.re / 2 := by
  rw [re_trace_mul_pauli (chan1 J (pauli a)) c]
  simp only [re_trace_chan1_pauli_mul J a, transfer1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma dot_transfer2 (J : Op3) (a c : V3) :
    c ⬝ᵥ (transfer2 J *ᵥ a) = (chan2 J (pauli a) * pauli c).trace.re / 2 := by
  rw [re_trace_mul_pauli (chan2 J (pauli a)) c]
  simp only [re_trace_chan2_pauli_mul J a, transfer2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

set_option maxHeartbeats 2000000 in
lemma trace_chan1_mul (J : Op3) (A B : Op) :
    (chan1 J A * B).trace = (J * (Aᵀ ⊗ₖ (B ⊗ₖ (1 : Op)))).trace := by
  classical
  simp [chan1, traceOutB2, channel, Matrix.trace, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

set_option maxHeartbeats 2000000 in
lemma trace_chan2_mul (J : Op3) (A D : Op) :
    (chan2 J A * D).trace = (J * (Aᵀ ⊗ₖ ((1 : Op) ⊗ₖ D))).trace := by
  classical
  simp [chan2, traceOutB1, channel, Matrix.trace, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

lemma trace_choi {J : Op3} (hJ : IsChannel J) : J.trace = 2 := by
  change (∑ p : Fin 2 × (Fin 2 × Fin 2), J p p) = 2
  rw [Fintype.sum_prod_type]
  simp only [hJ.2]
  norm_num [Fin.sum_univ_two]

private lemma channel_trace_preserved {J : Op3} (hJ : IsChannel J) (A : Op) :
    (channel J A).trace = A.trace := by
  change (∑ p : Fin 2 × Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, A i j * J (i, p) (j, p)) = A.trace
  calc
    _ = ∑ i : Fin 2, ∑ j : Fin 2, A i j * ∑ p : Fin 2 × Fin 2, J (i, p) (j, p) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = A.trace := by
      simp only [hJ.2]
      simp [Matrix.trace, Fin.sum_univ_two]

lemma trace_chan1 {J : Op3} (hJ : IsChannel J) (A : Op) : (chan1 J A).trace = A.trace := by
  rw [← channel_trace_preserved hJ A]
  change (∑ b : Fin 2, ∑ c : Fin 2, channel J A (b, c) (b, c)) =
    ∑ p : Fin 2 × Fin 2, channel J A p p
  rw [Fintype.sum_prod_type]

lemma trace_chan2 {J : Op3} (hJ : IsChannel J) (A : Op) : (chan2 J A).trace = A.trace := by
  rw [← channel_trace_preserved hJ A]
  change (∑ c : Fin 2, ∑ b : Fin 2, channel J A (b, c) (b, c)) =
    ∑ p : Fin 2 × Fin 2, channel J A p p
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm



open Matrix
open scoped Kronecker ComplexOrder

lemma re_trace_mul_involution_le {J Z : Op3} (hJ : J.PosSemidef) (hZ : Zᴴ = Z) (hZ2 : Z * Z = 1) :
    (J * Z).trace.re ≤ J.trace.re := by
  let W : Op3 := 1 - Z
  have hW : Wᴴ = W := by
    simp only [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hZ]
  have hWW : W * W = W + W := by
    calc
      W * W = (1 - Z) - (Z - 1) := by
        simp only [W, sub_mul, mul_sub, one_mul, mul_one, hZ2]
      _ = W + W := by rw [← neg_sub (1 : Op3) Z, sub_neg_eq_add]
  have ht : (W * J * W).trace =
      (J.trace - (J * Z).trace) + (J.trace - (J * Z).trace) := by
    calc
      (W * J * W).trace = (W * (J * W)).trace := by rw [mul_assoc]
      _ = (J * W * W).trace := Matrix.trace_mul_comm _ _
      _ = (J * (W * W)).trace := by rw [mul_assoc]
      _ = _ := by
        rw [hWW, mul_add, Matrix.trace_add]
        simp only [W, mul_sub, mul_one, Matrix.trace_sub]
  have hp := (hJ.mul_mul_conjTranspose_same W).trace_nonneg
  rw [hW, ht] at hp
  have hr := (Complex.le_def.mp hp).1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re] at hr
  linarith only [hr]

set_option maxHeartbeats 1000000 in
lemma involution_combo (a b c d : V3) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0)
    (hc : c ⬝ᵥ c = 1) (hd : d ⬝ᵥ d = 1) (α γ : ℝ) (hαγ : α ^ 2 + γ ^ 2 = 1) :
    let Z : Op3 := (α : ℂ) • ((pauli a)ᵀ ⊗ₖ (pauli c ⊗ₖ (1 : Op))) +
      (γ : ℂ) • ((pauli b)ᵀ ⊗ₖ ((1 : Op) ⊗ₖ pauli d))
    Zᴴ = Z ∧ Z * Z = 1 := by
  classical
  have hsq (v : V3) (hv : v ⬝ᵥ v = 1) : pauli v * pauli v = (1 : Op) := by
    have h : pauli v * pauli v + pauli v * pauli v = (2 : ℂ) • (1 : Op) := by
      simpa [hv] using pauli_anticomm v v
    apply Matrix.ext
    intro i j
    have hij := congrArg (fun P : Op => P i j) h
    change (pauli v * pauli v) i j + (pauli v * pauli v) i j =
      (2 : ℂ) * (1 : Op) i j at hij
    calc
      (pauli v * pauli v) i j =
          ((pauli v * pauli v) i j + (pauli v * pauli v) i j) / 2 := by ring
      _ = (1 : Op) i j := by rw [hij] <;> ring
  have hsqT (v : V3) (hv : v ⬝ᵥ v = 1) : (pauli v)ᵀ * (pauli v)ᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose (hsq v hv)
  have hanti : pauli a * pauli b + pauli b * pauli a = 0 := by
    simpa [hab] using pauli_anticomm a b
  have hantiT : (pauli a)ᵀ * (pauli b)ᵀ + (pauli b)ᵀ * (pauli a)ᵀ = 0 := by
    simpa only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero, add_comm]
      using congrArg Matrix.transpose hanti
  have hhermT (v : V3) : ((pauli v)ᵀ)ᴴ = (pauli v)ᵀ :=
    congrArg Matrix.transpose (pauli_conjTranspose v)
  have hprod {m n : Type} [Fintype m] [Fintype n]
      (P Q : Matrix m m ℂ) (S T : Matrix n n ℂ) :
      (P ⊗ₖ S) * (Q ⊗ₖ T) = (P * Q) ⊗ₖ (S * T) := by
    first
    | apply Matrix.mul_kronecker_mul
    | symm; apply Matrix.mul_kronecker_mul
  let X : Op3 := (pauli a)ᵀ ⊗ₖ (pauli c ⊗ₖ (1 : Op))
  let Y : Op3 := (pauli b)ᵀ ⊗ₖ ((1 : Op) ⊗ₖ pauli d)
  have hXX : X * X = 1 := by
    simp only [X, hprod, hsqT a ha, hsq c hc, one_mul, Matrix.one_kronecker_one]
  have hYY : Y * Y = 1 := by
    simp only [Y, hprod, hsqT b hb, hsq d hd, one_mul, Matrix.one_kronecker_one]
  have hXY : X * Y + Y * X = 0 := by
    simp only [X, Y, hprod, mul_one, one_mul]
    rw [← Matrix.add_kronecker, hantiT] <;>
      exact Matrix.ext fun i j => by simp [Matrix.kronecker_apply]
  have hcoef : (α : ℂ) * α + (γ : ℂ) * γ = 1 := by
    simpa only [pow_two, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
      using congrArg (fun t : ℝ => (t : ℂ)) hαγ
  change ((α : ℂ) • X + (γ : ℂ) • Y)ᴴ = (α : ℂ) • X + (γ : ℂ) • Y ∧
    ((α : ℂ) • X + (γ : ℂ) • Y) * ((α : ℂ) • X + (γ : ℂ) • Y) = 1
  constructor
  · simp only [X, Y, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hhermT,
      pauli_conjTranspose] <;> simp [Complex.star_def]
  · have e1 : ((α : ℂ) • X + (γ : ℂ) • Y) * ((α : ℂ) • X + (γ : ℂ) • Y) =
        ((α : ℂ) * α) • (X * X) + ((α : ℂ) * γ) • (X * Y + Y * X) +
          ((γ : ℂ) * γ) • (Y * Y) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
      rw [mul_comm (γ : ℂ) (α : ℂ)]
      abel
    rw [e1, hXX, hYY, hXY, smul_zero, add_zero, ← add_smul, hcoef, one_smul]

lemma anticomm_bound {J : Op3} (hJ : IsChannel J) (a b c d : V3) (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) (hc : c ⬝ᵥ c = 1) (hd : d ⬝ᵥ d = 1) (α γ : ℝ)
    (hαγ : α ^ 2 + γ ^ 2 = 1) :
    α * (c ⬝ᵥ (transfer1 J *ᵥ a)) + γ * (d ⬝ᵥ (transfer2 J *ᵥ b)) ≤ 1 := by
  let X : Op3 := (pauli a)ᵀ ⊗ₖ (pauli c ⊗ₖ (1 : Op))
  let Y : Op3 := (pauli b)ᵀ ⊗ₖ ((1 : Op) ⊗ₖ pauli d)
  let Z : Op3 := (α : ℂ) • X + (γ : ℂ) • Y
  have hz : Zᴴ = Z ∧ Z * Z = 1 := involution_combo a b c d ha hb hab hc hd α γ hαγ
  have hval : α * (J * X).trace.re + γ * (J * Y).trace.re ≤ 2 := by
    have h := re_trace_mul_involution_le hJ.1 hz.1 hz.2
    rw [trace_choi hJ] at h
    simpa [Z, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re] using h
  rw [dot_transfer1, dot_transfer2, trace_chan1_mul, trace_chan2_mul]
  change α * ((J * X).trace.re / 2) + γ * ((J * Y).trace.re / 2) ≤ 1
  nlinarith only [hval]

theorem channelConstraint {J : Op3} (hJ : IsChannel J) :
    ChannelConstraint (transfer1 J) (transfer2 J) := by
  intro a b ha hb hab
  let u : V3 := transfer1 J *ᵥ a
  let w : V3 := transfer2 J *ᵥ b
  have hscale (s t : ℝ) (v : V3) :
      (s • v) ⬝ᵥ (t • v) = s * t * (v ⬝ᵥ v) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] <;> ring
  have pick (v : V3) : ∃ (s : ℝ) (e : V3),
      e ⬝ᵥ e = 1 ∧ s ^ 2 = v ⬝ᵥ v ∧ s * (e ⬝ᵥ v) = s ^ 2 := by
    have hv : 0 ≤ v ⬝ᵥ v := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    let s := Real.sqrt (v ⬝ᵥ v)
    have hs : s ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv
    by_cases h0 : s = 0
    · exact ⟨s, a, ha, hs, by simp [h0]⟩
    · refine ⟨s, s⁻¹ • v, ?_, hs, ?_⟩
      · rw [hscale, ← hs]
        field_simp [h0] <;> ring
      · have he : (s⁻¹ • v) ⬝ᵥ v = s⁻¹ * (v ⬝ᵥ v) := by
          simpa only [one_smul, mul_one] using hscale s⁻¹ 1 v
        rw [he, ← hs]
        field_simp [h0] <;> ring
  obtain ⟨p, c, hc, hp, hpc⟩ := pick u
  obtain ⟨q, d, hd, hq, hqd⟩ := pick w
  change u ⬝ᵥ u + w ⬝ᵥ w ≤ 1
  rw [← hp, ← hq]
  let r := Real.sqrt (p ^ 2 + q ^ 2)
  have hr : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h0 : r = 0
  · rw [← hr, h0] <;> norm_num
  have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
  have hunit : (p / r) ^ 2 + (q / r) ^ 2 = 1 := by
    simp only [div_pow]
    rw [← add_div, ← hr, div_self (pow_ne_zero 2 h0)]
  have h := anticomm_bound hJ a b c d ha hb hab hc hd (p / r) (q / r) hunit
  have hsum : (p ^ 2 + q ^ 2) / r ≤ 1 := by
    calc
      (p ^ 2 + q ^ 2) / r = p / r * (c ⬝ᵥ u) + q / r * (d ⬝ᵥ w) := by
        rw [← hpc, ← hqd]
        ring
      _ ≤ 1 := h
  nlinarith only [(div_le_iff₀ hrpos).mp hsum, hr, sq_nonneg (r - 1)]




open Matrix
open scoped BigOperators Matrix ComplexOrder

/-- Uniform `x` makes each sign average to zero. -/
lemma sum_sgn {n : ℕ} (y : Fin n) : ∑ x : Fin n → Fin 2, sgn (x y) = 0 := by
  classical
  let f (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0
  have hf (b : Fin 2) : f (f b) = b := by
    fin_cases b <;> norm_num [f]
  have hs (b : Fin 2) : sgn (f b) = -sgn b := by
    fin_cases b <;> norm_num [sgn, f]
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun x i => f (x i)
      invFun := fun x i => f (x i)
      left_inv := fun x => funext (fun i => hf (x i))
      right_inv := fun x => funext (fun i => hf (x i)) }
  have he := e.sum_comp (fun x : Fin n → Fin 2 => sgn (x y))
  change (∑ x : Fin n → Fin 2, sgn (f (x y))) = ∑ x : Fin n → Fin 2, sgn (x y) at he
  simp only [hs, Finset.sum_neg_distrib] at he
  linarith

private lemma reduction_state_data {R : Op} (hR : IsState R) :
    R = ((1 / 2 : ℝ) : ℂ) • (1 : Op) + pauli (blochVec R) ∧
      blochVec R ⬝ᵥ blochVec R ≤ (1 / 2 : ℝ) ^ 2 := by
  have ht : (R 0 0).re + (R 1 1).re = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using congrArg Complex.re hR.2
  have hc : scalarPart R = 1 / 2 := by
    unfold scalarPart
    rw [ht]
  have he := hermitian_decomp hR.1.isHermitian
  rw [hc] at he
  refine ⟨he, ?_⟩
  exact (psd_bloch (c := 1 / 2) (z := blochVec R) (by
    rw [← he]
    exact hR.1)).2

private lemma reduction_effect_bound {M : Fin 2 → Op} (hM : IsMeasurement M) :
    ((2 : ℝ) • blochVec (M 0)) ⬝ᵥ ((2 : ℝ) • blochVec (M 0)) ≤ 1 := by
  let c := scalarPart (M 0)
  let u := blochVec (M 0)
  have he : M 0 = (c : ℂ) • (1 : Op) + pauli u :=
    hermitian_decomp (hM.1 0).isHermitian
  have he' : M 1 = ((1 - c : ℝ) : ℂ) • (1 : Op) + pauli ((-1 : ℝ) • u) := by
    calc
      M 1 = (M 0 + M 1) - M 0 := by simp
      _ = 1 - M 0 := by rw [hM.2]
      _ = _ := by
        rw [he, pauli_smul]
        apply Matrix.ext
        intro i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
        ring
  have hp := psd_bloch (c := c) (z := u) (by
    rw [← he]
    exact hM.1 0)
  have hm := psd_bloch (c := 1 - c) (z := (-1 : ℝ) • u) (by
    rw [← he']
    exact hM.1 1)
  have hm' : u ⬝ᵥ u ≤ (1 - c) ^ 2 := by
    simpa [dotProduct, Pi.smul_apply, smul_eq_mul] using hm.2
  have hu : u ⬝ᵥ u ≤ (1 / 2 : ℝ) ^ 2 := by
    by_cases h : c ≤ 1 / 2
    · have h' : 0 ≤ 1 / 2 + c := by linarith only [hp.1]
      nlinarith only [hp.2, mul_nonneg (sub_nonneg.mpr h) h']
    · have h' : 0 ≤ c - 1 / 2 := by linarith
      have h'' : 0 ≤ 1 / 2 + (1 - c) := by linarith only [hm.1]
      nlinarith only [hm', mul_nonneg h' h'']
  change ((2 : ℝ) • u) ⬝ᵥ ((2 : ℝ) • u) ≤ 1
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at hu ⊢
  nlinarith only [hu]

private lemma reduction_trace_right (X Y : Op) (c : ℝ) :
    (X * ((c : ℂ) • (1 : Op) + Y)).trace.re =
      c * X.trace.re + (X * Y).trace.re := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im] <;> ring

private lemma reduction_trace_left (X Y B : Op) (c : ℝ) :
    (((c : ℂ) • X + Y) * B).trace.re =
      c * (X * B).trace.re + (Y * B).trace.re := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im] <;> ring

private lemma reduction_dual (T : Matrix (Fin 3) (Fin 3) ℝ) (u z : V3) :
    (Tᵀ *ᵥ ((2 : ℝ) • u)) ⬝ᵥ z = 2 * (u ⬝ᵥ (T *ᵥ z)) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
    Pi.smul_apply, smul_eq_mul] <;> ring

set_option maxHeartbeats 800000 in
private lemma reduction_score {n : ℕ} (hn : 0 < n) (ρ : (Fin n → Fin 2) → Op)
    (M : Fin n → Fin 2 → Op) (F : Op → Op) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hρ : ∀ x, IsState (ρ x)) (hM : ∀ y, IsMeasurement (M y))
    (hadd : ∀ A B, F (A + B) = F A + F B)
    (hsmul : ∀ (r : ℂ) A, F (r • A) = r • F A)
    (htr : ∀ A, (F A).trace = A.trace)
    (hT : ∀ a c : V3, c ⬝ᵥ (T *ᵥ a) = (F (pauli a) * pauli c).trace.re / 2) :
    successProb n (fun x => F (ρ x)) M =
      1 / 2 + (1 / ((n : ℝ) * 2 ^ n)) *
        ∑ x : Fin n → Fin 2, ∑ y : Fin n,
          sgn (x y) * ((Tᵀ *ᵥ ((2 : ℝ) • blochVec (M y 0))) ⬝ᵥ blochVec (ρ x)) := by
  classical
  let u (y : Fin n) := blochVec (M y 0)
  let z (x : Fin n → Fin 2) := blochVec (ρ x)
  let K (y : Fin n) :=
    scalarPart (M y 0) - 1 / 2 + (F 1 * pauli (u y)).trace.re / 2
  let D (x : Fin n → Fin 2) (y : Fin n) := (Tᵀ *ᵥ ((2 : ℝ) • u y)) ⬝ᵥ z x
  have hpoint (x : Fin n → Fin 2) (y : Fin n) (b : Fin 2) :
      (F (ρ x) * M y b).trace.re =
        1 / 2 + (sgn b * K y + sgn b * D x y) := by
    have ht : (F (ρ x)).trace.re = 1 := by simp [htr, (hρ x).2]
    have hs : F (ρ x) = ((1 / 2 : ℝ) : ℂ) • F 1 + F (pauli (z x)) := by
      calc
        F (ρ x) = F (((1 / 2 : ℝ) : ℂ) • (1 : Op) + pauli (z x)) :=
          congrArg F (reduction_state_data (hρ x)).1
        _ = _ := by rw [hadd, hsmul]
    have hj : (F (ρ x) * pauli (u y)).trace.re =
        (F 1 * pauli (u y)).trace.re / 2 + 2 * (u y ⬝ᵥ (T *ᵥ z x)) := by
      rw [hs, reduction_trace_left, hT]
      ring
    have he : M y 0 = (scalarPart (M y 0) : ℂ) • (1 : Op) + pauli (u y) :=
      hermitian_decomp ((hM y).1 0).isHermitian
    have h0 : (F (ρ x) * M y 0).trace.re = 1 / 2 + K y + D x y := by
      calc
        (F (ρ x) * M y 0).trace.re =
            (F (ρ x) * ((scalarPart (M y 0) : ℂ) • (1 : Op) + pauli (u y))).trace.re :=
          congrArg (fun A : Op => (F (ρ x) * A).trace.re) he
        _ = _ := by
          rw [reduction_trace_right, ht, hj]
          dsimp only [K, D]
          rw [reduction_dual]
          ring
    have hsum : (F (ρ x) * M y 0).trace.re + (F (ρ x) * M y 1).trace.re = 1 := by
      calc
        _ = (F (ρ x) * (M y 0 + M y 1)).trace.re := by
          rw [mul_add, Matrix.trace_add, Complex.add_re]
        _ = 1 := by rw [(hM y).2, mul_one, ht]
    fin_cases b <;> norm_num [sgn] <;> linarith only [h0, hsum]
  have hcancel : (∑ x : Fin n → Fin 2, ∑ y : Fin n, sgn (x y) * K y) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    rw [← Finset.sum_mul, sum_sgn, zero_mul]
  have hconst : (∑ _x : Fin n → Fin 2, ∑ _y : Fin n, (1 / 2 : ℝ)) =
      (n : ℝ) * 2 ^ n / 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun] <;> ring
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hp' : (2 : ℝ) ^ n ≠ 0 := by positivity
  change (1 / ((n : ℝ) * 2 ^ n)) *
      (∑ x : Fin n → Fin 2, ∑ y : Fin n, (F (ρ x) * M y (x y)).trace.re) =
    1 / 2 + (1 / ((n : ℝ) * 2 ^ n)) *
      ∑ x : Fin n → Fin 2, ∑ y : Fin n, sgn (x y) * D x y
  simp only [hpoint, Finset.sum_add_distrib, hcancel, hconst, zero_add]
  field_simp [hn', hp'] <;> ring

private lemma reduction_sum_dot {n : ℕ} (f : Fin n → V3) (z : V3) :
    (∑ y, f y) ⬝ᵥ z = ∑ y, (f y ⬝ᵥ z) := by
  simp only [dotProduct, Fin.sum_univ_three, Finset.sum_apply, Finset.sum_mul,
    Finset.sum_add_distrib]

set_option maxHeartbeats 800000 in
private lemma reduction_half_norm (z w : V3) (hz : z ⬝ᵥ z ≤ (1 / 2 : ℝ) ^ 2) :
    w ⬝ᵥ z ≤ Real.sqrt (w ⬝ᵥ w) / 2 := by
  have hw : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith only [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have hcs : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ w) * (z ⬝ᵥ z) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith only [sq_nonneg (w 0 * z 1 - w 1 * z 0),
      sq_nonneg (w 0 * z 2 - w 2 * z 0), sq_nonneg (w 1 * z 2 - w 2 * z 1)]
  have hs : (w ⬝ᵥ z) ^ 2 ≤ (Real.sqrt (w ⬝ᵥ w) / 2) ^ 2 := by
    nlinarith only [hcs, mul_le_mul_of_nonneg_left hz hw, Real.sq_sqrt hw]
  have hn : 0 ≤ Real.sqrt (w ⬝ᵥ w) / 2 := by positivity
  by_contra h
  have hlt : Real.sqrt (w ⬝ᵥ w) / 2 < w ⬝ᵥ z := lt_of_not_ge h
  have hp : 0 < (w ⬝ᵥ z) + Real.sqrt (w ⬝ᵥ w) / 2 := by linarith only [hn, hlt]
  nlinarith only [hs, mul_pos (sub_pos.mpr hlt) hp]

/-- The bound on one receiver's value, with `zₓ` the Bloch vector of `ρₓ` (so `ρₓ = ½𝟙 + zₓ·σ`). -/
theorem reduction {n : ℕ} (hn : 0 < n) (ρ : (Fin n → Fin 2) → Op) (J : Op3)
    (M₁ M₂ : Fin n → Fin 2 → Op) (hρ : ∀ x, IsState (ρ x)) (hJ : IsChannel J)
    (h₁ : ∀ y, IsMeasurement (M₁ y)) (h₂ : ∀ y, IsMeasurement (M₂ y)) :
    ∃ o₁ o₂ : Fin n → V3, (∀ y, o₁ y ⬝ᵥ o₁ y ≤ 1) ∧ (∀ y, o₂ y ⬝ᵥ o₂ y ≤ 1) ∧
      (S₁ n ρ J M₁ + S₂ n ρ J M₂) / 2 ≤
        1 / 2 + meanNorm n (fun y => (1 / 2 : ℝ) •
          ((transfer1 J)ᵀ *ᵥ o₁ y + (transfer2 J)ᵀ *ᵥ o₂ y)) / (2 * n) := by
  classical
  let o₁ (y : Fin n) := (2 : ℝ) • blochVec (M₁ y 0)
  let o₂ (y : Fin n) := (2 : ℝ) • blochVec (M₂ y 0)
  refine ⟨o₁, o₂, fun y => reduction_effect_bound (h₁ y),
    fun y => reduction_effect_bound (h₂ y), ?_⟩
  let p (y : Fin n) := (transfer1 J)ᵀ *ᵥ o₁ y
  let q (y : Fin n) := (transfer2 J)ᵀ *ᵥ o₂ y
  let v (y : Fin n) := (1 / 2 : ℝ) • (p y + q y)
  let w (x : Fin n → Fin 2) : V3 := ∑ y, sgn (x y) • v y
  let z (x : Fin n → Fin 2) := blochVec (ρ x)
  let A (x : Fin n → Fin 2) := ∑ y, sgn (x y) * (p y ⬝ᵥ z x)
  let B (x : Fin n → Fin 2) := ∑ y, sgn (x y) * (q y ⬝ᵥ z x)
  have hS₁ : S₁ n ρ J M₁ = 1 / 2 + (1 / ((n : ℝ) * 2 ^ n)) * ∑ x, A x :=
    reduction_score hn ρ M₁ (chan1 J) (transfer1 J) hρ h₁
      (chan1_add J) (chan1_smul J) (trace_chan1 hJ) (dot_transfer1 J)
  have hS₂ : S₂ n ρ J M₂ = 1 / 2 + (1 / ((n : ℝ) * 2 ^ n)) * ∑ x, B x :=
    reduction_score hn ρ M₂ (chan2 J) (transfer2 J) hρ h₂
      (chan2_add J) (chan2_smul J) (trace_chan2 hJ) (dot_transfer2 J)
  have hw (x : Fin n → Fin 2) : w x ⬝ᵥ z x = (A x + B x) / 2 := by
    calc
      w x ⬝ᵥ z x = ∑ y, ((sgn (x y) • v y) ⬝ᵥ z x) :=
        reduction_sum_dot (fun y => sgn (x y) • v y) (z x)
      _ = ∑ y, (sgn (x y) * (p y ⬝ᵥ z x) + sgn (x y) * (q y ⬝ᵥ z x)) / 2 := by
        apply Finset.sum_congr rfl
        intro y _
        simp [v, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] <;> ring
      _ = (A x + B x) / 2 := by
        simp only [A, B, div_eq_mul_inv, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  have hsum : ((∑ x, A x) + ∑ x, B x) / 2 ≤
      (∑ x : Fin n → Fin 2, Real.sqrt (w x ⬝ᵥ w x)) / 2 := by
    calc
      _ = ∑ x : Fin n → Fin 2, (A x + B x) / 2 := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ ∑ x : Fin n → Fin 2, Real.sqrt (w x ⬝ᵥ w x) / 2 := by
        apply Finset.sum_le_sum
        intro x _
        rw [← hw x]
        exact reduction_half_norm (z x) (w x) (reduction_state_data (hρ x)).2
      _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]
  change (S₁ n ρ J M₁ + S₂ n ρ J M₂) / 2 ≤
    1 / 2 + ((1 / (2 : ℝ) ^ n) * ∑ x, Real.sqrt (w x ⬝ᵥ w x)) / (2 * (n : ℝ))
  calc
    _ = 1 / 2 + (1 / ((n : ℝ) * 2 ^ n)) * (((∑ x, A x) + ∑ x, B x) / 2) := by
      rw [hS₁, hS₂]
      ring
    _ ≤ 1 / 2 + (1 / ((n : ℝ) * 2 ^ n)) * ((∑ x, Real.sqrt (w x ⬝ᵥ w x)) / 2) :=
      by
        have hc : (0 : ℝ) ≤ 1 / ((n : ℝ) * 2 ^ n) := by positivity
        have := mul_le_mul_of_nonneg_left hsum hc
        linarith
    _ = _ := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
      have hp' : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hn', hp'] <;> ring


end QuantumRAC
