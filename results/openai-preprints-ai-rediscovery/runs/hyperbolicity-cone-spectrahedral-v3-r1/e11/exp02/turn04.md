```lean
namespace QuarticCurve

noncomputable section

def axialH (s w : ℝ) : ℝ := 3*s^4 + w^4 - 4*s^3*w

def curve {R : Type*} [CommRing R] (k : R) : Fin 3 → R :=
  ![2*k, 1-2*k-2*k^2, (4*k+2*k^2-1)*(1+2*k^2)]

theorem curve_relation (k : ℝ) :
    (curve k 2)^2 = axialH (curve k 0) (curve k 1) := by
  simp [curve, axialH]
  ring

theorem curve_positive {k : ℝ} (hk : 1 < k) : 0 ≤ curve k 2 := by
  change 0 ≤ (4*k+2*k^2-1)*(1+2*k^2)
  exact mul_nonneg (by nlinarith only [hk, sq_nonneg k]) (by positivity)

theorem eval_comp {α β : Type} (v : β → ℝ) (Y : α → MvPolynomial β ℝ)
    (D : MvPolynomial α ℝ) :
    MvPolynomial.eval v (MvPolynomial.eval₂Hom MvPolynomial.C Y D) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (Y i)) D := by
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; simp

theorem curve_transfer (D : MvPolynomial (Fin 3) ℝ)
    (hd : ∀ x : Fin 3 → ℝ, 0 ≤ x 2 →
      (x 2)^2 = axialH (x 0) (x 1) → MvPolynomial.eval x D = 0) :
    MvPolynomial.eval ![0, 1, -1] D = 0 := by
  let X : MvPolynomial Unit ℝ := MvPolynomial.X ()
  let F := MvPolynomial.eval₂Hom MvPolynomial.C (curve X) D
  have he (k : ℝ) :
      MvPolynomial.eval (fun _ : Unit => k) F = MvPolynomial.eval (curve k) D := by
    dsimp only [F]
    rw [eval_comp]
    apply congrArg (fun y : Fin 3 → ℝ => MvPolynomial.eval y D)
    funext i
    fin_cases i <;> simp [curve, X]
  have hF : F = 0 := by
    apply MvPolynomial.funext_set (fun _ : Unit => Set.Ioi (1 : ℝ))
      (fun _ => Set.Ioi_infinite 1)
    intro x hx
    have hc : x = fun _ : Unit => x () := by funext i; cases i; rfl
    calc
      MvPolynomial.eval x F = MvPolynomial.eval (fun _ : Unit => x ()) F :=
        congrArg (fun v => MvPolynomial.eval v F) hc
      _ = MvPolynomial.eval (curve (x ())) D := he _
      _ = 0 := hd _ (curve_positive (hx () (Set.mem_univ ()))) (curve_relation _)
      _ = MvPolynomial.eval x 0 := (map_zero _).symm
  have h0 := (he 0).symm
  rw [hF, map_zero] at h0
  simpa [curve] using h0

def axialMatrix {R : Type*} [CommRing R] {m n : ℕ}
    (U V : Matrix (Fin m) (Fin n) R) (x : Fin 3 → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => (6*(x 0)^2 + 2*(x 1)^2 + x 2)*(if i = j then 1 else 0) -
    ∑ k, (x 0*U k i + x 1*V k i)*(x 0*U k j + x 1*V k j)

theorem forced_axis_eigenvalue {m n : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (htop : ∀ x : Fin 3 → ℝ, 0 ≤ x 2 → (x 2)^2 = axialH (x 0) (x 1) →
      (axialMatrix U V x).det = 0) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - V.transpose * V).det = 0 := by
  let liftM (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) (MvPolynomial (Fin 3) ℝ) :=
    fun k i => MvPolynomial.C (A k i)
  let M := axialMatrix (liftM U) (liftM V) MvPolynomial.X
  have he (x : Fin 3 → ℝ) : MvPolynomial.eval x M.det = (axialMatrix U V x).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change MvPolynomial.eval x (M i j) = _
    by_cases hij : i = j <;> simp [M, axialMatrix, liftM, hij]
  have hz := curve_transfer M.det (fun x hx hr => (he x).trans (htop x hx hr))
  rw [he] at hz
  have hm : axialMatrix U V ![0, 1, -1] =
      (1 : Matrix (Fin n) (Fin n) ℝ) - V.transpose * V := by
    ext i j
    by_cases hij : i = j <;> simp [axialMatrix, Matrix.one_apply, Matrix.mul_apply, hij] <;> ring
  rwa [hm] at hz

def energy {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i)^2

def signed {n : ℕ} (u v w y : Fin n → ℝ) (s t : ℝ) : Fin n → ℝ :=
  fun i => s*u i + t*v i + s*t*w i + y i

theorem sign_sum {n : ℕ} (u v w y : Fin n → ℝ) :
    energy (signed u v w y 1 1) + energy (signed u v w y 1 (-1)) +
      energy (signed u v w y (-1) 1) + energy (signed u v w y (-1) (-1)) =
      4*(energy u + energy v + energy w + energy y) := by
  simp only [energy, signed, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem energy_of_kernel {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : ((1 : Matrix (Fin n) (Fin n) ℝ) - V.transpose * V).mulVec v = 0) :
    energy (V.mulVec v) = energy v := by
  have hh : (V.transpose * V).mulVec v = v := by
    simpa [Matrix.sub_mulVec, sub_eq_zero, eq_comm] using hv
  have hb (k : Fin m) : ∑ i, v i * V k i = V.mulVec v k := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have he : dotProduct v ((V.transpose * V).mulVec v) = energy (V.mulVec v) := by
    rw [← Matrix.mulVec_mulVec]
    change (∑ i, v i * ∑ k, V k i * (V.mulVec v) k) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hb, energy, pow_two]
  rw [hh] at he
  simpa [energy, dotProduct, pow_two] using he.symm

theorem forced_sign_gap {m n : ℕ} (A B C V : Matrix (Fin m) (Fin n) ℝ)
    (htop : ∀ x : Fin 3 → ℝ, 0 ≤ x 2 → (x 2)^2 = axialH (x 0) (x 1) →
      (axialMatrix (A+B+C) V x).det = 0)
    (hA : ∀ v, energy (A.mulVec v) ≤ 2*energy v)
    (hB : ∀ v, energy (B.mulVec v) ≤ 2*energy v)
    (hC : ∀ v, energy (C.mulVec v) ≤ 2*energy v) :
    ∃ (v : Fin n → ℝ) (s t : ℝ), v ≠ 0 ∧ s^2 = 1 ∧ t^2 = 1 ∧
      energy (signed (A.mulVec v) (B.mulVec v) (C.mulVec v) (V.mulVec v) s t) ≤
        7 * energy v := by
  have hz := forced_axis_eigenvalue (A+B+C) V htop
  obtain ⟨v, hv, hk⟩ : ∃ v : Fin n → ℝ, v ≠ 0 ∧
      ((1 : Matrix (Fin n) (Fin n) ℝ) - V.transpose * V).mulVec v = 0 := by
    first | exact Matrix.exists_mulVec_eq_zero_iff.mpr hz | exact?
  let g := fun s t => energy (signed (A.mulVec v) (B.mulVec v) (C.mulVec v) (V.mulVec v) s t)
  have he : g 1 1 + g 1 (-1) + g (-1) 1 + g (-1) (-1) ≤ 28 * energy v := by
    dsimp only [g]
    rw [sign_sum, energy_of_kernel V v hk]
    linarith only [hA v, hB v, hC v]
  have h : g 1 1 ≤ 7 * energy v ∨ g 1 (-1) ≤ 7 * energy v ∨
      g (-1) 1 ≤ 7 * energy v ∨ g (-1) (-1) ≤ 7 * energy v := by
    by_contra! h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    linarith
  rcases h with h | h | h | h
  · exact ⟨v, 1, 1, hv, by norm_num, by norm_num, h⟩
  · exact ⟨v, 1, -1, hv, by norm_num, by norm_num, h⟩
  · exact ⟨v, -1, 1, hv, by norm_num, by norm_num, h⟩
  · exact ⟨v, -1, -1, hv, by norm_num, by norm_num, h⟩

end
end QuarticCurve
```
