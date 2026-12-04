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
    simp [axialMatrix, Matrix.one_apply, Matrix.mul_apply]
  rwa [hm] at hz

theorem sign_gap (A B C D E F G H I J : ℝ)
    (ha : A ≤ 0) (hb : B ≤ 0) (hc : C ≤ 0) (hd : D ≤ -1) :
    let q := fun x y z w : ℝ =>
      A*x^2+B*y^2+C*z^2+D*w^2+E*x*y+F*x*z+G*x*w+H*y*z+I*y*w+J*z*w
    q 1 1 1 1 ≤ -1 ∨ q 1 (-1) (-1) 1 ≤ -1 ∨
      q (-1) 1 (-1) 1 ≤ -1 ∨ q (-1) (-1) 1 1 ≤ -1 := by
  dsimp
  by_contra! h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  linarith

end
end QuarticCurve
```
