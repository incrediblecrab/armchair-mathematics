```lean
namespace QuarticCurve

noncomputable section

def axialH (s w : ℝ) : ℝ := 3*s^4 + w^4 - 4*s^3*w

def curve {R : Type*} [CommRing R] (k : R) : Fin 3 → R :=
  ![2*k, 1-2*k-2*k^2, (4*k+2*k^2-1)*(1+2*k^2)]

theorem curve_relation (k : ℝ) :
    (curve k 2)^2 = axialH (curve k 0) (curve k 1) := by
  simp [curve, axialH]
  <;> ring

theorem curve_positive {k : ℝ} (hk : 1 < k) : 0 ≤ curve k 2 := by
  change 0 ≤ (4*k+2*k^2-1)*(1+2*k^2)
  exact mul_nonneg (by nlinarith only [hk, sq_nonneg k]) (by positivity)

theorem eval_comp {α β : Type} (v : β → ℝ) (Y : α → MvPolynomial β ℝ)
    (D : MvPolynomial α ℝ) :
    MvPolynomial.eval v (MvPolynomial.eval₂Hom MvPolynomial.C Y D) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (Y i)) D := by
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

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
    congr 1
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
