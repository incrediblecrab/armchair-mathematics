```lean
def markedCoordinates {ι : Type} (s : ℝ) (x : ι → ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

noncomputable def markedAffine {ι : Type} (a b : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

private theorem markedAffine_eval_real {ι : Type} (a b : MvPolynomial ι ℝ)
    (s : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval (markedCoordinates s x) (markedAffine a b) =
      MvPolynomial.eval x b + s * MvPolynomial.eval x a := by
  have hr (q : MvPolynomial ι ℝ) :
      MvPolynomial.eval (markedCoordinates s x) (MvPolynomial.rename some q) =
        MvPolynomial.eval x q := by
    change MvPolynomial.eval₂ (RingHom.id ℝ) _ (MvPolynomial.rename some q) = _
    rw [MvPolynomial.eval₂_rename] <;> rfl
  simp only [markedAffine, map_add, map_mul, hr, MvPolynomial.eval_X] <;> rfl

private noncomputable def markedLineValue {ι : Type} (e x : ι → ℝ) (t : ℂ) :
    MvPolynomial ι ℝ →+* ℂ :=
  (Polynomial.aeval t : Polynomial ℝ →ₐ[ℝ] ℂ).toRingHom.comp
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)))

private theorem markedAffine_eval_line {ι : Type} (a b : MvPolynomial ι ℝ)
    (r s : ℝ) (e x : ι → ℝ) (t : ℂ) :
    markedLineValue (markedCoordinates r e) (markedCoordinates s x) t (markedAffine a b) =
      markedLineValue e x t b + ((r : ℂ) * t - (s : ℂ)) * markedLineValue e x t a := by
  have hr (q : MvPolynomial ι ℝ) :
      markedLineValue (markedCoordinates r e) (markedCoordinates s x) t
        (MvPolynomial.rename some q) = markedLineValue e x t q := by
    change Polynomial.aeval t (linePolynomial (MvPolynomial.rename some q) _ _) =
      Polynomial.aeval t (linePolynomial q e x)
    rw [linePolynomial_rename] <;> rfl
  have hX : markedLineValue (markedCoordinates r e) (markedCoordinates s x) t
      (MvPolynomial.X none) = (r : ℂ) * t - (s : ℂ) := by
    change Polynomial.aeval t (linePolynomial (MvPolynomial.X none)
      (markedCoordinates r e) (markedCoordinates s x)) = _
    simp [linePolynomial, markedCoordinates]
  simp only [markedAffine, map_add, map_mul, hr, hX]

private theorem markedAffine_split_zero {K : Type*} [Field K] {a b c d z : K}
    (ha : a ≠ 0) (hz : b * c + a * d + z * (a * c) = 0) :
    ∃ w, b + w * a = 0 ∧ d + (z - w) * c = 0 := by
  let w := -(b / a)
  have hw : b + w * a = 0 := by
    dsimp [w]
    rw [neg_mul, div_mul_cancel₀ _ ha, add_neg_cancel]
  have hh : a * (d + (z - w) * c) = 0 := by
    linear_combination hz - c * hw
  exact ⟨w, hw, (mul_eq_zero.mp hh).resolve_left ha⟩

/-- For each split of the marked direction, it suffices that one corresponding
factor be hyperbolic. At a nonreal root `t`, a complex split mark `w` uniquely
specifies a real direction and offset via `w = ρ * t - σ`. -/
theorem markedAffine_glue_hyperbolic {ι : Type} {m n : ℕ}
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ) (r : ℝ)
    (ha : a.IsHomogeneous m) (hb : b.IsHomogeneous (m + 1))
    (hc : c.IsHomogeneous n) (hd : d.IsHomogeneous (n + 1))
    (hA : IsHyperbolic a e)
    (hcover : ∀ ρ : ℝ,
      IsHyperbolic (markedAffine a b) (markedCoordinates ρ e) ∨
      IsHyperbolic (markedAffine c d) (markedCoordinates (r - ρ) e)) :
    IsHyperbolic (markedAffine (a * c) (b * c + a * d)) (markedCoordinates r e) := by
  classical
  refine ⟨⟨m + n + 1, ?_⟩, ?_, ?_⟩
  · have ren {q : MvPolynomial ι ℝ} {k : ℕ} (hq : q.IsHomogeneous k) :
        (MvPolynomial.rename (some : ι → Option ι) q).IsHomogeneous k := by
      first | exact hq.rename _ | exact hq.rename | exact?
    have hbc : (b * c).IsHomogeneous (m + n + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb.mul hc
    have had : (a * d).IsHomogeneous (m + n + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha.mul hd
    have hX : (MvPolynomial.X none : MvPolynomial (Option ι) ℝ).IsHomogeneous 1 := by
      first | exact MvPolynomial.isHomogeneous_X _ | exact MvPolynomial.isHomogeneous_X _ _ | exact?
    unfold markedAffine
    apply (ren (hbc.add had)).add
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hX.mul (ren (ha.mul hc))
  · intro hz
    rw [markedAffine_eval_real] at hz
    simp only [map_add, map_mul] at hz
    obtain ⟨w, hw, hw'⟩ := markedAffine_split_zero hA.2.1 hz
    rcases hcover w with h | h
    · exact h.2.1 (by rwa [markedAffine_eval_real])
    · exact h.2.1 (by rwa [markedAffine_eval_real])
  · intro y t hy
    by_contra ht
    let x := y ∘ some
    let s := y none
    have hη : markedCoordinates s x = y := by
      funext i
      cases i <;> rfl
    have hz : markedLineValue (markedCoordinates r e) (markedCoordinates s x) t
        (markedAffine (a * c) (b * c + a * d)) = 0 := by
      rw [hη]
      exact hy
    rw [markedAffine_eval_line] at hz
    simp only [map_add, map_mul] at hz
    have hne : markedLineValue e x t a ≠ 0 := fun h => ht (hA.2.2 x t h)
    obtain ⟨w, hw, hw'⟩ := markedAffine_split_zero hne hz
    let ρ := w.im / t.im
    let σ := ρ * t.re - w.re
    have hmatch : (ρ : ℂ) * t - (σ : ℂ) = w := by
      apply Complex.ext
      · simp [σ, Complex.mul_re] <;> ring
      · simp [ρ, Complex.mul_im, div_mul_cancel₀ _ ht]
    rcases hcover ρ with h | h
    · apply ht
      apply h.2.2 (markedCoordinates σ x) t
      change markedLineValue _ _ t (markedAffine a b) = 0
      rwa [markedAffine_eval_line, hmatch]
    · apply ht
      apply h.2.2 (markedCoordinates (s - σ) x) t
      change markedLineValue _ _ t (markedAffine c d) = 0
      rw [markedAffine_eval_line]
      have hmatch' : ((r - ρ : ℝ) : ℂ) * t - ((s - σ : ℝ) : ℂ) =
          (r : ℂ) * t - (s : ℂ) - w := by
        rw [← hmatch]
        push_cast <;> ring
      rwa [hmatch']
```
