import PriorityCoordination.Statement

/-!
# Projection lemmas and exact integer arithmetic

For any closed subspace `S` of a real inner product space with projection `P`:
`‖u‖² = ‖Pu‖² + ‖u − Pu‖²`, and `‖u − Pu‖² ≤ ‖u − w‖²` for `w ∈ S`. So an explicit gradient
`δφ` with `n‖u − δφ‖² < ‖u‖²` gives `ρ_pot > (n − 1)/n` (`rhoPot_gt_of_certificate`). If instead
`D·u − δψ` has zero divergence at every profile, then `δ(ψ/D)` is the projection and `ρ_pot` is an
explicit ratio of integers (`rhoPot_eq_of_potential`). In both, the norms are integer sums over
the edges, which `decide +kernel` evaluates for a given instance.
-/

namespace PriorityCoordination

open scoped InnerProductSpace RealInnerProductSpace

variable {N K : ℕ}

/-! ## Projection lemmas -/

section Hodge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : Submodule ℝ E) [S.HasOrthogonalProjection]

theorem norm_sq_eq_proj_add_resid (u : E) :
    ‖u‖ ^ 2 = ‖S.starProjection u‖ ^ 2 + ‖u - S.starProjection u‖ ^ 2 := by
  have h0 : ⟪S.starProjection u, u - S.starProjection u⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem u)
      (S.sub_starProjection_mem_orthogonal u)
  have h := norm_add_sq_real (S.starProjection u) (u - S.starProjection u)
  rw [add_sub_cancel, h0] at h
  rw [h]
  ring

theorem resid_le (u w : E) (hw : w ∈ S) :
    ‖u - S.starProjection u‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
  have hd : S.starProjection u - w ∈ S := S.sub_mem (S.starProjection_apply_mem u) hw
  have h0 : ⟪u - S.starProjection u, S.starProjection u - w⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hd (S.sub_starProjection_mem_orthogonal u)
  have hs : u - w = (u - S.starProjection u) + (S.starProjection u - w) := by abel
  rw [hs, norm_add_sq_real, h0]
  nlinarith [sq_nonneg ‖S.starProjection u - w‖]

theorem share_gt_of_resid (u w : E) (hw : w ∈ S) (n : ℝ) (hn : 0 < n)
    (h : n * ‖u - w‖ ^ 2 < ‖u‖ ^ 2) :
    (n - 1) / n < ‖S.starProjection u‖ ^ 2 /
      (‖S.starProjection u‖ ^ 2 + ‖u - S.starProjection u‖ ^ 2) := by
  have hpy := norm_sq_eq_proj_add_resid S u
  have hr := resid_le S u w hw
  have hpos : 0 < ‖S.starProjection u‖ ^ 2 + ‖u - S.starProjection u‖ ^ 2 := by
    rw [← hpy]; exact lt_of_le_of_lt (by positivity) h
  rw [div_lt_div_iff₀ hn hpos]
  nlinarith [mul_le_mul_of_nonneg_left hr hn.le]

theorem starProjection_eq_of_inner (u v : E) (hv : v ∈ S) (h : ∀ w ∈ S, ⟪u - v, w⟫_ℝ = 0) :
    S.starProjection u = v :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv h

end Hodge

/-! ## Integer arithmetic for integer payoffs -/

/-- The game flow of an integer-valued payoff-from-rank function, as integers. -/
def uz (o : Orientation N) (fz : Fin N → ℤ) (e : Edge N K) : ℤ :=
  fz (pos o e.agent e.dst) - fz (pos o e.agent e.src)

/-- The gradient of an integer-valued function on profiles, as integers. -/
def gz (φ : Profile N K → ℤ) (e : Edge N K) : ℤ := φ e.dst - φ e.src

theorem norm_sq_toLp_int (z : Edge N K → ℤ) :
    ‖(WithLp.toLp 2 fun e => (z e : ℝ) : Flow N K)‖ ^ 2 = ((∑ e, z e ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  rfl

theorem gameFlow_int (o : Orientation N) (fz : Fin N → ℤ) :
    (gameFlow o (fun r => (fz r : ℝ)) : Flow N K) = WithLp.toLp 2 fun e => (uz o fz e : ℝ) := by
  unfold gameFlow payoff uz
  congr 1
  funext e
  push_cast
  rfl

theorem grad_int (φ : Profile N K → ℤ) :
    grad (fun s => (φ s : ℝ)) = WithLp.toLp 2 fun e => (gz φ e : ℝ) := by
  show WithLp.toLp 2 _ = _
  congr 1
  funext e
  simp [gz]

/-- A certificate `n‖u − δφ‖² < ‖u‖²` in integers gives `ρ_pot > (n − 1)/n`. -/
theorem rhoPot_gt_of_certificate (o : Orientation N) (fz : Fin N → ℤ) (φ : Profile N K → ℤ)
    (n : ℕ) (hn : 0 < n)
    (h : (n : ℤ) * ∑ e : Edge N K, (uz o fz e - gz φ e) ^ 2 < ∑ e : Edge N K, uz o fz e ^ 2) :
    ((n : ℝ) - 1) / n < rhoPot K o (fun r => (fz r : ℝ)) := by
  have hw : grad (fun s => (φ s : ℝ)) ∈ gradients N K := LinearMap.mem_range_self _ _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine share_gt_of_resid (gradients N K) _ _ hw (n : ℝ) hn' ?_
  rw [gameFlow_int, grad_int, ← WithLp.toLp_sub]
  rw [show ((fun e : Edge N K => (uz o fz e : ℝ)) - fun e => (gz φ e : ℝ)) =
      fun e => ((uz o fz e - gz φ e : ℤ) : ℝ) by funext e; simp]
  rw [norm_sq_toLp_int, norm_sq_toLp_int]
  exact_mod_cast h

/-- If `D·u − δψ` has zero divergence at every profile, then `δ(ψ/D)` is the projection
of `u` onto `im δ`, and `ρ_pot = A/(A + B)` with `A = ‖δψ‖²` and `B = ‖D·u − δψ‖²`. -/
theorem rhoPot_eq_of_potential (o : Orientation N) (fz : Fin N → ℤ) (ψ : Profile N K → ℤ)
    (D : ℕ) (hD : 0 < D)
    (hdiv : ∀ s : Profile N K, ∑ e : Edge N K,
      ((D : ℤ) * uz o fz e - gz ψ e) * ((if e.dst = s then 1 else 0) - (if e.src = s then 1 else 0)) = 0) :
    rhoPot K o (fun r => (fz r : ℝ)) =
      ((∑ e : Edge N K, gz ψ e ^ 2 : ℤ) : ℝ) /
        ((∑ e : Edge N K, gz ψ e ^ 2 : ℤ) + (∑ e : Edge N K, ((D : ℤ) * uz o fz e - gz ψ e) ^ 2 : ℤ)) := by
  classical
  let r : Edge N K → ℤ := fun e => (D : ℤ) * uz o fz e - gz ψ e
  let inc : Edge N K → Profile N K → ℤ := fun e s =>
    (if e.dst = s then 1 else 0) - (if e.src = s then 1 else 0)

  have hdivR (s : Profile N K) :
      (∑ e : Edge N K, (r e : ℝ) * (inc e s : ℝ)) = 0 := by
    have hz : (∑ e : Edge N K, r e * inc e s) = 0 := hdiv s
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : ℝ)) hz

  have hinc (φ : Profile N K → ℝ) (e : Edge N K) :
      (∑ s : Profile N K, (inc e s : ℝ) * φ s) = φ e.dst - φ e.src := by
    calc
      _ = ∑ s : Profile N K,
          ((if e.dst = s then φ s else 0) - (if e.src = s then φ s else 0)) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hd : e.dst = s <;> by_cases hs : e.src = s <;> simp [inc, hd, hs]
      _ = _ := by simp [Finset.sum_sub_distrib]

  have hsum (φ : Profile N K → ℝ) :
      (∑ e : Edge N K, (r e : ℝ) * (φ e.dst - φ e.src)) = 0 := by
    calc
      _ = ∑ e : Edge N K, ∑ s : Profile N K,
          ((r e : ℝ) * (inc e s : ℝ)) * φ s := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← hinc φ e, Finset.mul_sum]
        simp only [mul_assoc]
      _ = ∑ s : Profile N K,
          (∑ e : Edge N K, (r e : ℝ) * (inc e s : ℝ)) * φ s := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = 0 := by simp [hdivR]

  let f : Fin N → ℝ := fun i => (fz i : ℝ)
  let u : Flow N K := gameFlow o f
  let g : Flow N K := WithLp.toLp 2 fun e => (gz ψ e : ℝ)
  let t : Flow N K := WithLp.toLp 2 fun e => (r e : ℝ)

  have hres : (D : ℝ) • u - g = t := by
    dsimp only [u, f, g, t]
    rw [gameFlow_int, ← WithLp.toLp_smul, ← WithLp.toLp_sub]
    congr 1
    funext e
    change (D : ℝ) * (uz o fz e : ℝ) - (gz ψ e : ℝ) = (r e : ℝ)
    simp [r]

  have horth (φ : Profile N K → ℝ) : ⟪t, grad φ⟫_ℝ = 0 := by
    have hpy : ‖t + grad φ‖ ^ 2 = ‖t‖ ^ 2 + ‖grad φ‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      change (∑ e : Edge N K, ((r e : ℝ) + (φ e.dst - φ e.src)) ^ 2) =
        (∑ e : Edge N K, (r e : ℝ) ^ 2) + ∑ e : Edge N K, (φ e.dst - φ e.src) ^ 2
      simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        hsum φ, mul_zero, add_zero]
    linarith only [hpy, norm_add_sq_real t (grad φ)]

  have hproj : (gradients N K).starProjection ((D : ℝ) • u) = g := by
    apply starProjection_eq_of_inner
    · exact ⟨fun s => (ψ s : ℝ), grad_int ψ⟩
    · rintro w ⟨φ, rfl⟩
      rw [hres]
      exact horth φ

  have hp : (D : ℝ) • potPart K o f = g := by
    simpa only [potPart, u, map_smul] using hproj
  have hh : (D : ℝ) • (u - potPart K o f) = t := by
    rw [smul_sub, hp, hres]

  have hscale (x : Flow N K) :
      ‖(D : ℝ) • x‖ ^ 2 = (D : ℝ) ^ 2 * ‖x‖ ^ 2 := by
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg D : 0 ≤ (D : ℝ)), mul_pow]

  have hA : (D : ℝ) ^ 2 * Epot K o f =
      ((∑ e : Edge N K, gz ψ e ^ 2 : ℤ) : ℝ) := by
    change (D : ℝ) ^ 2 * ‖potPart K o f‖ ^ 2 = _
    rw [← hscale (potPart K o f), hp]
    exact norm_sq_toLp_int (gz ψ)

  have hB : (D : ℝ) ^ 2 * Eharm K o f =
      ((∑ e : Edge N K, r e ^ 2 : ℤ) : ℝ) := by
    change (D : ℝ) ^ 2 * ‖u - potPart K o f‖ ^ 2 = _
    rw [← hscale (u - potPart K o f), hh]
    exact norm_sq_toLp_int r

  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hA' : Epot K o f = ((∑ e : Edge N K, gz ψ e ^ 2 : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hD'), mul_comm]
    exact hA
  have hB' : Eharm K o f =
      ((∑ e : Edge N K, ((D : ℤ) * uz o fz e - gz ψ e) ^ 2 : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hD'), mul_comm]
    exact hB
  show Epot K o f / (Epot K o f + Eharm K o f) = _
  rw [hA', hB', ← add_div, div_div_div_cancel_right₀ (pow_ne_zero 2 hD')]

end PriorityCoordination
