```lean
namespace LocalCurl3

open Filter

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev ST := X × ℝ
abbrev Mat := Fin 3 → Fin 3 → ℝ

noncomputable def axis (j : Fin 3) : X :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = j then (1 : ℝ) else 0)

noncomputable def jac (V : ST → X) (z : ST) : Mat :=
  fun i j => (fderiv ℝ V z (axis j, 0)) i

private def axialPart (A : Mat) : Fin 3 → ℝ :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

noncomputable def curl (V : ST → X) (z : ST) : X :=
  WithLp.toLp 2 (axialPart (jac V z))

private def sqEntry (A : Mat) (i j : Fin 3) : ℝ :=
  ∑ k : Fin 3, A i k * A k j

private theorem expandDerivative (D : ST →L[ℝ] X) (u : X) (i : Fin 3) :
    (D (u, 0)) i = ∑ j : Fin 3, (D (axis j, 0)) i * u j := by
  have h : (u, (0 : ℝ)) =
      u 0 • (axis 0, (0 : ℝ)) + u 1 • (axis 1, (0 : ℝ)) +
        u 2 • (axis 2, (0 : ℝ)) := by
    apply Prod.ext
    · ext j
      change u j = u 0 * (if j = 0 then 1 else 0) +
        u 1 * (if j = 1 then 1 else 0) + u 2 * (if j = 2 then 1 else 0)
      fin_cases j <;> norm_num
    · change (0 : ℝ) = u 0 * 0 + u 1 * 0 + u 2 * 0
      ring
  calc
    _ = (D (u 0 • (axis 0, (0 : ℝ)) + u 1 • (axis 1, (0 : ℝ)) +
        u 2 • (axis 2, (0 : ℝ)))) i := congrArg (fun z : ST => (D z) i) h
    _ = _ := by
      simp only [map_add, map_smul, Fin.sum_univ_three]
      change u 0 * (D (axis 0, 0)) i + u 1 * (D (axis 1, 0)) i +
        u 2 * (D (axis 2, 0)) i = _
      ring

private theorem diffJac {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z : E} (h : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) z := h.fderiv_right (by norm_num)
  exact h₁.differentiableAt (by norm_num)

/-- Material evolution of the actual spatial curl on a local branch.
The diagonal sum is the divergence term, so for trace-free spatial
Jacobian the only remaining term is stretching in the curl direction. -/
theorem material_curl_rate
    {V : ST → X} {p : X → ℝ} {x : ℝ → X} {t : ℝ}
    (hV : ContDiffAt ℝ 2 V (x t, t)) (hp : ContDiffAt ℝ 2 p (x t))
    (hmom : ∀ᶠ y in nhds (x t), ∀ i : Fin 3,
      (fderiv ℝ V (y, t) (V (y, t), 1)) i = -(fderiv ℝ p y (axis i)))
    (hx : HasDerivAt x (V (x t, t)) t) (i : Fin 3) :
    HasDerivAt (fun s => curl V (x s, s) i)
      ((fderiv ℝ V (x t, t) (curl V (x t, t), 0)) i -
        (∑ j : Fin 3, jac V (x t, t) j j) * curl V (x t, t) i) t := by
  let path : ℝ → ST := fun s => (x s, s)
  let z := path t
  let w : ST := (V z, 1)
  let D := fderiv ℝ V
  let H := fderiv ℝ D z
  let K := fderiv ℝ (fderiv ℝ p) (x t)
  let A (s : ℝ) := jac V (path s)
  have dV : HasFDerivAt V (D z) z := (hV.differentiableAt (by norm_num)).hasFDerivAt
  have dD : HasFDerivAt D H (path t) := (diffJac hV).hasFDerivAt
  have dP : HasFDerivAt (fderiv ℝ p) K (x t) := (diffJac hp).hasFDerivAt
  have dz : HasDerivAt path w t := hx.prodMk (hasDerivAt_id t)
  have coord {f : ℝ → X} {d : X} {s : ℝ} (hf : HasDerivAt f d s) (j : Fin 3) :
      HasDerivAt (fun r => f r j) (d j) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hf
  have dpath : HasDerivAt (D ∘ path) (H w) t := dD.comp_hasDerivAt t dz
  have raw (m n : Fin 3) :
      HasDerivAt (fun s => A s m n) ((H w (axis n, 0)) m) t := by
    have hc := dpath.clm_apply (hasDerivAt_const t ((axis n, (0 : ℝ)) : ST))
    have hj : HasDerivAt (fun s => D (path s) (axis n, 0)) (H w (axis n, 0)) t := by
      simpa only [map_zero, add_zero, zero_add, Function.comp_apply] using hc
    exact coord hj m
  have riccati (m n : Fin 3) :
      (H w (axis n, 0)) m = -(K (axis n) (axis m)) - sqEntry (A t) m n := by
    let l (s : ℝ) := x t + s • axis n
    let k (s : ℝ) : ST := (l s, t)
    have l₀ : l 0 = x t := by simp [l]
    have k₀ : k 0 = z := by simp [k, l₀, z, path]
    have dl : HasDerivAt l (axis n) 0 := by
      simpa [l] using (((hasDerivAt_id (0 : ℝ)).smul_const (axis n)).const_add (x t))
    have dk : HasDerivAt k (axis n, 0) 0 := dl.prodMk (hasDerivAt_const (0 : ℝ) t)
    have dD₀ : HasFDerivAt D H (k 0) := by rw [k₀]; exact dD
    have dV₀ : HasFDerivAt V (D z) (k 0) := by rw [k₀]; exact dV
    have dP₀ : HasFDerivAt (fderiv ℝ p) K (l 0) := by rw [l₀]; exact dP
    have hd : HasDerivAt (fun s => D (k s)) (H (axis n, 0)) 0 :=
      dD₀.comp_hasDerivAt 0 dk
    have hv : HasDerivAt (fun s => V (k s)) (D z (axis n, 0)) 0 :=
      dV₀.comp_hasDerivAt 0 dk
    have hw : HasDerivAt (fun s => (V (k s), (1 : ℝ))) (D z (axis n, 0), 0) 0 :=
      hv.prodMk (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    have acc : HasDerivAt (fun s => D (k s) (V (k s), 1))
        (D z (D z (axis n, 0), 0) + H (axis n, 0) w) 0 := by
      simpa only [k₀, w, add_comm] using hd.clm_apply hw
    let G : ℝ → (X →L[ℝ] ℝ) := fun s => fderiv ℝ p (l s)
    have dg : HasDerivAt G (K (axis n)) 0 := dP₀.comp_hasDerivAt 0 dl
    have rhs₀ : HasDerivAt (fun s => G s (axis m)) (K (axis n) (axis m)) 0 := by
      have h := dg.clm_apply (hasDerivAt_const (0 : ℝ) (axis m))
      simp only [map_zero, zero_add, add_zero] at h
      exact h
    have rhs : HasDerivAt (fun s => -(fderiv ℝ p (l s) (axis m)))
        (-(K (axis n) (axis m))) 0 := rhs₀.neg
    have htend : Tendsto l (nhds 0) (nhds (x t)) := by
      rw [← l₀]
      exact dl.continuousAt
    have heq : (fun s => (D (k s) (V (k s), 1)) m) =ᶠ[nhds 0]
        (fun s => -(fderiv ℝ p (l s) (axis m))) :=
      (htend.eventually hmom).mono (fun s hs => hs m)
    have he := (coord acc m).deriv.symm.trans (heq.deriv_eq.trans rhs.deriv)
    change (D z (D z (axis n, 0), 0)) m + (H (axis n, 0) w) m =
      -(K (axis n) (axis m)) at he
    have hsym : H (axis n, 0) w = H w (axis n, 0) :=
      hV.isSymmSndFDerivAt (by norm_num) _ _
    rw [hsym] at he
    have hs : (D z (D z (axis n, 0), 0)) m = sqEntry (A t) m n :=
      expandDerivative _ _ _
    linarith only [he, hs]
  have skew (m n : Fin 3) :
      HasDerivAt (fun s => A s m n - A s n m) (sqEntry (A t) n m - sqEntry (A t) m n) t := by
    have hsym : K (axis m) (axis n) = K (axis n) (axis m) :=
      hp.isSymmSndFDerivAt (by norm_num) _ _
    have he : sqEntry (A t) n m - sqEntry (A t) m n =
        (H w (axis n, 0)) m - (H w (axis m, 0)) n := by
      linarith only [riccati m n, riccati n m, hsym]
    rw [he]
    exact (raw m n).sub (raw n m)
  change HasDerivAt (fun s => axialPart (A s) i)
    ((D z (curl V z, 0)) i - (∑ j : Fin 3, A t j j) * axialPart (A t) i) t
  rw [expandDerivative (D z) (curl V z) i]
  change HasDerivAt (fun s => axialPart (A s) i)
    ((∑ j : Fin 3, A t i j * axialPart (A t) j) -
      (∑ j : Fin 3, A t j j) * axialPart (A t) i) t
  fin_cases i
  · convert skew 2 1 using 1 <;> first | rfl | (simp [axialPart, sqEntry, Fin.sum_univ_three] <;> ring)
  · convert skew 0 2 using 1 <;> first | rfl | (simp [axialPart, sqEntry, Fin.sum_univ_three] <;> ring)
  · convert skew 1 0 using 1 <;> first | rfl | (simp [axialPart, sqEntry, Fin.sum_univ_three] <;> ring)

end LocalCurl3
```
