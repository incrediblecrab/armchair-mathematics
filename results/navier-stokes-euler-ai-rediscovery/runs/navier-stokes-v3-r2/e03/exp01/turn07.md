```lean
private theorem material_velocity_deriv {v : V → ℝ → V} {q : ℝ → V} {s : ℝ}
    (hv : DifferentiableAt ℝ (↿v) (q s, s))
    (hq : HasDerivAt q (v (q s) s) s) :
    HasDerivAt (fun t => v (q t) t)
      (deriv (v (q s) ·) s + fderiv ℝ (v · s) (q s) (v (q s) s)) s := by
  let L := fderiv ℝ (↿v) (q s, s)
  have hL : HasFDerivAt (↿v) L (q s, s) := hv.hasFDerivAt
  have ht : HasDerivAt (v (q s) ·) (L (0, 1)) s :=
    hL.comp_hasDerivAt s ((hasDerivAt_const s (q s)).prodMk (hasDerivAt_id s))
  let I := (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] ℝ)
  have hi : HasFDerivAt (fun x : V => (x, s)) I (q s) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const ..)
  have hx : HasFDerivAt (v · s) (L.comp I) (q s) := hL.comp (q s) hi
  have hpath : HasDerivAt (fun t => v (q t) t) (L (v (q s) s, 1)) s :=
    hL.comp_hasDerivAt s (hq.prodMk (hasDerivAt_id s))
  rw [ht.deriv, hx.fderiv]
  change HasDerivAt _ (L (0, 1) + L (v (q s) s, 0)) s
  rw [← map_add]
  simpa using hpath

private theorem unforced_path_deriv {v : V → ℝ → V} {p : V → ℝ → ℝ}
    {q : ℝ → V} {s : ℝ} (hs : 0 < s)
    (hv : DifferentiableAt ℝ (↿v) (q s, s))
    (hq : HasDerivAt q (v (q s) s) s)
    (heq : derivWithin (v (q s) ·) (Ici 0) s + fderiv ℝ (v · s) (q s) (v (q s) s) =
      Δ (v · s) (q s) - gradient (p · s) (q s)) :
    HasDerivAt (fun t => v (q t) t) (Δ (v · s) (q s) - gradient (p · s) (q s)) s := by
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs)] at heq
  rw [← heq]
  exact material_velocity_deriv hv hq

private theorem solution_path_deriv {u₀ : V → V} {v : V → ℝ → V} {p : V → ℝ → ℝ}
    (h : NSGlobalSol 1 u₀ (fun _ _ => 0) v p) {q : ℝ → V} {s : ℝ} (hs : 0 < s)
    (hq : HasDerivAt q (v (q s) s) s) :
    HasDerivAt (fun t => v (q t) t) (Δ (v · s) (q s) - gradient (p · s) (q s)) s := by
  have hn : univ ×ˢ Ici (0 : ℝ) ∈ nhds (q s, s) :=
    prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs)
  apply unforced_path_deriv hs ((h.velocity_smooth.contDiffAt hn).differentiableAt (by simp)) hq
  simpa using h.equation (q s) s hs.le

private theorem gradient_loop_integral {q Q : ℝ → V} {p : V → ℝ}
    (hq : ContDiff ℝ ∞ q) (hQ : ∀ u, HasDerivAt q (Q u) u)
    (hp : ContDiff ℝ ∞ p) (hcut : q 1 = q 0) :
    IntervalIntegrable (fun u => inner ℝ (gradient p (q u)) (Q u)) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, inner ℝ (gradient p (q u)) (Q u)) = 0 := by
  let F := fun u => p (q u)
  let D := fun u => inner ℝ (gradient p (q u)) (Q u)
  have hd (u : ℝ) : HasDerivAt F (D u) u :=
    (hp.differentiable (by simp) _).hasGradientAt.hasFDerivAt.comp_hasDerivAt u (hQ u)
  have hF : ContDiff ℝ ∞ F := hp.comp hq
  have hdf : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hD : Continuous D := by
    rw [show D = deriv F from funext (fun u => (hd u).deriv.symm)]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hdf.continuous
  refine ⟨hD.intervalIntegrable .., ?_⟩
  change (∫ u in (0:ℝ)..1, D u) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hD.intervalIntegrable ..)]
  simp [F, hcut]
```
