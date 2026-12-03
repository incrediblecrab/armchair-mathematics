REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The covering-resolvent implication compiled in Lean: if the primal and transpose local resolvents for fixed \(x,f\) cover \(\mathbb C\), with the primal solution tending to zero at infinity, then `orbitClosure T x ≤ LinearMap.ker f.toLinearMap`. For nonzero \(x,f\), this gives a nontrivial closed invariant subspace.

The line also gives **covering disks for an eigenvalue-free nonnormal operator with connected spectrum**, without assuming any invariant support subspaces. Both anchors can be constructed from the *same* basis coordinate. This example and the semicircle calculation below are mathematical arguments, not Lean-verified results.

### Exact disk test on the semicircle multiplier

Write \(A=[-2,-1]\), \(B=[1,2]\), and let \(T\) be multiplication by \(t\) on the semicircle \(L^2(\mu)\). Take \(x=\mathbf1_A\) and the complex-linear functional \(f(h)=\int_B h\,d\mu\). Both are nonzero. For \(c\notin A\), let \(v_n(t)=(t-c)^{-n}\) on \(A\), zero elsewhere. For \(c\notin B\), let \(g_n(h)=\int_B(t-c)^{-n}h(t)\,d\mu(t)\). Then
\[
 (T-cI)^n v_n=x,\qquad g_n\circ(T-cI)^n=f,
\]
and, by the pointwise bound and Cauchy–Schwarz respectively,
\[
 \|v_n\|\le\sqrt{\mu(A)}\,\operatorname{dist}(c,A)^{-n},
 \qquad
 \|g_n\|\le\sqrt{\mu(B)}\,\operatorname{dist}(c,B)^{-n}.
\]
At **every** center \(c\), at least one of the two distances is at least \(1\), since \(\operatorname{dist}(A,B)=2\). Thus even radius-one open disks suffice, with the anchors unchanged. Summing the geometric series gives \(F(z)=\mathbf1_A/(t-z)\) on \(\mathbb C\setminus A\) and \(G(z)h=\int_B h(t)/(t-z)\,d\mu(t)\) on \(\mathbb C\setminus B\), with the quotient in \(F\) taken as zero off \(A\). These satisfy the two resolvent equations, and \(\|F(z)\|\to0\) at infinity.

### A nonnormal construction from powers of the operator

Suppose \(T\) is invertible, has two distinct spectral points, and satisfies
\[
 \|T^k\|\le C(1+|k|)^m\qquad(k\in\mathbb Z)
\]
for a nonnegative integer \(m\). The Neumann series for \(T\) and \(T^{-1}\) put its spectrum on the unit circle. For a smooth scalar function \(a\) on the circle, define
\[
 \Phi(a)=\sum_{k\in\mathbb Z}\widehat a(k)T^k,\qquad \zeta(e^{it})=e^{it}.
\]
Integration by parts \(m+2\) times bounds each nonzero Fourier coefficient by \(\|a^{(m+2)}\|_\infty |k|^{-m-2}\), so the series converges absolutely in operator norm and \(\Phi\) is bounded in the \(C^{m+2}\) norm. Absolute convergence and Fourier convolution give \(\Phi(a b)=\Phi(a)\Phi(b)\); also \(\Phi(1)=I\) and \(\Phi(\zeta)=T\).

Choose smooth cutoffs \(a,b\) with disjoint closed supports \(A,B\), each equal to one near its respective spectral point. Then \(\Phi(a)\ne0\): otherwise, at that point \(\lambda\), the smooth function \(q=(1-a)/(\zeta-\lambda)\), extended by zero near \(\lambda\), would give \((T-\lambda I)\Phi(q)=\Phi(q)(T-\lambda I)=I\). Likewise \(\Phi(b)\ne0\). Choose \(u,\ell\) so that \(x=\Phi(a)u\ne0\) and \(f=\ell\circ\Phi(b)\ne0\); such an \(\ell\) exists because continuous linear functionals separate points.

The covering solutions are
\[
 F(z)=\Phi\!\left(\frac a{\zeta-z}\right)u\quad(z\notin A),\qquad
 G(z)=\ell\circ\Phi\!\left(\frac b{\zeta-z}\right)\quad(z\notin B).
\]
Quotients are extended by zero off the cutoff support. Multiplicativity gives both resolvent equations. On compact subsets off the support, the denominator is bounded away from zero on the support, including when taking angular derivatives through order \(m+2\). Thus the quotients are holomorphic in the \(C^{m+2}\) norm there, and applying \(\Phi\) preserves holomorphy. Also \(F(z)=(T-zI)^{-1}x\) for \(|z|>\|T\|\), so \(F\) decays at infinity.

This gives the requested **exact preimages**, not just analytic continuation. At \(c\notin A\), set \(v_n=\Phi(a/(\zeta-c)^n)u\). Multiplicativity gives \((T-cI)^nv_n=x\). For \(0<r<\operatorname{dist}(c,A)\), \(v_{n+1}\) is the \(n\)-th Taylor coefficient of \(F\) at \(c\), so
\[
 \|v_{n+1}\|\le r^{-n}\max_{|z-c|=r}\|F(z)\|.
\]
The same calculation with \(G\) gives the transpose preimages on disks off \(B\). Since \(A\cap B=\varnothing\), the domains cover. As an independent check, \(f(T^k x)=\ell\Phi(b\zeta^k a)u=0\) for every \(k\ge0\).

For a concrete example take \(H=\ell^2(\mathbb Z)\), \(\beta_j=(1+|j|)^{1/4}\), and
\[
 Te_j=\frac{\beta_{j+1}}{\beta_j}e_{j+1}.
\]
Telescoping gives \(T^ke_j=(\beta_{j+k}/\beta_j)e_{j+k}\) and \(\|T^k\|\le(1+|k|)^{1/4}\) for all integer \(k\). The incoming and outgoing weights at \(0\) have different magnitudes, so \(T\) is nonnormal. Diagonal rotations \(e_j\mapsto e^{ij\theta}e_j\) rotate \(T\) by a scalar; its nonempty spectrum is therefore the whole unit circle. Neither \(T\) nor \(T^*\) has eigenvalues: on the circle the coordinate recurrences force eigenvector magnitudes proportional to \(\beta_j\) or \(\beta_j^{-1}\), respectively, and neither sequence is square summable.

Choose nonnegative cutoffs around \(1\) and \(-1\), and use \(u=e_0\), \(\ell=e_0^*\). Then \(x_0=\widehat a(0)>0\) and \(f(e_0)=\widehat b(0)>0\). In particular the anchors do **not** have disjoint coordinate supports. The construction uses disjoint arcs in the scalar parameter and the power bound on \(T\), not a previously identified pair of subspaces in \(H\).

**Remaining obstruction:** nonsingleton spectrum alone does not provide the two-sided polynomial power bound used to construct \(\Phi\). I obtained neither a replacement that produces fixed anchors for arbitrary \(T\), nor a result for singleton spectrum. The disk criterion works in the example; the existence of covering disks in the general problem remains unproved.

### Lean results

The following proofs compiled in turns 2 and 5. The separate turn-7 attempt to formalize differentiability of the disk series did **not** compile: `zero_le _` was applied as a function at the radius-positivity step. No separate axiom audit was run.

```lean
theorem disk_preimages_coherent {E : Type} (A : E → E) (hA : Function.Injective A)
    (x : E) (v : ℕ → E) (hv : ∀ n : ℕ, (A^[n]) (v n) = x) :
    v 0 = x ∧ ∀ n : ℕ, A (v (n + 1)) = v n := by
  refine ⟨hv 0, fun n => (hA.iterate n) ?_⟩
  calc
    (A^[n]) (A (v (n + 1))) = (A^[n + 1]) (v (n + 1)) := by
      rw [Function.iterate_succ_apply]
    _ = x := hv (n + 1)
    _ = (A^[n]) (v n) := (hv n).symm

theorem disk_series_summable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (d : ℂ) (u : ℕ → E) (C b : ℝ) (hb : 0 ≤ b)
    (hd : ‖d‖ * b < 1) (hu : ∀ n, ‖u n‖ ≤ C * b ^ n) :
    Summable (fun n : ℕ => d ^ n • u n) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg d) hb) hd).mul_left C)
  intro n
  calc
    ‖d ^ n • u n‖ = ‖d‖ ^ n * ‖u n‖ := by rw [norm_smul, norm_pow]
    _ ≤ ‖d‖ ^ n * (C * b ^ n) :=
      mul_le_mul_of_nonneg_left (hu n) (pow_nonneg (norm_nonneg d) n)
    _ = C * (‖d‖ * b) ^ n := by rw [mul_pow]; ring

theorem disk_preimages_resolve {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (hA : Function.Injective A)
    (x : E) (v : ℕ → E) (hv : ∀ n : ℕ, ((A : E → E)^[n]) (v n) = x)
    (C b : ℝ) (hb : 0 ≤ b) (hn : ∀ n, ‖v n‖ ≤ C * b ^ n)
    (d : ℂ) (hd : ‖d‖ * b < 1) :
    let w := ∑' n : ℕ, d ^ n • v (n + 1)
    A w - d • w = x := by
  obtain ⟨hzero, hstep⟩ := disk_preimages_coherent A hA x v hv
  have hs := disk_series_summable d v C b hb hd hn
  have ht := disk_series_summable d (fun n => v (n + 1)) (C * b) b hb hd (fun n => by
    calc
      ‖v (n + 1)‖ ≤ C * b ^ (n + 1) := hn (n + 1)
      _ = C * b * b ^ n := by rw [pow_succ]; ring)
  let w := ∑' n : ℕ, d ^ n • v (n + 1)
  let B : E →L[ℂ] E := d • ContinuousLinearMap.id ℂ E
  have hscale : d • w = ∑' n : ℕ, d ^ (n + 1) • v (n + 1) := by
    calc
      d • w = B w := rfl
      _ = ∑' n : ℕ, B (d ^ n • v (n + 1)) := B.map_tsum ht
      _ = _ := by
        apply tsum_congr
        intro n
        change d • (d ^ n • v (n + 1)) = _
        rw [smul_smul, pow_succ']
  change A w - d • w = x
  apply sub_eq_iff_eq_add.mpr
  calc
    A w = ∑' n : ℕ, A (d ^ n • v (n + 1)) := A.map_tsum ht
    _ = ∑' n : ℕ, d ^ n • v n := by simp only [map_smul, hstep]
    _ = d ^ 0 • v 0 + ∑' n : ℕ, d ^ (n + 1) • v (n + 1) := hs.tsum_eq_zero_add
    _ = x + d • w := by rw [← hscale, hzero]; simp

theorem disk_scalar_overlap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (x u : H) (f g : H →L[ℂ] ℂ)
    (hu : A u = x) (hg : g.comp A = f) : f u = g x := by
  rw [← hg, ← hu]
  rfl

open Filter in
theorem orbitClosure_le_ker_of_covering_resolvents
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) (f : H →L[ℂ] ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ z, z ∈ U ∨ z ∈ V) (hfar : U ∈ cocompact ℂ)
    (F : ℂ → H) (G : ℂ → (H →L[ℂ] ℂ))
    (hF : ∀ z ∈ U, DifferentiableAt ℂ F z)
    (hG : ∀ z ∈ V, DifferentiableAt ℂ G z)
    (hsol : ∀ z ∈ U, T (F z) - z • F z = x)
    (hdual : ∀ z ∈ V, ∀ y : H, G z (T y - z • y) = f y)
    (hdec : Tendsto F (cocompact ℂ) (nhds 0)) :
    orbitClosure T x ≤ LinearMap.ker f.toLinearMap := by
  classical
  let s (z : ℂ) := if z ∈ U then f (F z) else G z x
  have hagree (z : ℂ) (hu : z ∈ U) (hv : z ∈ V) : f (F z) = G z x := by
    rw [← hdual z hv (F z), hsol z hu]
  have hs : Differentiable ℂ s := by
    intro z
    by_cases hz : z ∈ U
    · apply (f.differentiableAt.comp z (hF z hz)).congr_of_eventuallyEq
      filter_upwards [hU.eventually_mem hz] with w hw
      simp [s, hw]
    · have hv := (hcover z).resolve_left hz
      apply (((ContinuousLinearMap.apply ℂ ℂ x).differentiableAt).comp z
        (hG z hv)).congr_of_eventuallyEq
      filter_upwards [hV.eventually_mem hv] with w hw
      change s w = G w x
      by_cases hu : w ∈ U
      · simpa [s, hu] using hagree w hu hw
      · simp [s, hu]
  have decay (g : H →L[ℂ] ℂ) :
      Tendsto (fun z => g (F z)) (cocompact ℂ) (nhds 0) := by
    simpa only [Function.comp_def, map_zero] using
      (g.continuous.tendsto (0 : H)).comp hdec
  have hsdec : Tendsto s (cocompact ℂ) (nhds 0) := by
    apply (decay f).congr'
    filter_upwards [hfar] with z hz
    simp [s, hz]
  have hzero (z : ℂ) (hz : z ∈ U) : f (F z) = 0 := by
    simpa [s, hz] using hs.apply_eq_of_tendsto_cocompact z hsdec
  have hstep (g : H →L[ℂ] ℂ) (hg : ∀ z ∈ U, g (F z) = 0)
      (z : ℂ) (hz : z ∈ U) : (g.comp T) (F z) = g x := by
    calc
      (g.comp T) (F z) = g (T (F z) - z • F z) := by simp [hg z hz]
      _ = g x := congrArg g (hsol z hz)
  have anchor (g : H →L[ℂ] ℂ) (hg : ∀ z ∈ U, g (F z) = 0) : g x = 0 := by
    have heq : (fun z => (g.comp T) (F z)) =ᶠ[cocompact ℂ] (fun _ : ℂ => g x) := by
      filter_upwards [hfar] with z hz
      exact hstep g hg z hz
    exact tendsto_nhds_unique tendsto_const_nhds ((decay (g.comp T)).congr' heq)
  have moment (n : ℕ) (g : H →L[ℂ] ℂ) (hg : ∀ z ∈ U, g (F z) = 0) :
      g (((T : H → H)^[n]) x) = 0 := by
    induction n generalizing g with
    | zero => exact anchor g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih (g.comp T) (fun z hz => (hstep g hg z hz).trans (anchor g hg))
  exact orbitClosure_le_of_iterates_mem T x _ f.isClosed_ker (fun n => moment n f hzero)
```
