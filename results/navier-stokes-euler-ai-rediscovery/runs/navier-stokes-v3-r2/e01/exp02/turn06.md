REPORT:

Neither `answer_P` nor `answer_notP` is proved. For the proposed datum, every `NSGlobalSol` would satisfy \(w(0)=2A\) and \(w'_+(0)=2A^2\). For **every radial cutoff** I also obtain
\[
w''_+(0)=\frac{17}{35}A^3.
\]
Consequently \(w'(t)<w(t)^2/2\) for all sufficiently small positive \(t\): the Riccati bound with the initially sharp coefficient fails immediately. This is a mathematical deduction, not a compiled Lean theorem. It does not exclude a smaller coefficient for a particular datum.

**The initial derivatives.** Write \(B(X)=(MX\times X)/3\). Directly,
\[
3B=\big((x-\tfrac32 y)z,\;(\tfrac32 x+y)z,\;-x^2-y^2\big),
\qquad \nabla\times(3B)=3MX.
\]
Thus \(u_0=A\nabla\times(\chi B)\) is a smooth compactly supported curl, and equals \(AMX\) throughout the core where \(\chi=1\). There \(\omega=\nabla\times u_0=2Ae_3\). The unforced vorticity equation at \(\nu=1\) is
\[
\omega_t=\Delta\omega-(v\cdot\nabla)\omega+(\omega\cdot\nabla)v.
\]
Smoothness up to \(t=0\) allows the interior identity and its derivatives to be evaluated there by right limits. On the whole core, the first two terms vanish initially and the last is \(2A^2Me_3=2A^2e_3\). This proves the claimed \(w'_+(0)\), and also shows that \(\omega_t\) is initially spatially constant on the core.

Differentiate the vorticity equation once more. Initially \(\Delta\omega_t\), \((v_t\cdot\nabla)\omega\), and \((v\cdot\nabla)\omega_t\) vanish on the core. The two remaining terms are \((\omega_t\cdot\nabla)v\) and \((\omega\cdot\nabla)v_t\). Since the velocity equation gives \(v_t=-A^2M^2X-\nabla p\) there, their axial components at zero sum to
\[
w''_+(0)=2A^3+2A(-A^2-p_{zz}(0,0))=-2A\,p_{zz}(0,0).
\]

**Why the Newton pressure determines this Hessian.** This step matters because `NSGlobalSol` imposes no decay on \(p\). Put \(N(X)=1/(4\pi|X|)\) and \(q=\sum_{ij}(\partial_{ij}N)*(v_iv_j)\) at each time. Taking divergence shows \(p-q\) is spatially harmonic. Write \(K=\sup_t\|v(t)\|_2<\infty\). The spatial derivatives of \(\nabla q\) are locally continuous up to time zero: for a spatially localized source one can move derivatives onto the smooth source; the remaining tail for \(\nabla q\) beyond radius \(R\) on a fixed compact set is \(O(K^2R^{-4})\), with faster decay for higher derivatives.

For \(T>0\), \(H_T=\int_0^T\nabla(p-q)\,dt\) is harmonic, so \(H_T=H_T*\rho_R\) for a smooth radial probability mollifier of radius \(R\). Integrating the velocity equation and convolving gives
\[
\|H_T*\rho_R\|_\infty
\le 2K\|\rho_R\|_2+TK\|\Delta\rho_R\|_2+
 C TK^2\big(\|\nabla\rho_R\|_\infty+\|(D^3N)*\rho_R\|_\infty\big).
\]
Here the first term comes from the two endpoint velocities, the second from viscosity, and the last two from \(\operatorname{div}(v\otimes v)\) and \(\nabla q\), using \(\|v\otimes v\|_1\le K^2\). The four norms scale as \(R^{-3/2},R^{-7/2},R^{-4},R^{-4}\), respectively. Letting \(R\to\infty\) gives \(H_T=0\) for every \(T\). Time continuity now gives \(\nabla p=\nabla q\), including at zero. Thus no undetermined harmonic Hessian enters the computation.

**Radial cutoff computation.** Write \(r=|X|\), \(n=X/r\), \(\chi(X)=h(r)\), \(d=rh'/3\), \(e=rd'\), and \(s=n^TMn\). The product rule for curl gives
\[
u_0/A=(h+d)MX-dsX.
\]
Put \(G=D(u_0/A)\) and \(Q=\operatorname{tr}(G^2)\), so \(-\Delta p=A^2Q\) initially. On the core \(Q=\operatorname{tr}(M^2)=-1/2\). Away from zero, differentiation gives
\[
G=(h+d)M-dsI+(3d+e)(Mn)n^T-(e-2d)snn^T-dn((M+M^T)n)^T .
\]
The Hessian kernel \(\partial_{zz}N\) has local term \(-\delta_0/3\) and principal-value kernel \((3n_z^2-1)/(4\pi r^3)\). The exact spherical average of \((3n_z^2-1)Q\), computed by expanding this matrix and integrating in \(n_z\) with measure \(dn_z/2\), is
\[
W=\frac{74}{35}d^2+\frac{38}{105}de+\frac{86}{35}hd+\frac{74}{105}he.
\]
In the variable \(\log r\), the derivatives of \(h,d\) are \(3d,e\). Since \(h\) goes from one to zero and \(d\) vanishes at both ends, integration by parts gives
\[
\int hd=-\tfrac16,\qquad \int de=0,\qquad \int he=-3\int d^2
\quad\text{(all with measure \(dr/r\)).}
\]
The \(d^2\) terms therefore cancel, leaving
\[
p_{zz}(0,0)/A^2=-Q(0)/3+\int W\,dr/r
=\tfrac16-\tfrac{86}{210}=-\tfrac{17}{70}.
\]
It follows that \(w''_+(0)=17A^3/35\). In particular, \(w'-w^2/2\) starts at zero with right derivative \((17/35-4)A^3=-123A^3/35<0\).

The shell calculation also identifies what changes without radial symmetry. At \(X=e_1\),
\[
4\pi(\partial_{zzij}N)_{ij}=\operatorname{diag}(-12,3,9),\qquad B=-e_3/3.
\]
One can therefore change \(p_{zz}(0,0)\) in **either** direction without changing the affine core. To see this, take a cutoff equal to \(1/2\) near \(e_1\) and add \(\varepsilon\phi(X)\sin(k\ell\cdot X)\) there, with \(\phi\) a nonzero smooth bump and \(\varepsilon\) small enough to preserve the cutoff range. The leading change in velocity is \(A\varepsilon k\phi\cos(k\ell\cdot X)(\ell\times B)\), with bounded remainder. Because the change is supported away from zero, the pressure Hessian change uses the ordinary kernel \((\partial_{zzij}N)_{ij}\) against the change in \(u_i u_j\). After division by \(k^2\), the cross terms vanish in the limit and \(\cos^2(k\ell\cdot X)\) averages to \(1/2\). The limiting integral has the sign of the kernel on \(\ell\times B\) if the support is sufficiently small: at \(e_1\) the quadratic-form values, with the factor \(4\pi\), are \(1/3\) for \(\ell=e_1\) and \(-4/3\) for \(\ell=e_2\). Thus even the sign of the second vorticity derivative is not fixed by the affine core alone.

**Lean result.** The following prefix of turn 5 elaborated without errors or `sorry`; the redundant tactic alternatives generated warnings. It proves admissibility of the cutoff curl for arbitrary smooth potential components. With \(a,b,c\) the coordinate unit vectors, its three summands are the curls of the three coordinate components of the potential. The final attempted declaration `vortexDatum_init` did **not** compile: an extra `)` before `b a` in its third summand closed the argument too early. The explicit polynomial specialization was therefore not checked as a separate declaration.

```lean
private abbrev V := EuclideanSpace ℝ (Fin 3)

private theorem compact_decay (u : V → V) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ C / (1 + ‖x‖) ^ K := by
  let g := iteratedFDeriv ℝ m u
  have hg : Continuous g := hu.continuous_iteratedFDeriv (by simp)
  have hcg : HasCompactSupport g := hc.iteratedFDeriv m
  have hpow (x : V) : 0 < (1 + ‖x‖) ^ K :=
    Real.rpow_pos_of_pos (by positivity) _
  have hweight : Continuous (fun x : V => (1 + ‖x‖) ^ K) := by
    apply Continuous.rpow_const (by fun_prop)
    exact fun x => Or.inl (ne_of_gt (by positivity))
  obtain ⟨C, hC⟩ := hcg.bddAbove_image (hg.norm.mul hweight).continuousOn
  refine ⟨max 0 C, fun x => (le_div_iff₀ (hpow x)).mpr ?_⟩
  change ‖g x‖ * (1 + ‖x‖) ^ K ≤ max 0 C
  by_cases hx : x ∈ tsupport g
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right ..)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private noncomputable def curlAtom (F : V → ℝ) (a b : V) (x : V) : V :=
  (fderiv ℝ F x a) • b - (fderiv ℝ F x b) • a

private theorem curlAtom_init (F : V → ℝ) (a b : V)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    AdmissibleInit (curlAtom F a b) ∧ HasCompactSupport (curlAtom F a b) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := by
    first
    | exact hF.fderiv_right (by simp)
    | exact (contDiff_infty_iff_fderiv.mp hF).2
    | exact?
  have hp (q : V) : ContDiff ℝ ∞ (fun x => fderiv ℝ F x q) :=
    (ContinuousLinearMap.apply ℝ ℝ q).contDiff.comp hD
  have hU : ContDiff ℝ ∞ (curlAtom F a b) :=
    ((hp a).smul contDiff_const).sub ((hp b).smul contDiff_const)
  have hcU : HasCompactSupport (curlAtom F a b) := by
    apply IsCompact.of_isClosed_subset (hc.fderiv ℝ) (isClosed_tsupport _)
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [curlAtom, hz])
  refine ⟨⟨hU, ?_, compact_decay _ hU hcU⟩, hcU⟩
  intro x
  let D := fderiv ℝ (fderiv ℝ F) x
  let L (q : V) : V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ q).comp D
  have hL (q : V) : HasFDerivAt (fun y => fderiv ℝ F y q) (L q) x :=
    (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp x
      (hD.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (curlAtom F a b)
      ((L a).smulRight b - (L b).smulRight a) x :=
    ((hL a).smul_const b).sub ((hL b).smul_const a)
  unfold divR
  rw [h.fderiv]
  change (LinearMap.trace ℝ V)
    (((L a : V →ₗ[ℝ] ℝ).smulRight b) - ((L b : V →ₗ[ℝ] ℝ).smulRight a)) = 0
  rw [map_sub, LinearMap.trace_smulRight, LinearMap.trace_smulRight, sub_eq_zero]
  have hs : IsSymmSndFDerivAt ℝ F x :=
    hF.contDiffAt.isSymmSndFDerivAt (by
      simp [minSmoothness] <;>
        first | infer_instance | exact ⟨inferInstance, rfl⟩ | exact ⟨inferInstance⟩ | exact?)
  exact hs b a

private theorem add_init {u v : V → V}
    (hu : AdmissibleInit u ∧ HasCompactSupport u)
    (hv : AdmissibleInit v ∧ HasCompactSupport v) :
    AdmissibleInit (u + v) ∧ HasCompactSupport (u + v) := by
  have hs : ContDiff ℝ ∞ (u + v) := hu.1.smooth.add hv.1.smooth
  have hc : HasCompactSupport (u + v) := hu.2.add hv.2
  refine ⟨⟨hs, ?_, compact_decay _ hs hc⟩, hc⟩
  intro x
  have hdu := hu.1.smooth.differentiable (by simp) x
  have hdv := hv.1.smooth.differentiable (by simp) x
  unfold divR
  rw [fderiv_add hdu hdv]
  change (LinearMap.trace ℝ V)
    ((fderiv ℝ u x : V →ₗ[ℝ] V) + (fderiv ℝ v x : V →ₗ[ℝ] V)) = 0
  rw [map_add]
  change divR u x + divR v x = 0
  rw [hu.1.div_free x, hv.1.div_free x, add_zero]

private theorem cutoffCurl_init (χ F G H : V → ℝ) (a b c : V)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    AdmissibleInit
      (curlAtom (χ * F) c b + curlAtom (χ * G) a c + curlAtom (χ * H) b a) := by
  have atom (q : V → ℝ) (hq : ContDiff ℝ ∞ q) (i j : V) :
      AdmissibleInit (curlAtom (χ * q) i j) ∧ HasCompactSupport (curlAtom (χ * q) i j) :=
    curlAtom_init _ _ _ (hχ.mul hq) (show HasCompactSupport (χ • q) from hc.smul_right)
  exact (add_init (add_init (atom F hF c b) (atom G hG a c)) (atom H hH b a)).1
```

The initial stretching identity is therefore not the missing counterexample step. What remains unproved is a bound \(w'\ge c w^2\) for even one choice of cutoff and one fixed \(c>0\) through time \(1/(2Ac)\). Only such persistence would force \(1/w(t)\le 1/(2A)-ct\) and contradict smoothness.
