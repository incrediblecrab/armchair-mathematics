REPORT:

Neither `answer_P` nor `answer_notP` was proved. The compression argument splits into two parts: **the proposed separation of two fixed vectors is sufficient, but it need not occur for a prescribed sequence of projections**. In fact, there is a unitary operator and an increasing exhaustion of ranks \(3^n\) for which the largest attainable \(\|Qa\|\), subject to \(\|Qb\|\le 1/m\) and \(n\ge m\), tends to zero for **every** fixed pair of unit vectors \(a,b\). This exhaustion is not a Krylov exhaustion. For genuine Krylov compressions, I obtained a positive result when all the Jordan blocks have a common center.

**The conditional implication.** The Lean proofs `compression_limit_invariant` (turn 2) and `finite_compression_adjoint_bounds` (turn 3) compiled. Choose \(n(m)\ge m\) and \(Q_m\) as in the proposed selection, and put \(A_m=T_{n(m)}^*\). Taking adjoints in \(Q_mT_{n(m)}Q_m=T_{n(m)}Q_m\) gives
\[
Q_mA_m=Q_mA_mQ_m,\qquad
\|Q_mA_mz\|\le\|T^*\|\,\|Q_mz\|.
\]
Also \(A_mz\to T^*z\): the error is bounded by
\(\|T^*\|\|E_{n(m)}z-z\|+\|(E_{n(m)}-I)T^*z\|\).

No weak operator subsequence is needed. Let \(D=\{z:Q_mz\to0\}\). It is linear, contains \(b\), and is \(T^*\)-invariant because
\[
\|Q_mT^*z\|\le\|T^*z-A_mz\|+\|T^*\|\,\|Q_mz\|.
\]
For \(z\in D\), the inequality \(\delta\le\|Q_ma\|\le\|a-z\|+\|Q_mz\|\) gives \(\delta\le\|a-z\|\). Thus the closed \(T^*\)-orbit span \(K\) of \(b\) excludes \(a\), while it contains \(b\ne0\). Its orthogonal complement is the required nontrivial closed \(T\)-invariant subspace.

**Exact Jordan-flag test.** `single_jordan_invariant_iff_cut` and `jordan_flag_largest_mass` compiled in turn 8. For a single Jordan block of dimension \(d\), take orthonormal coordinates adapted to its invariant flag. Put \(A_i=|a_i|^2\), \(B_i=|b_i|^2\), using the coordinates of the projected anchors. The exact largest attainable squared mass is
\[
\sum_{i<k_*} A_i,\qquad
k_*=\max\left\{k\le d:\sum_{i<k}B_i\le m^{-2}\right\}.
\]
Indeed, every invariant subspace is a flag member and the \(A\)-prefix sums are nondecreasing. This gives an optimum at each finite stage, not a uniform positive lower bound.

**An exhaustion on which the optimum vanishes.** The following assembly is a mathematical argument; the finite refinement identity, flag classification, periodic discrepancy estimate, and dense-core limit argument compiled separately in turns 5, 8, 4, and 6 respectively.

Take \(H=L^2(\mathbb Z_3)\) with Haar probability measure. Let \(H_N\) be the functions of the residue modulo \(N=3^n\), and let \(E_n\) project onto \(H_N\). These spaces increase densely, since the finite digit cylinders generate the measurable sets. Let \(w(x)\) be \(+1\) or \(-1\) according as the first ternary digit of \(x\), starting with the least significant, that is not \(2\) is \(0\) or \(1\). Assign either value on the null exceptional singleton. Then
\[
(Tf)(x)=w(x)f(x+1)
\]
is unitary: translation preserves Haar measure and \(|w|=1\).

On residue \(i<N-1\), the weight is already determined by \(i\). On residue \(N-1\), its conditional mean is zero, since the first higher digit different from \(2\) is equally likely to be \(0\) or \(1\). Thus the compression on \(H_N\) is a weighted backward Jordan block with all interior weights of modulus one and last row zero. Its invariant subspaces are exactly the coordinate prefixes. Write \(Q_{N,k}\) for the projection onto the prefix of length \(k\).

If \(y\in H_D\), with \(D=3^r\) and \(N\ge D\), its coordinates repeat with period \(D\). Consequently
\[
\left|\|Q_{N,k}y\|^2-\frac{k}{N}\|y\|^2\right|
\le \frac{D}{N}\|y\|^2
\quad(0\le k\le N).
\]
To see this, remove the complete periods from the prefix sum. Both the remaining sum and its proportional share of a full period lie between zero and the full-period sum. In particular, for unit \(a,b\in H_D\), **every** admissible cut satisfies
\[
\|Q_{N,k}a\|^2\le m^{-2}+2D/N.
\]
For general \(x\in H\), approximate it by \(y\in H_D\). Contractivity and the preceding estimate give, uniformly in \(k\),
\[
\left|\|Q_{N,k}x\|-\sqrt{k/N}\,\|x\|\right|
\le 2\|x-y\|+\sqrt{D/N}\,\|y\|.
\]
First fix \(y\) and let \(N\to\infty\), then let \(y\to x\). For any fixed unit \(b\), along any proposed selection \(\|Q_{N,k}b\|\to0\) therefore forces \(k/N\to0\). Applying the same estimate to any fixed unit \(a\) forces \(\|Q_{N,k}a\|\to0\). This rules out the selection, not just a particular attempted choice of anchors.

**What changes for Krylov compressions.** The periodic example cannot simply be relabeled as a Krylov example. Turn 13 compiled `jordan_periodic_lift_no_coarse_krylov_seed`: if the first \(d\) successive iterates of a coarse periodic seed stay in the period-\(d\) space and obey the refined block dynamics, comparison of the rows \(d-1\) and \(3d-1\) forces the first seed coordinate to vanish. Applying the same comparison to successive iterates and using the nonzero interior weights forces all but possibly the last seed coordinate to vanish. Periodicity of smaller period then forces that one to vanish too.

In the opposite direction, suppose \(u\) is cyclic, \(S=T-cI\), and \(E_N\) projects onto \(\operatorname{span}\{u,Su,\ldots,S^{N-1}u\}\). Suppose the centered compression is nilpotent of order at most \(N\) for **every** \(N\). Turn 10 compiled `krylov_compression_boundary`, `krylov_jordan_boundary_orthogonal`, `krylov_common_jordan_center_annihilator`, and `krylov_exact_flag_witness`. The key identity is
\[
(E_NSE_N)^N u=E_NS^Nu.
\]
It follows by iteration because \(E_N\) fixes all preceding iterates. Hence \(S^Nu\) is orthogonal to every preceding iterate. For \(N\ge2\),
\[
M_N=\operatorname{span}\{Su,\ldots,S^{N-1}u\}
\]
is invariant under the compression: each generator goes to the next, except the last, whose centered image is zero. It contains \(Su\) and is orthogonal to \(u\). Since \(u\) is cyclic in infinite dimension, \(Su\ne0\). Thus \(a=Su/\|Su\|\) and \(b=u/\|u\|\) attain **exactly** \(\|Q_Na\|=1\), \(\|Q_Nb\|=0\). The common-center hypothesis, not merely the existence of a finite flag, is doing work here.

**A restriction on any remaining selection.** If neither \(T\) nor \(T^*\) has eigenvectors, then along a successful selection both \(\dim\operatorname{ran}Q_m\) and its codimension **inside the compression space** must tend to infinity. The two arguments use the compiled fixed-degree lemmas of turns 12 and 16:

- If the ranks were bounded by \(r\) on a subsequence, Cayley–Hamilton on \(\operatorname{ran}Q_m\), together with \(Q_mA_m=Q_mA_mQ_m\), would give \(Q_mp_m(A_m)=0\) for monic degree-\(r\) polynomials with bounded roots (pad with zero roots if necessary). Pass to a subsequence on which the roots converge. For the limiting product \(p\), `compression_bounded_factor_range_gap` gives \(\|a-p(T^*)x\|\ge\delta\) for every \(x\). Some factor \(T^*-cI\) must have nondense range, since a finite composition of continuous dense-range maps has dense range. This gives an eigenvector of \(T\).
- If the relative codimensions were bounded by \(r\), then \(v_m=(E_{n(m)}-Q_m)b\to b\ne0\). Each \(v_m\) belongs to an \(A_m\)-invariant space of dimension at most \(r\). Normalize a coefficient vector for a linear relation among \(v_m,A_mv_m,\ldots,A_m^rv_m\). Compactness of the coefficient sphere and strong convergence of the fixed powers give a nonzero polynomial \(p\) with \(p(T^*)b=0\), as in `compression_approximate_bounded_defect_relation`. Factoring \(p\) shows that some shift of \(T^*\) is not injective.

Turn 14 also compiled the polynomial-divisor classification for cyclic finite compressions, and turn 17 compiled a sufficient norm-convergence test for moving evaluation functionals. Neither produces the needed divisors or convergence for arbitrary \(T\). The last hyperplane mass-loss block **did not compile**: turn 19 still had an unresolved scalar-field instance in the Cauchy–Schwarz step. I do not count that block as verified or any of the compilations as a separate axiom audit.

**Verdict.** Selection from an arbitrary prescribed exhaustion is a dead end without more structure. Selection with freedom to adapt the exhaustion remains exactly as hard in the following sense: given an invariant \(M\) already, exhaust \(M\) and \(M^\perp\) by finite orthonormal spans and take their direct sums. Then \(E_nM\) is invariant under \(E_nTE_n\), and fixed basis vectors from the two summands give masses \(1\) and \(0\). The missing implication is how to find such separation *without* knowing \(M\). I obtained neither a uniform estimate for unrestricted Krylov compressions nor a counterexample to \(P\).

The central reusable Lean proof is below; it uses only the supplied orbit library. The companion translating compression invariance into its hypotheses is the exact turn-3 block `finite_compression_adjoint_bounds`.

```lean
open Filter Topology

theorem compression_limit_invariant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (A Q : ℕ → H →L[ℂ] H) (a b : H) (hb : b ≠ 0)
    (C δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ z, Tendsto (fun n => A n z) atTop (𝓝 (T.adjoint z)))
    (hQ : ∀ n z, ‖Q n z‖ ≤ ‖z‖)
    (hstep : ∀ n z, ‖Q n (A n z)‖ ≤ C * ‖Q n z‖)
    (ha : ∀ n, δ ≤ ‖Q n a‖)
    (hsmall : Tendsto (fun n => Q n b) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun n => Q n z) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change Tendsto (fun n => Q n x) atTop (𝓝 0) at hx
        change Tendsto (fun n => Q n y) atTop (𝓝 0) at hy
        change Tendsto (fun n => Q n (x + y)) atTop (𝓝 0)
        simpa only [map_add, add_zero] using hx.add hy
      smul_mem' := by
        intro c x hx
        change Tendsto (fun n => Q n x) atTop (𝓝 0) at hx
        change Tendsto (fun n => Q n (c • x)) atTop (𝓝 0)
        simpa only [map_smul, smul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).smul hx }
  have hi (z : H) (hz : z ∈ D) : T.adjoint z ∈ D := by
    change Tendsto (fun n => Q n z) atTop (𝓝 0) at hz
    change Tendsto (fun n => Q n (T.adjoint z)) atTop (𝓝 0)
    have he : Tendsto (fun n => ‖T.adjoint z - A n z‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => T.adjoint z) atTop (𝓝 (T.adjoint z))).sub (hA z)).norm
    have hl : Tendsto (fun n => ‖T.adjoint z - A n z‖ + C * ‖Q n z‖)
        atTop (𝓝 0) := by
      simpa using he.add ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hz.norm)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) ?_ hl
    intro n
    calc
      ‖Q n (T.adjoint z)‖ = ‖Q n (T.adjoint z - A n z) + Q n (A n z)‖ := by
        rw [map_sub, sub_add_cancel]
      _ ≤ ‖Q n (T.adjoint z - A n z)‖ + ‖Q n (A n z)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hQ n (T.adjoint z - A n z)) (hstep n z)
  have hspan : orbitSpan T.adjoint b ≤ D := by
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    change ((T.adjoint : H → H)^[k]) b ∈ D
    induction k with
    | zero => exact hsmall
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hi _ ih
  have hgap (z : H) (hz : z ∈ D) : δ ≤ ‖a - z‖ := by
    change Tendsto (fun n => Q n z) atTop (𝓝 0) at hz
    have hl : Tendsto (fun n => ‖a - z‖ + ‖Q n z‖) atTop (𝓝 ‖a - z‖) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ‖a - z‖) atTop (𝓝 ‖a - z‖)).add hz.norm
    apply ge_of_tendsto hl
    apply Eventually.of_forall
    intro n
    calc
      δ ≤ ‖Q n a‖ := ha n
      _ = ‖Q n (a - z) + Q n z‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖Q n (a - z)‖ + ‖Q n z‖ := norm_add_le _ _
      _ ≤ ‖a - z‖ + ‖Q n z‖ := add_le_add (hQ n (a - z)) le_rfl
  let K := orbitClosure T.adjoint b
  have hproper : K ≠ ⊤ := by
    intro heq
    have hm : a ∈ K := by rw [heq]; trivial
    have hs : (orbitSpan T.adjoint b : Set H) ⊆ {z : H | δ ≤ ‖a - z‖} :=
      fun z hz => hgap z (hspan hz)
    have hc : IsClosed {z : H | δ ≤ ‖a - z‖} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖a - a‖ := closure_minimal hs hc hm
    exact hδ.not_ge (by simpa using hh)
  haveI : IsClosed (K : Set H) := orbitClosure_closed _ _
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨Kᗮ, K.isClosed_orthogonal,
    fun h => hproper (Submodule.orthogonal_eq_bot_iff.mp h), ?_, ?_⟩
  · intro h
    have hm : b ∈ K := iterate_mem_orbitClosure T.adjoint b 0
    rw [(K.orthogonal_eq_top_iff).mp h] at hm
    exact hb (by simpa using hm)
  · intro x hx
    apply (K.mem_orthogonal _).mpr
    intro z hz
    rw [← T.adjoint_inner_left]
    exact (K.mem_orthogonal _).mp hx _ (orbitClosure_invariant T.adjoint b hz)
```
