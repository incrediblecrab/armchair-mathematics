REPORT:

Neither `answer_P` nor `answer_notP` was proved. The finite Gram resolvent does distinguish a genuine orbit gap from arbitrarily slow convergence **for a fixed probe** \(x\): with the proposed weights and regularization,
\[
2^{-n/2}F_n(x)\longrightarrow
\operatorname{dist}\!\left(e,\overline{\operatorname{span}}\{T^kx:k\ge0\}\right)^2.
\]
No contraction bound or convergence rate is needed.

The main checked Lean proof is `Problem.GramTest.finite_gram_limit` (turn 7). For arbitrary columns `v`, positive `eps n → 0`, synthesis map `synth v n`, and finite normal-equation solutions `a n`, its compiled conclusion is:
```lean
Filter.Tendsto
  (fun n => ‖e‖ ^ 2 - (inner ℂ (a n) (ContinuousLinearMap.adjoint (synth v n) e)).re)
  Filter.atTop (nhds (Metric.infDist e (Submodule.span ℂ (Set.range v) : Set H) ^ 2))
```

To see why this is the resolvent limit, write \(B_na=\sum_{k<n}a_kv_k\). The normal equation \((B_n^*B_n+\varepsilon_n I)a_n=B_n^*e\) has a unique solution: its coefficient operator is positive definite on a finite-dimensional space. Set \(z_n=(e-B_na_n)/\varepsilon_n\). The normal equation gives \(B_n^*z_n=a_n\), hence \((B_nB_n^*+\varepsilon_n I)z_n=e\). Completing the square gives the exact identity
\[
\varepsilon_n\Re\langle z_n,e\rangle
=\|e\|^2-\Re\langle a_n,B_n^*e\rangle
=\min_a\bigl(\|e-B_na\|^2+\varepsilon_n\|a\|^2\bigr).
\]
Every residual is at least the distance to the full span. Conversely, each finite combination \(y=\sum_k c_kv_k\) is available at every sufficiently large prefix, with unchanged coefficient norm. Thus the limsup of the minimum is at most \(\|e-y\|^2\). Taking the infimum over \(y\) proves the limit. Choosing \(v_k=2^{-(k+1)/2}T^kx\) gives \(B_nB_n^*=A_n\); the nonzero weights preserve the span (`gramOrbit_weighted`, turn 6).

For cyclic \(e\), `Problem.gramOrbit_gap_iff` (turn 6) proves that a nontrivial closed invariant subspace exists **iff some fixed unit \(x\) has positive gap**. Indeed, a positive gap makes the closed orbit span of \(x\) proper; it contains \(x\) and is invariant by continuity. Conversely, a proper closed invariant \(M\) cannot contain cyclic \(e\), so any unit \(x\in M\) has gap at least \(\operatorname{dist}(e,M)>0\).

**What remains unresolved is the fixed-probe quantifier.** `GramDirection.prefix_obstruction` (turn 8) gives a finite lower bound: if \(\|f\|=1\) and \(\|B_n^*f\|^2\le\varepsilon_n\), then \(\varepsilon_n F_n\ge|\langle f,e\rangle|^2/2\). `MovingGram.moving_probe_gap` (turn 9) shows that a positive lower bound along norm-convergent unit probes with prefix lengths tending to infinity yields a genuine gap at their limit. But for *every* \(T\) and unit \(e\), one can choose \(x_n\) orthogonal to \((T^*)^ke\) for \(k<n\) and to all previously chosen probes: these are only finitely many constraints. Then \(B_n^*e=0\), so \(2^{-n/2}F_n(x_n)=1\) exactly, while the orthonormal \(x_n\) have no norm-convergent subsequence. Thus even exact finite maximization cannot decide \(P\). The line gives a gap certificate, but neither a fixed witness for every operator nor an operator for which every fixed probe has zero gap.
