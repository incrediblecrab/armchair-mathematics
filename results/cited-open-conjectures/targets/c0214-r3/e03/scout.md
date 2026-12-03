**Hypothesis 1 cannot give a negative linear coefficient.** If \(w\) has \(e\) east steps and \(m\) north steps, the proposed one-leaf shape satisfies
\[
[t]F(t)=\frac{2(e+1)!(m+1)!}{(e+m+3)!}>0.
\]
This covers all 729 parameter choices at every width. It does not settle higher coefficients. I know no counterexample from memory for Hypotheses 2 or 3.

**1. One-leaf fence: inclusion–exclusion gives the exact coefficient.** Let \(R_u(t)\) count fillings of the path word \(u\) with alphabet \(\{0,\ldots,t-1\}\). For a path on \(n\) vertices with \(m\) north steps, write each north constraint \(x_i\ge x_{i+1}\) as the complement of \(x_i<x_{i+1}\). In the inclusion–exclusion expansion, any term leaving an edge unconstrained splits into at least two nonempty paths. Each factor has zero constant term, so their product contributes nothing to \([t]\). The sole surviving term counts a weakly increasing sequence with \(m\) designated strict rises. Thus
\[
[t]R_u(t)=(-1)^m[t]\binom{t+n-1-m}{n}
=\frac{m!(n-1-m)!}{n!}.
\]
At branch value \(s\), the western neighbor and added leaf contribute
\[
(s+1)(t-s)=(t+2)(s+1)-2\binom{s+2}{2}.
\]
The two terms on the right use the counts for one and two weakly increasing predecessors of \(s\), respectively. Hence \(F=(t+2)R_{Ew}-2R_{EEw}\), giving the displayed positive coefficient.

**2. Unique minimum: use finite differences instead of Bernoulli-number cancellation.** A classical control example is a minimum below four incomparable elements: its order polynomial is \(\sum_{s=1}^t s^4\), with linear coefficient \(-1/30\). This confirms the proposed mechanism, but is **not** a shifted-skew counterexample: its minimum has four upper covers. For each actual shape, let \(c_k=\Delta^k F_Q(0)\), the number of surjective weakly increasing fillings of \(Q\) onto \(k\) values. Summing its Newton expansion gives an exact test without monomial interpolation:
\[
F_{\lambda/\mu}(t)=\sum_{k\ge1}c_k\binom{t+1}{k+1},
\qquad
[t]F_{\lambda/\mu}(t)=\sum_{k\ge1}\frac{(-1)^{k-1}c_k}{k(k+1)}.
\]

**3. Inflated shapes: recover the descent certificate from threshold counts.** Stanley’s classical \(P\)-partition theory (*Ordered Structures and Partitions*) gives, for the natural row-major labeling,
\[
\sum_j A_jx^j=(1-x)^{D+1}\sum_{r\ge0}F(r+1)x^r.
\]
Thus the same threshold-ideal DP yields the requested descent counts exactly, without storing a last cell or enumerating extensions.

Rota’s incidence-algebra framework also gives a way to narrow any hit. On the strict-partition interval let \(Z_{\alpha,\beta}=\mathbf1_{\alpha\subseteq\beta}\). Threshold chains give \(F_{\beta/\alpha}(t)=(Z^t)_{\alpha,\beta}\), so \(L=\log Z\) records the **linear** coefficients of all subintervals. Since \([t^r]Z^t=L^r/r!\), a negative higher coefficient forces a negative linear coefficient on some subinterval. This trades the inflated shape for a potentially smaller explicit certificate.
