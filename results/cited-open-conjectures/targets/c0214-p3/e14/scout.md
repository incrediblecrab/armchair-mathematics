**I know of no pre-paper counterexample for a legal skew shifted shape.** The seven-cell tree is a useful negative control, but it occurs as an induced subposet even in a full shifted staircase. For the staircase \((w,w-1,\ldots,1)\), reflection across the diagonal gives symmetric plane partitions, and the classical bounded symmetric-plane-partition product is
\[
\Omega(t)=\prod_{1\le i\le j\le w}\frac{t+i+j-2}{i+j-1}.
\]
Thus a legal shape containing the seed can have *every* coefficient nonnegative. The sign of the proposed smaller completions needs its own certificate.

1. **Three-minimum completions: use Stanley’s \(P\)-partition expansion as an independent slope test.** Naturally label the \(n\) cells in row-major order, and let \(e_d\) count linear extensions with \(d\) descents in their label sequence. Then
   \[
   \Omega(t)=\sum_d e_d\binom{t+n-1-d}{n},
   \qquad
   [t]\Omega(t)=\frac1n\sum_d\frac{(-1)^d e_d}{\binom{n-1}{d}}.
   \]
   The \(e_d\) can be accumulated over ideals by remembering the last cell added. This gives a certificate independent of the proper-chain vector. For the paired \(p=2,4\) comparison, compare the **rational slopes**, not their LCM-scaled numerators: widening adds \(2(b-a)\) cells, so the scaling factors can differ.

2. **Four free diagonal entries: Stembridge’s *Nonintersecting paths, pfaffians, and plane partitions* (1990) is the closest literature match I know.** The Ishikawa–Wakayama minor-summation formula gives the same four-free-source calculation algebraically: if \(H_{uj}=H_j(u)\) and \(A_{uv}=1\) for \(u<v\), extended skew-symmetrically, the free-source kernel is \(Q=H^{\mathsf T}AH\). For remaining columns \(a<b<c<d\), the crossing contribution is \(-Q_{ac}Q_{bd}\) **times the fixed-minor Laplace sign and determinant**. Two checks on the assembled result before interpolation are \(\Omega(1)=1\) and \(\Omega(2)=\#\{\nu:\mu\subseteq\nu\subseteq\lambda\}\). The same path technique also applies to the first family: it has **three** free diagonal rows, so the odd-source version with a dummy Pfaffian index is relevant.

3. **Self-dual intervals: incidence-algebra zeta powers give an integer half-value test.** For a nonempty \(n\)-cell interval with proper-chain counts \(C_j\), expanding \(Z^{1/2}=(I+(Z-I))^{1/2}\) gives
   \[
   2^{2n-1}\Omega(1/2)
   =\sum_{j=1}^{n}(-1)^{j-1}4^{n-j}\operatorname{Cat}_{j-1}C_j.
   \]
   A useful negative control for the proper-cut calculation comes directly from classical power sums. Put a bottom and a top around the disjoint union of seven singletons and a two-element chain. This poset is connected, nonpure and self-dual. Grouping maps by the number \(k\) of available values between the two endpoint labels, inclusive, gives
   \[
   \Omega(t)=\sum_{k=1}^{t}(t+1-k)k^7\binom{k+1}{2},
   \qquad \Omega(1/2)=-\frac7{8192}
   \]
   by Faulhaber’s formula. Its proper-cut sum must therefore be \(1+7/4096\). It is **not** a counterexample: its bottom has eight covers, whereas a skew shifted cell has at most two. It tests whether the calculation detects a genuine cut-sum excess without mistaking self-duality for positivity.

These controls do not settle any of the specified parameter sweeps; I have no negative certificate for a legal endpoint.
