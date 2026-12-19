I know of **no pre-paper counterexample**. The computational and restricted-shape results of Bóna, Lackner, and Sagan favor Chen’s conjecture, but they do not settle these tests. From memory, I would use three classical checks:

1. **Left crossover — Gessel’s Bessel determinant.** For the cumulative count at size \(n\), Gessel’s identity gives
   \[
   S_j=(n!)^2[x^{2n}]\det\!\bigl(I_{a-b}(2x)\bigr)_{a,b=1}^{j}.
   \]
   Direct truncated determinant evaluation gives a check on the Toda implementation that does not use its recurrence. For CRT, reconstruct the **integer counts** \(S_j\), each bounded by \(n!\), before differencing or comparing ratios. The Baik–Deift–Johansson edge limit is not a sign test here: the proposed displacement is of order \(n^{1/4}\), larger than the usual \(n^{1/6}\) fluctuation scale.

2. **Marked subsequences — Pinsky’s second-moment overlap method.** If \(X_k(w)\) counts increasing \(k\)-subsequences, pairs of marked subsequences can be classified by their common entries and by how their private entries interleave between successive common entries. This measures the clustering behind the hypothesis: Cauchy–Schwarz gives \(T_k\ge E_k^2/\sum_w X_k(w)^2\). It is a diagnostic, not a certificate. An exact benchmark for the scan follows directly from \(E_k=n!\binom nk/k!\):
   \[
   R_k(E)=\frac{(k+1)^2(n-k+1)}{k^2(n-k)}.
   \]
   Thus \(R_k(M)>R_k(H)\) says only that the LIS masses have *less* curvature than this benchmark, not that they fail log-concavity.

3. **Forced endpoints — Robinson–Schensted and the Frame–Robinson–Thrall hook-length formula.** This gives an independent exact check on the finite coefficient sum throughout the third band. Write \(t=s-a\). Enumerate only partitions \(\mu\vdash t\) with \(\mu_1\le a\); then
   \[
   P_{s,a}=\sum_\mu \bigl(f^{(a,\mu)}\bigr)^2,\qquad
   f^{(a,\mu)}
   =\binom{s}{t}f^\mu
     \prod_{c=1}^{a}\frac{a-c+1}{a-c+1+\mu'_c}.
   \]
   The width restriction matters at \(s=2a+1\): the tail \((a+1)\) is not admissible. Computing the three neighboring masses this way checks the unrestricted gap directly, independently of both the endpoint decomposition and formula (3.15).

The **third test** has the clearest independent certificate route: the same hook-length enumeration can check both the proposed mixing mechanism and the final integer gap. I have no evaluated negative gap for any of the three bands.
