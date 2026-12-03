I have no verified counterexample. One part of the search can be narrowed exactly: **at \(d=-2\) and \(d=-1\), the second-row correction cannot turn a nonnegative surrogate minor negative.** Three classical constructions are useful here.

1. **Right shoulder — Gessel’s Bessel determinant (1990).** Write \(A_{n,j}=\#\{w\in S_n:\operatorname{LIS}(w)\le j\}\). Gessel’s identity gives an exact check on any candidate found by the Toda recurrence:
   \[
   \sum_{n\ge0} A_{n,j}\frac{x^{2n}}{(n!)^2}
   =\det[I_{r-s}(2x)]_{r,s=1}^{j}.
   \]
   Extracting the coefficient at the candidate \(n\) and differencing adjacent cumulative counts checks the three masses without reusing the recurrence. For the CRT search, a modulus product exceeding \(n!\) suffices **if the masses are reconstructed before forming the signed minor**. Baik–Deift–Johansson edge scaling gives a useful caution: the scaled coordinate here is \((q-\{2\sqrt n\})/n^{1/6}\), which tends to zero for fixed \(q\). A far-right limiting tail estimate does not settle this finite shoulder test.

2. **Left crossover — Robinson–Schensted and the Frame–Robinson–Thrall hook-length formula.** These give a direct mass certificate, with no subtraction of cumulative counts:
   \[
   P_{n,k}=\sum_{\substack{\lambda\vdash n\\\lambda_1=k}}
   \left(\frac{n!}{\prod_{c\in\lambda}h(c)}\right)^2.
   \]
   For diagnosing the proposed mechanism, put \(\rho_j=A_{n,j-1}/A_{n,j}\). Since \(P_{n,j}=A_{n,j}(1-\rho_j)\), the exact loss or gain of curvature is
   \[
   \frac{R_M}{R_A}=
   \frac{(1-\rho_k)^2}{(1-\rho_{k-1})(1-\rho_{k+1})}.
   \]
   A value below one means differencing reduced curvature; only \(R_M<1\) violates the conjecture. A cheap exact check that the table distinguishes masses from cumulatives is \(A_{n,2}=C_n\) but \(P_{n,2}=C_n-1\), where \(C_n\) is the Catalan number.

3. **Second-row onset — Jacobi–Trudi straightening and rectangles.** At \(n=2j+2\), the sole correction shape is \((j+1,j+1)\). Its hook-length dimension is \(C_{j+1}=\binom{2j+2}{j+1}/(j+2)\), so the first subtraction is exactly \(C_{j+1}^2\). For \(j=k-1,k,k+1\), the excesses \(n-2j-2\) are respectively \(d+2,d,d-2\). Thus at \(d=-2,-1\) only the **left neighbor** is reduced. Writing \(S_j=U_{n-j}\) and \(E=S_{k-1}-P_{n,k-1}\ge0\), the corrected minor is exactly
   \[
   (S_k^2-S_{k-1}S_{k+1})+E S_{k+1}.
   \]
   Here \(S_{k+1}=P_{n,k+1}\ge0\), so the correction can only increase the minor. **\(d=0\) is the first offset at which the proposed sign flip is possible**, because the center mass is then reduced too.

These are exact checks and a sign exclusion for two offsets, not a completed sweep or a decision on the conjecture.
