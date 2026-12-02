I don’t know a pre-paper result giving a certified shifted counterexample. The four-leaf star is a useful negative control, but it cannot itself occur: a skew shifted diagram is order-convex in the triangular grid, so a cell has at most two upper covers, one to its right and one below. Four **maximal cells** are possible; four **covers of the least cell** are not.

The most useful classical tool here is Stanley’s **labeled \(P\)-partition formula** (*Enumerative Combinatorics*, vol. 1). For a nonempty labeled poset \(R\) on \(n\) cells, let \(a_k\) count linear extensions whose label word has \(k\) descents. With a natural labeling this counts weak fillings by \([t]\), exactly the paper’s fillings after adding one to every entry. The formula and its linear coefficient are
\[
\Omega_R(t)=\sum_k a_k\binom{t+n-1-k}{n},
\qquad
[t]\Omega_R(t)=\frac1n\sum_k\frac{(-1)^k a_k}{\binom{n-1}{k}}.
\]

1. **Least-cell family.** One descent histogram tests both sides of the proposed sign reversal. Naturally label \(Q\), then give the new least cell \(x\) the smallest label. Every extension of \(P\) is uniquely \(x\) followed by an extension of \(Q\), with **no new descent**. Thus, if \(m=|Q|\), the contribution of descent class \(k\) to \(L_P\) is exactly \((m-k)/(m+1)\) times its contribution to \(L_Q\). The integer histogram \((a_k)\) is an independent certificate for both signs, directly comparable to the proposed strict-chain certificate.

2. **Two-column seam.** The same formula handles \(F_1,F_2,F_{12}\) without interpolation. Start with the disjoint pieces and, for each selected violation, insert an edge **from the lower partner to the upper partner**. Label each piece naturally, giving every lower-piece cell a larger label than every upper-piece cell. Stanley’s rule then makes the selected edges strict and leaves internal inequalities weak; the unselected seam imposes no condition. Compute each descent histogram by a DP on `(ideal, last cell)`, recording a descent when the next label is smaller. This gives the three signed linear terms separately. A natural labeling of the original weak shape gives an independent check of their inclusion–exclusion combination.

3. **Double dilations.** Stanley’s order-polynomial reciprocity gives the proposed roots, with \(h\) measured in **cells**, not edges. Writing \(D=m-h\), finite differences give the explicit certificate
\[
[t]\Omega_P(t)=\frac1h\sum_{j=1}^{D+1}(-1)^{j-1}\binom{D+1}{j}
\frac{\Omega_P(j)}{\binom{j+h-1}{h}}.
\]
Importantly, those same \(D+1\) values determine the **entire** quotient polynomial \(G\). If none of the 84 linear terms is negative, reconstructing \(G(t)\binom{t+h-1}{h}\) and checking its ordinary coefficients would test the full conjecture on those shapes with no further filling counts. Nonnegative linear terms alone exclude only a linear-term counterexample.

For an exact **positive control**, reflection across the diagonal identifies weak fillings of the full shifted staircase \((N,N-1,\ldots,1)\) with symmetric plane partitions in an \(N\times N\) square. The classical bounded symmetric-plane-partition product gives
\[
\Omega(t)=\prod_{1\le i\le j\le N}\frac{t+i+j-2}{i+j-1}.
\]
It checks the \(t-1\) convention and coefficient extraction at every tested width. Reflection also works for skew endpoints, but then one must count **transpose-fixed** fillings of the reflected skew shape, not all its fillings. Stembridge’s *Nonintersecting paths, pfaffians, and plane partitions* is relevant methodological prior art; I don’t know a product from it that settles these irregular skew families.
