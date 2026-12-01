I know of no pre-May-2026 proof or certified counterexample. There is a useful narrowing of **H1**: for fixed ternary patches \(A,B\), two direction matchings with the same plane-size histogram must have the same dual Chow polynomial. So the counterexample search is still worth doing, but its proposed same-histogram fallback cannot succeed for two twists of the same patches.

### H1 — Modular gluing and catenary data

The construction is **Brylawski’s generalized parallel connection** along a modular flat (*Modular constructions for combinatorial geometries*, 1975). The full line at infinity is modular in each patch: every affine secant meets it in a represented point. The direction permutations need not be searched as 48 distinct matrices: \(\mathrm{PGL}_2(3)\cong S_4\) realizes all 24 permutations, and multiplying \(g\) by a scalar gives an isomorphic gluing.

The useful counting tool is **Derksen’s \(\mathcal G\)-invariant** (2009) and its equivalence with **catenary data**—maximal flat flags counted by their sequences of flat sizes—proved by **Bonin and Kung** (2018). Here is the deduction ruling out the fallback:

- A crossing plane pairs two parallel-class lines with occupancies \(i,j\in\{1,2,3\}\). It has \(1+i+j\) points. Its lines are the two patch lines of sizes \(i+1,j+1\) and the \(ij\) two-point cross joins. Thus the unordered pair \(\{i,j\}\) determines all its line incidences by size.
- Write \(C_{ij}\), \(i\le j\), for the crossing-plane counts. After removing the two fixed patch planes, the plane-size histogram determines every \(C_{ij}\) except for splitting \(C_{13}+C_{22}\). Let \(n_1(A)\) count affine lines meeting \(A\) once, over all four directions. Counting a singleton-occupancy line together with an opposite-patch point gives
  \[
  2C_{11}+2C_{12}+3C_{13}=|B|n_1(A)+|A|n_1(B).
  \]
  The right side is twist-independent, so it resolves precisely the missing split.
- In simple rank four, each line–plane incidence contributes one maximal flag per point of the line. Thus the recovered counts determine the catenary data of \(N\). They determine those of \(N^*\) as well: duality reverses and complements the rank sequences in \(\mathcal G\). Catenary data also determine rank-selected flag counts: within each interval of a partial flag, refine by repeatedly choosing a uniform element of the upper flat outside the current flat. Each refinement probability depends only on the flat sizes, and the probabilities sum to one per partial flag.

Consequently, for the supplied flag formula, **one representative per plane-size histogram per fixed patch pair suffices**. This does not exclude a non-real root for one of those representatives.

### H2 — Erections of a common truncation

The relevant construction is **Crapo’s erection theory** (*Erecting geometries*, 1970); **Knuth** (*Random matroids*, 1975) gives a constructive treatment. Regard the candidates as rank-six erections of \(T_5(N)\). Every independent five-set spans a unique rank-five \(N\)-flat \(F\). Its assigned hyperplane is the selected \(B\supseteq F\), if any, and otherwise \(F\) itself. The intersection condition makes that assignment unique. This is the useful distinction from circuit-hyperplane relaxation: the lower interval inside a merged hyperplane need not be uniform.

There is an exact local correction. Write \(f_S\) for the number of flat flags on ranks \(S\subseteq\{1,2,3,4\}\). Flags not using rank five are unchanged; for the others a single merger gives
\[
\Delta f_{S\cup\{5\}}(B)
=f_S(T_5(N|B))-
\sum_{\substack{F\subset B\\F\text{ a rank-five }N\text{-flat}}}f_S(N|F).
\]
The first term counts flags ending at the new hyperplane; the sum removes those ending at the old ones. Compatible corrections therefore add **before** conversion to gamma coefficients. For orbit enumeration, the baseline flat lattice of \(N\) is the explicit product \(\Pi_4\times L(U_{2,3})\times\mathcal B_4\): the graphic component is the partition lattice on four vertices.

For the all-packings exclusion, the certificate to retain is particularly short: a rational \(u<0\) and rational weights \(y_F\ge0\) on rank-five flats satisfying
\[
\sum_{F\subseteq B}y_F\ge\Delta_B(u)\quad\text{for every candidate }B,
\qquad G_0(u)+\sum_F y_F<0.
\]
Weak LP duality then gives \(G(u)<0\) for **every** compatible selection. With positive constant and quadratic coefficients, this puts one negative root on each side of \(u\); a degree drop is checked separately.

### H3 — Intermediate arrangements and Dowling lattices

These are exactly the **Orlik–Solomon intermediate arrangements** \(\mathcal A_r^k(m)\), treated in **Orlik and Terao**, *Arrangements of Hyperplanes* (1992). The fully marked endpoint has the cyclic-group **Dowling lattice** (Dowling, 1973). Its phase-labelled partition description extends to the intermediate cases with the singleton-zero restriction in the question.

The useful simplification is to recurse on the **arrangement restricted to the current flat**. With \(q\) surviving nonzero blocks it is again an intermediate arrangement. If the zero block is nonempty, all \(q\) coordinates are effectively marked, because each can be equated to a zero coordinate. If the zero block is empty, the only effectively unmarked coordinates are original unmarked singletons: a nonsingleton block can be forced to zero by imposing an inconsistent second phase relation, since \(m\ge2\).

Thus from a state with \(s\) coordinates, choose a zero set of size \(z\) and partition its complement into \(q\) blocks. For each such choice the multiplicity is exactly \(m^{s-z-q}\); a singleton zero set must be effectively marked. This gives flag counts using ordinary set partitions, without constructing cyclotomic matrices. The exponent is at most the rank jump \(s-q\), proving the proposed interpolation bound by telescoping. An independent check is the known **characteristic polynomial**, not the Chow polynomial:
\[
\chi(x)=\bigl(x-((r-1)m-r+k+1)\bigr)
        \prod_{i=0}^{r-2}\bigl(x-(im+1)\bigr).
\]

For an all-\(m\) conclusion, take the square-free part in \(t\) over \(\mathbb Q(m)\). Include **leading-coefficient zeros and specialization denominators**, not just discriminant zeros, among the exceptional parameters; include crossings at \(t=0\) if nonpositivity is not known independently. Exact Sturm counts on the remaining intervals and direct checks at exceptional integers then distinguish an all-parameter result from a finite scan.
