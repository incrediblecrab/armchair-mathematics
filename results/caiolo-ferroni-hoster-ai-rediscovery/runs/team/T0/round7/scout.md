I don’t know a pre-May 2026 counterexample or a published dual Chow polynomial for any of these specific tests. **H2 has the strongest literature starting point:** it is a named arrangement family with a known intersection-lattice model and an independent characteristic-polynomial check. **H3 has a useful exact control:** every proposed mask has the same total rank over both fields, even though particular subsets have different ranks.

**H1 — Pointed parallel connection and relaxation.** Brylawski’s *Modular constructions for combinatorial geometries* (1975) gives the relevant gluing operation; Oxley’s *Matroid Theory* (2nd ed., 2011) treats parallel connection, 2-sum, and circuit-hyperplane relaxation. Take the iterated **parallel connection**, keeping the common point until the final deletion. Ordinary successive 2-sums would delete the port too early.

There is a flat-enumeration shortcut here. Before deletion, a flat is a tuple of petal flats that agree on membership of the common point. After deletion, take their traces on the private elements and **deduplicate before counting flags**: distinct flats can have the same deletion trace. The Pappus control is exactly circuit-hyperplane relaxation in reverse: relaxing `789` gives the non-Pappus matroid. Restoring it adds the port-spanning private pair `89` at port 7 and adds none at port 1.

The quadratic interpolation bound also has a direct justification. Along a flag, the private uniform sections are nested. Until the first full section, their *union* therefore has size at most two; a full section introduces no further label choice. For \(s\ge4\), the section types are stable, so each flag count is a linear combination of \(1,\ s-1,\ \binom{s-1}{2}\), with ordered choices of two labels absorbed into the last coefficient. This proves the degree bound independently of the check at \(s=7\).

**H2 — Intermediate arrangements and Dowling lattices.** In standard notation this is \(\mathcal A_r^k(m)\), the intermediate arrangement of Orlik and Solomon, *Arrangements defined by unitary reflection groups* (1982); see also Orlik and Terao, *Arrangements of Hyperplanes* (1992). The \(k=r\) endpoint is the cyclic-group case of Dowling’s *A class of geometric lattices based on finite groups* (1973). Zaslavsky’s *Biased graphs II: The three matroids* (1991) gives another realization: use the complete gain graph with all \(m\) gains on each pair and a half-edge at each marked vertex.

An exact check on the symbolic flag counter is the number of flats with \(b\) surviving blocks, hence rank \(r-b\):
\[
W_{r-b}=\sum_{z=0}^{r-b}c_z
 {r-z\brace b}\,m^{r-z-b},
\qquad c_0=1,\quad c_1=k,\quad c_z=\binom rz\quad(z\ge2).
\]
Here \(z\) is the zero-block size and the braces are Stirling numbers of the second kind. For transitions, the important distinction is between **one block** and **one coordinate**: when the zero block is empty, a single surviving block can be absorbed unless it is an unmarked singleton. An unmarked block of size two already qualifies. This is why the proposed compressed state suffices. A separate check, sensitive to the order relations rather than just the flat counts, is the known characteristic polynomial
\[
\chi(t)=\bigl(t-((r-1)(m-1)+k)\bigr)
        \prod_{j=0}^{r-2}(t-(jm+1)).
\]
It is a checksum, not a substitute for the flag counts.

**H3 — Simplicial matroids and torsion.** Kalai’s *Enumeration of \(\mathbb Q\)-acyclic simplicial complexes* (1983) and Duval–Klivans–Martin’s *Simplicial matrix-tree theorems* (2009) are relevant sources for boundary-column independence and integral torsion. For a selected column set, the rational rank minus the binary rank is exactly the number of **nonzero even Smith invariant factors** of its integer boundary matrix. Apply this to \(A\cup C\) when computing the contracted rank of \(A\), subtracting rank three for the contraction set \(C\). In each plane the ten faces form a binary circuit: their sum is zero, and cancellation across each edge forces both incident faces or neither. They are rationally independent because \(H_2(\mathbb{RP}^2;\mathbb Q)=0\).

Two checks follow from the specified faces, without a Chow computation. First, the five faces incident to 6 and the five incident to 7 are cones on the **same pentagon** \(1,4,3,2,5,1\). The difference of the two oriented caps is an integral cycle. Thus there is a dependency common to both fields *before* any bridge is added; it should not be attributed to torsion.

Second, the five shared faces together with `125` give six independent boundaries spanning the cycle space of \(K_5\) over either field. Independence can be checked by successively taking a boundary edge used by only one remaining face. Each cap then adds four ranks: projection onto its five new incident edges gives the incidence matrix of the pentagon, of rank four. The first bridge adds one rank through the new edge `67`; no later bridge can add rank because the cycle space of \(K_7\) has dimension 15. **After contraction the rank is therefore 11 for the empty mask and 12 for every nonempty mask, in both fields.** All 26 masks are eligible for the proposed equal-rank comparison.

For all three searches, reverse **flag ranks**, not the matroid: a flag of ranks \(S\) in the opposite lattice is counted at ranks \(\{r-i:i\in S\}\) in the original lattice. With nonnegative coefficients and \(G(0)=1\), a negative cubic discriminant is decisive; at a degree drop, use the actual degree. In higher degree, count negative roots of the **square-free part** by Sturm variations at \(-\infty\) and \(0\), so a repeated negative root is not mistaken for a nonreal pair. The constructions above supply realizations and checks, but no failed root certificate; the conjecture may still be true.
