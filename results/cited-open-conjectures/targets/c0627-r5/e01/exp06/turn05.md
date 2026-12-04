REPORT:

**Neither proposed family can yield a counterexample.** Every admissible reflected-tetrahedron sequence contains a \(5q\)-term zero sum, for every dyadic \(q\ge8\) and every allowed \(M\). Every admissible two-cube sequence contains a \(4q\)-term zero sum, for every triadic \(q\ge9\). For the cubes, **exactly \(2q\) terms from each layer always suffice**.

**Tetrahedra.** At modulus \(4\), I tested all 27,456 labelled capacity profiles of total 29 with capacities at most 3. Write \(A_i,B_j,C_h\) for the attainable payload sets on the standard tetrahedron at lengths \(4i,4j,4h\), before reflection or application of \(M\). The exact test was whether
\[
\bigcup_{i+j=5-h}(A_i-B_j)\quad\text{intersects}\quad -MC_h
\]
for some \(h\in\{1,2,3\}\). Of 556 symmetry representatives, 515 were certified for every invertible \(M\) by cardinality within additive-order classes. For the remaining 41, exhaustive matrix-column search found **zero** invertible matrices avoiding all three joins. This covers determinant-one matrices in particular.

**Cubes.** At modulus \(9\), I computed the exact 18-term payload sets for all 2,132,496 labelled single-layer profiles of total 29 with capacities at most 8. For each profile \(c\), the table included precisely the residues \(\sum_v n_vv\bmod9\) with \(0\le n_v\le c_v\) and \(\sum_v n_v=18\). Testing 47,171 symmetry representatives in all 192 distinct relative orientations gave **zero disjoint pairs**: \(\Sigma_{18}(A)\cap[-F\Sigma_{18}(B)]\ne\varnothing\) for every ordered pair, where \(F(s,t,u)=(s+t,t+u,u+s)\).

**Why the finite checks settle every requested exponent.** Write \(q=mt\) and round each capacity \(c\) down to \(\lfloor c/t\rfloor\). For tetrahedra take \(m=4\); the rounded total is at least \(28+\lceil7/t\rceil\ge29\). For cubes take \(m=9\); each rounded layer has total at least \(28+\lceil6/t\rceil\ge29\). Trim to the tested totals. Multiplying every selected multiplicity in a modulus-\(m\) witness by \(t\) respects the original capacities, gives the required length, and makes both tag and payload sums zero modulo \(q\).

The construction hypothesis is therefore ruled out across its full parameter range. Conjecture 1.1 itself is not settled by this test.
