**I know of no counterexample from the older literature.** The \(3n/8\) independence theorem and the proposed \(\chi_f\le 8/3\) extension are distinct: weights with \(3W>8A\) would refute the extension, not the theorem. Two of the suggested test cases can be excluded exactly.

**1. Fullerenes: a 30-vertex exclusion.** Brinkmann, Goedgebeur and McKay’s *The generation of fullerenes* is the enumeration reference. Faria, Klein and Stehlík’s *Odd cycle transversals and independent sets in fullerene graphs* gives a complementary technique: join the odd-degree vertices in the planar dual, which correspond precisely to the pentagons. Their independence bound is unweighted; it does not settle the face-weight test.

A useful control within the proposed size range is the 30-vertex fullerene made from two pentagonal caps. In each cap take a central pentagon \(p_0,\ldots,p_4\), spokes \(p_it_i\), and paths \(t_i u_i t_{i+1}\), with indices modulo five. Join corresponding \(u_i\)'s across the two caps by a matching. In **each** cap select
\[
\{p_0,p_2,t_1,t_3,t_4\}.
\]
The union is independent. It meets each central pentagon twice and each surrounding pentagon twice, since it contains exactly one endpoint of every spoke. Thus **\(A=24\)** for pentagon-incidence weights, and the same set rules out *every* nonnegative face weighting on this graph. More generally, this certificate survives in any fullerene with two vertex-disjoint caps of this form: every selected vertex already has all three neighbors inside its cap.

**2. Double covers: \(P(14,2)\) is strictly below the threshold.** Write \(o_i,h_i\) for outer and inner vertices, with steps one and two respectively, modulo 14. Choose a row with the indicated probability, then rotate all its indices by a uniformly random offset:

| Probability | Outer indices selected | Inner indices selected |
|---|---|---|
| \(1/5\) | \(0,2,4,6,8,10,12\) | \(1,5,9\) |
| \(4/5\) | \(1,3,6,10,12\) | \(0,4,5,8,9,13\) |

Both rows are independent. The expected outer and inner counts are each \(27/5\), so every vertex has marginal \(27/70\). This certifies **\(\chi_f(P(14,2))\le70/27<8/3\)** directly from the stated definition, excluding all vertex weights, not just face or fiber weights.

For the other bases, Gross and Tucker’s voltage-graph construction and Harary’s signed-graph balance criterion give a useful independent check on the lift MWIS. If \(s_{uv}=1\) denotes a crossed edge, singly occupied fibers must admit sheet bits satisfying \(x_u\oplus x_v=1\oplus s_{uv}\) on their induced edges. This is equivalent to zero XOR around every induced-subgraph cycle. A doubly occupied fiber forces all neighboring fibers empty. These conditions are sufficient as well as necessary, so feasible fiber profiles can be checked on the base without constructing the lift’s independent sets. I do not know the outcomes for the other exceptional bases.

**3. Split strips: an exact check for the two-edge repair.** The relevant stable-set operation is *vertex stretching*. Replace a vertex of weight \(t\) by \(x-y-z\), partition its old incidences between \(x,z\), and give all three new vertices weight \(t\). Then **\(W'=W+2t\) and \(A'=A+t\)** for every partition. An old independent set taking the vertex can take both ends instead; one omitting it can add the middle. Conversely, a new set taking both ends can replace them by the old vertex, and one taking at most one path vertex can discard it, losing at most \(t\).

Thus each such repair costs exactly \(2t\) in \(3W-8A\). With unit weights and all degree-four vertices repaired this way, the strip’s excess changes from \(m-3\) to \(-(m-3)\), regardless of the pairings. This excludes the inherited unit weights, **not** optimized weights. For those, classical bounded-width independent-set dynamic programming on the cell boundaries gives an exact MWIS certificate for any proposed integer separator.
