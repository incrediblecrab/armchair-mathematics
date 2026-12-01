I know of no pre-May 2026 result that gives a counterexample or proves the conjecture. The strongest search reductions I see are **12 singleton block types in H1**, **a restriction on exactly where dual ranks can differ in H2**, and **only four signing representatives in H3**. These are deductions for the proposed searches, not published computations of their dual Chow polynomials.

**H1 — Erections and an exact packing bound.** The relevant sources are Henry Crapo, *Erecting geometries* (1970), and Donald Knuth, *Random matroids* (1975). Crapo’s erection criterion applies directly: the proposed hyperplanes must span the rank-5 truncation, be 4-closed in it, and contain each of its bases exactly once. A selected \(D\)-flat is 4-closed because truncation does not change closures through rank 4. Every truncation basis spans a unique rank-5 \(D\)-flat \(F\), so the compatibility test is exactly that no such \(F\) lies in two selected blocks. Keeping the uncovered \(F\)’s then gives an erection, without any representability assumption.

Here \(L(D)=\Pi_4\times L(U_{2,4})\times B_3\). Under permutations of the \(K_4\) vertices, the four uniform elements, and the three coloops, the 85 blocks have just **four corank-1 and eight corank-2 types**. The distinction worth preserving is that a rank-2 \(K_4\) flat is either a triangle or a pair of disjoint edges. Thus only 12 singleton flag increments need computing; compatibility still uses the individual blocks.

There is a compact certificate to seek before enumerating triples. Put \(w_B=16\Delta g_B(-1/4)\). Assign nonnegative rational prices \(y_F\) to rank-5 \(D\)-flats. If
\[
\sum_{F\subseteq B}y_F\ge w_B\quad\text{for every candidate }B,
\qquad
16g_0(-1/4)+\sum_F y_F<0,
\]
then **every compatible collection**, of any size, has \(g(-1/4)<0\): no price is charged twice. For a quadratic with positive constant and positive leading coefficient this separates its two negative roots. Prices can be averaged over the same symmetry group without weakening the bound. I do not have prices satisfying the strict inequality.

**H2 — Relaxation and principal extensions.** The non-Pappus seed is obtained by relaxing the single circuit-hyperplane \(T=\{7,8,9\}\) of the Pappus seed. Their rank functions therefore differ on **only \(T\)** before adjoining the coloop. Oxley’s *Matroid Theory*, second edition (2011), is a source for the examples and relaxation; Crapo’s *Single-element extensions of matroids* (1965) is the source for the modular-cut construction underlying principal extension. This gives a rank oracle for both seeds without trying to represent non-Pappus over a field.

In fact the whole sequence of principal extensions needs only an eight-term minimum. Let \(r_0\) be the seed-plus-coloop rank, \(X\) the old elements of a query set, and \(m_i\) its number of new points on \(oi\). Iterating the principal-extension rule gives
\[
r(X\cup Y)=\min_{I\subseteq T}
\left[
r_0\!\left(X\cup\bigcup_{i\in I}\{o,i\}\right)
+\sum_{j\in T\setminus I}m_j
\right].
\]
Once a term includes the generators \(\{o,i\}\), it need not pay separately for any of the \(m_i\) points. In particular, if \(X\) contains an element of \(\{1,\ldots,6\}\), every seed-rank lookup agrees in the two matroids. **Dual ranks can therefore differ only on sets containing all of \(\{1,\ldots,6\}\).** This is a check on the matched-pair computation, not a claim that the resulting flag counts agree. A second flat check is that \(A\) is a dual flat exactly when the primal restriction to \(E\setminus A\) has no coloops.

**H3 — Signed-graph switching and two independent rank oracles.** Thomas Zaslavsky’s *Signed graphs* (1982) and *Biased graphs. II. The three matroids* (1991) are the relevant sources for switching, balance, and the frame/lift distinction. For this graph, switch the middle triangle to all negative; this is possible because its product is negative. Then switch the outer vertices to make all six vertical edges positive. Each outer triangle now has just four states: all negative, or a unique negative edge. Simultaneous column permutations permute the three edge labels, and reversing the layers exchanges the two states. Thus the four representatives are:

| Outer triangle pair | Number of switching classes represented |
|---|---:|
| Both all negative | 1 |
| One all negative, one uniquely negative | 6 |
| Both uniquely negative on the same edge label | 3 |
| Both uniquely negative on different edge labels | 6 |

So **eight polynomials** cover the proposed 32 up to isomorphism. For an independent exact rank check, use columns \(e_u-\sigma(uv)e_v\) over \(\mathbb Q\) for the frame matroid. For the lift matroid, use the vertex-edge incidence matrix over \(\mathbb F_2\) with one extra row indicating negative edges. On an edge subset that row raises rank by one precisely when some cycle has odd negative-edge parity—once globally, not once per component.

**Certificate standard.** Björner’s EL-labeling of geometric lattices (1980) gives an independent route from maximal-chain descent sets to flag \(h\)-numbers when checking a candidate polynomial. For the final root test, use \(H^*(t)=(1+t)^d g(t/(1+t)^2)\): each negative root of \(g\) gives two negative reciprocal roots of \(H^*\), with any remaining degree accounted for at \(-1\). For nonnegative \(g\) with \(g(0)>0\), a square-free Sturm count below \(\deg(g/\gcd(g,g'))\) on \((-\infty,0)\) therefore certifies a nonreal root. I have no exact \(H^*\) with such a deficit; the conjecture remains consistent with these reductions.
