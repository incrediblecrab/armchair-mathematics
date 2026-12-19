REPORT:

**The proposed rank-eleven family cannot give a counterexample.** For every dyadic \(q\ge16\), every tested-family sequence \(S\) of length \(22q-11\) has \(N_{11q}(S)>0\). This holds for **every** capacity table with at most \(q-1\) copies of each of the eleven basis types and at most \(q/2-1\) copies of each of the thirty types \(2(e_1+e_i-f_j)\), not just for the 164 sampled tables. It does not settle Conjecture 1.1 outside this family.

**Uniform certificate.** Put \(Q=q/2\). The 41 flow arcs carry the thirty edge multiplicities and half of each selected basis multiplicity. Relative to the maximum arc capacity \(Q-1\), the deficits satisfy
\[
\sum_{\rm edge}d_a+2\sum_{\rm basis}d_a\le 8Q-30.
\]
The replayable carry tree printed in turn 5 checks all \(2^{13}=8192\) cuts at each node. The initial carry profile has 12 possible failure classes up to symmetry. Ten close with one replacement profile; the other two split into eight and six cases, all of which close. That gives **27 nodes, 24 certified leaves, no unresolved cases**. The cut inequalities were checked by integer arithmetic at \(Q=8\) and by their slopes for all larger \(Q\); this is not extrapolation from sampled exponents. A feasible integral flow selects exactly \(11q\) terms, and its \(\ell q\) edge terms contribute an extra \(2\ell q\,e_1=0\).

**Explicit check at \(q=16\).** Take 15 copies of each basis type and edge caps \(6\) in the first 26 row-major cells of the \(5\times6\) table, \(5\) in the last four. Select row-basis counts \((8,8,8,8,0)\), column-basis counts \((8,8,8,8,8,8)\), and four copies from every cell except \((1,1),(2,2),(3,3),(4,1),(4,2),(4,3)\), indexed from one. These are \(32+48+96=176\) terms in a sequence of length \(341\). Their coordinate sum is exactly
\[
16(15,3,3,2,3,-1,-1,-1,-2,-2,-2).
\]
This single multiplicity profile therefore contributes exactly \(\binom{15}{8}^{10}15^{20}5^4\) indexed zero-sum subsequences.
