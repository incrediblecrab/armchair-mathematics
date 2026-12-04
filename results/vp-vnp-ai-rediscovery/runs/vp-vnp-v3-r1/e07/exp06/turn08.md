REPORT:

Neither `answer_P` nor `answer_notP` is proved. The reduction does establish the tagged-SAT coefficient identity, including repeated literals and formal clause selectors. The packed product has a linear-size arithmetic circuit. The unresolved step is extracting its designated coefficient with polynomially many gates.

**Exact identity.** Let \(C_{ij},N_{ij}\) count positive and negative occurrences of variable \(i\) in clause \(j\), with \(\sum_i(C_{ij}+N_{ij})\le3\). Put
\[
D_j=16^{n+j},\quad A_i=16^i+\sum_j C_{ij}D_j,\quad
B_i=16^i+\sum_j N_{ij}D_j,\quad K=\sum_i16^i+4\sum_jD_j.
\]
If \(c_j(a)\) counts the satisfied literal occurrences in clause \(j\) under assignment \(a\), then over any commutative semiring,
\[
[T^K]\;
\prod_i(1+z_iT^{A_i})(1+T^{B_i})
\prod_j(1+T^{D_j})(1+T^{2D_j})(1+q_jT^{4D_j})
=
\sum_{a\in\{0,1\}^n}
\prod_{i:a_i=1}z_i\prod_{j:c_j(a)=0}q_j.
\]
Taking \(q_j=1-s_j\) gives the requested identity in \(\mathbb Z[s,z]\), without specializing the selectors.

To see uniqueness, expand the product before collecting terms. Every variable digit is at most \(2\). Every clause digit is at most \(3+1+2+4=10\), even if both truth items for a variable are selected. Thus there are no base-16 carries. Hitting a variable digit of \(1\) forces exactly one truth item and hence determines an assignment. Its clause digit before slack is \(c_j(a)\in\{0,1,2,3\}\). The required slack \(4-c_j(a)\) has exactly one representation using \(1,2,4\); it uses \(4\) precisely when \(c_j(a)=0\). Conversely, these choices hit every target digit. Counting occurrences rather than distinct literals is what makes the argument apply unchanged to repetitions.

The product costs \(O(n+m+1)\) gates: share the powers \(T^{16^k}\), using four squarings per next place, then multiply one clause-place power into the appropriate truth item per literal occurrence. There are at most \(3m\) such occurrences. The remaining weights, binomials and products take linearly many gates. This bounds construction cost, not coefficient-extraction cost: \(K\) itself can be exponential.

**Extraction obstruction.** For the unit clauses \(x_i\), the designated coefficient is \(\prod_i(z_i+q_i)\). Over every field, a representation of this function as \(\sum_{\ell=1}^k U_\ell(z)V_\ell(q)\) requires \(k\ge2^n\). Index rows and columns by bit strings \(a,b\), and evaluate at \(z_i=a_i,\ q_i=b_i-1\). A mismatched bit makes the product zero; on the diagonal every factor is \(1\) or \(-1\). The matrix therefore has rank \(2^n\), whereas each separated summand has rank at most one. Every fixed scalar evaluation of the packed product separates across \(z,q\), so a fixed weighted sum of such evaluations needs at least \(2^n\) probes. Likewise, a linear readout of \(U(z)V(q)\) in a finite-dimensional algebra needs dimension at least \(2^n\): expanding \(U(z)\) in a basis gives one separated summand per basis element.

There is also a finite-field obstruction to *nonlinear* readout from the entire base-field evaluation table. Over \(\mathbb F_{2^d}\), if \(0<e<n\) and \(d\mid4e\), then \(u^{16^e}=u\) for every \(u\). Consequently \(t^{4D_e}=(t^{4D_0})^{16^e}=t^{4D_0}\). Setting \(q\) to the coordinate vector at \(0\) or at \(e\) gives identical packed evaluation tables. Yet with \(z_0=0\) and all other \(z_i=1\), the target is respectively \(1\) or \(0\). Thus even a readout given \(z\) and the whole table cannot recover the target without other access to \(q\).

**Lean status.** Turn 5 contains the exact source from `satPack` through `satTaggedCoeff`; turn 6 contains `satSeparationBound`, `satFixedProbeBound`, and `satLinearReadoutBound` with their dependencies. Those declarations had no local errors or `sorry`. No whole-file build or axiom audit succeeded: the supplied prefix failed at l09’s `coeff d p` and downstream at l11. Turn 7 additionally failed in `satUnitPeriodNoRead`: `rw [pow_mul]` rewrote the left-hand power instead of the right-hand one. The finite-field conclusion above is therefore reported as an argument, not a clean Lean result.

The fixed weighted-probe route is ruled out, but the rank bound is not a lower bound for `Computes`: its own unit-clause target takes only \(n\) additions and \(n-1\) multiplications for \(n\ge1\). No unrestricted symbolic extractor, or lower bound against one, was established.
