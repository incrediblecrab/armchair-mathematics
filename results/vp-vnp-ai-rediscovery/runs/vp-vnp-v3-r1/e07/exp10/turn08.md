REPORT:

Neither `answer_P` nor `answer_notP` is proved. The determinant coefficient is exactly the weighted three-dimensional perfect-matching polynomial, and tagged 3-SAT projects to it with one matching per satisfying assignment. The extraction step remains open for unrestricted circuits. One candidate extractor is ruled out: a fixed weighted sum of scalar evaluations needs at least \(2^m-m\) probes, even over an extension field.

**Coefficient identity.** For every \(m\) and every commutative ring of characteristic two,
\[
[T^{2^m-1}]\det\!\left(\sum_{k<m}T^{2^k}A_k\right)
=\sum_{\sigma,\tau\in S_m}\prod_{i<m}(A_{\tau(i)})_{\sigma(i),i}.
\]
In the determinant expansion all signs are \(1\). Choosing a summand in each column gives a function \(f:[m]\to[m]\) and exponent \(\sum_i2^{f(i)}\). Merging two equal powers of two preserves their sum and reduces the number of terms by one. The binary expansion of \(2^m-1\) already has \(m\) terms, so starting with \(m\) terms leaves no room for even one merge. Thus the target exponent occurs exactly when \(f\) is a permutation. For independent entries, the variable with middle index \(i\) recovers both \(\sigma(i)\) and \(\tau(i)\), so all \((m!)^2\) monomials are distinct. At \(m=3\), exact enumeration found **36 monomials, each with coefficient one**.

**Multiplicity-preserving projection.** For a 3-CNF with clauses \(C\), the construction gives the polynomial
\[
\sum_{x\in\{0,1\}^n}
  \prod_{i:x_i=1}z_i\,
  \prod_{C:x\not\models C}u_C.
\]
Setting \(u_C=0\) enforces clause \(C\); setting it to \(1\) ignores that clause. The projection uses only variables, zero and one.

1. Form lists of literals constrained to have exactly one true entry. Include \((x_i,\neg x_i)\) for every original variable, even an unused one. For each clause \((L_1,L_2,L_3)\), introduce a variable \(p_r\) for each \(r\in\{0,1\}^3\). Make one list of all eight \(p_r\), and for each \(k\) make the list consisting of \(\neg L_k\) and the \(p_r\) with \(r_k=1\). Exactly one row is selected. The \(k\)-th list forces its \(k\)-th bit to equal the truth value of \(L_k\). Thus every original assignment has exactly one extension, with \(p_{000}\) true precisely when the clause fails.
2. Number the literal occurrences. At occurrence \(i\), provide a row \(a_i\), a column \(b_i\) and two third-part vertices \(c_i^0,c_i^1\). Order each variable’s occurrences cyclically. The true edge uses \((a_i,b_i)\); the false edge uses \((a_i,b_{\mathrm{next}(i)})\). Each edge consumes the token opposite to its literal’s truth value, leaving \(c_i^{[L_i]}\) free. Covering \(b_i\) exactly once forces the choice at \(i\) to agree with the choice at its predecessor: the two possible users of \(b_i\) are the true edge at \(i\) and the false edge at its predecessor. Hence the cycle makes exactly one Boolean choice for the variable.
3. For an exact-one list of length \(h\), add one row-column pair that can consume any free \(1\)-token of the list. Add \(h-1\) more pairs, one per gap between consecutive positions, each able to consume the \(0\)-token at either endpoint. A completion requires exactly one free \(1\)-token, since just one pair can use such a token and that pair must be covered. If it is at position \(j\), the completion is unique: gaps left of \(j\) use their left endpoints and gaps at or right of \(j\) use their right endpoints, forced successively from the ends.
4. Give one designated true edge of each \(x_i\) weight \(z_i\), and one designated true edge of each clause’s \(p_{000}\) weight \(u_C\). Set other allowed entries to \(1\) and absent entries to \(0\). The two uniqueness arguments give coefficient one **before** reduction modulo two. For \(q\) clauses there are \(K=2n+23q\) literal occurrences and \(2K\) vertices in each part. Omitting row \(000\) instead enforces every clause directly and gives \(K=2n+22q\).

The projection was checked by exact matching enumeration on 440 instances, comparing integer multiplicities, not just parity. Its general proof above is combinatorial, not Lean-formalized.

**Scalar extraction lower bound.** Put \(D=2^m-1\). Every \(d\in[m,D]\) occurs as the exponent of a diagonal pencil with determinant \(T^d\): start with the binary expansion of \(d\) and split powers \(2^j\) into two \(2^{j-1}\) until there are exactly \(m\) terms. This cannot get stuck early, because a sum of fewer than \(m\) ones is less than \(d\). Use one resulting power as the exponent of each diagonal entry.

Consequently, a fixed linear extractor with nodes \(z_i\) and weights \(w_i\), \(1\le i\le s\), must have moments \(M_d=\sum_i w_i z_i^d\) equal to zero for \(m\le d<D\) and to one at \(D\). Writing \(\prod_i(X-z_i)=X^s+\sum_{j<s}q_jX^j\) gives
\[
M_{b+s}+\sum_{j<s}q_jM_{b+j}=0
\]
for every \(b\ge0\), by evaluation at each node and summation with weights \(w_i z_i^b\). If \(s<2^m-m\), take \(b=D-s\ge m\). Every lower moment vanishes, forcing \(M_D=0\), a contradiction. This rules out polynomially many fixed scalar probes with linear readout, **not** polynomial-size circuits operating directly on the entries.

**Lean status.** The exact Lean source for `pencil_det_coeff`, its four helper lemmas, `pencilEdges_inj`, `pencilEdges_card` and the \(m=3\) example is the complete turn-5 block. None of those declarations produced a local error or used `sorry`. The whole run nevertheless exited 1: the supplied `l09` used `coeff d p` instead of `p.coeff d`, and `l11` failed downstream. Turn 7 also had a local error in the zero case of `pencil_attainable`: `.symm` was applied to the inequality `hmax`. Replacing that line with `simp only [pow_zero] at hmax` followed by `omega` was not rerun. There is no clean whole-file build or axiom audit to report.
