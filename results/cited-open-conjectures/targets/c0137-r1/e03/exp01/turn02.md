REPORT:

**The proposed \(q\)-th-power mechanism is ruled out for every prime \(q>5\).** If \(E_q\) is irreducible and \(\alpha\) is one of its roots, then \(\alpha\notin\mathbb Q(\alpha)^q\). No candidate counterexample survived.

For all **427 primes** \(5<q<3000\), I computed the root power sums \(S_k\) modulo \(q^2\). The first index \(j\) with \(S_{qj}\ne S_j\pmod{q^2}\) was \(j=1\) for 208 primes, \(j=2\) for 218, and \(j=3\) only for \(q=17\). In that last case, \(S_3\equiv2\) and \(S_{51}\equiv138\pmod{289}\), a difference of \(8\cdot17\).

The computation is reproducible directly from the definitions: set \(e_i=[x^{2i}]\Phi_{15q}(x)\), taking missing coefficients as zero. Since \(E_q(Y)=\sum e_iY^i\) is reciprocal with \(e_0=1\), compute
\[
S_k=-k e_k-\sum_{i=1}^{k-1}e_iS_{k-i}\pmod{q^2}.
\]
A mismatch is decisive: if \(\alpha=\beta^q\) in \(K=\mathbb Q(\alpha)\), then \(\beta\) is integral. For \(\gamma=\beta^j\), write \(\operatorname{Norm}_{K/\mathbb Q}(1-T\gamma)=\prod_{i\ge1}(1-T^i)^{b_i}\), with integer \(b_i\) obtained by successively matching coefficients. Logarithmic differentiation gives \(S_{qj}-S_j=\operatorname{Tr}(\gamma^{q^2})-\operatorname{Tr}(\gamma^q)=q^2b_{q^2}\), contrary to the computed witness.

For **\(q\ge3000\)**, put \(d=4(q-1)\), \(U=\log(7\sqrt{d+1})\), and \(V=\frac q4(\log\log d/\log d)^3\). A \(q\)-th power would require \(V<q\log M(\beta)=\log M(E_q)\le U\): the lower bound is Voutier’s since \(\mathbb Q(\beta)=K\) and \(\beta\) is not a root of unity; the upper bound follows from the coefficient bound \(7\). At \(q=3000\), rational exponential bounds give \(V>55566/6859>27/4>U\). The inequality persists because for \(d\ge11996\),
\[
\frac{d\log(V/U)}{d\log d}>\frac{d}{d+4}-\frac4{\log d}>\frac{4997}{9000}>0.
\]

Thus \(E_q(x^q)\) is irreducible whenever \(E_q\) is. Combined with the previously established square obstruction, a counterexample at \((15q^2,30q^2)\) would require **\(E_q\) itself to be reducible**; the lift cannot create the split. This does not certify the unresolved bases or settle Nicol’s conjecture in general.
