REPORT:

**No counterexample.** For \(a=6,\ldots,10\), every marked-point-symmetric hyperplane profile with \(Q<0\) fails a necessary flag inequality, before volume is considered. Dropping symmetry does not rescue the hypothesis: on this matroid, with rank-two heights zero and \(c_R\in\{0,1,2\}\), the exact bounds below exclude \(V>0,\ Q<0\) for **every** \(a\). This rules out the proposed construction, not Conjecture 1.2 in general.

**Symmetric search.** The dual matroid has 56 rank-three flats and 42 hyperplanes, in eight and seven marked-point-stabilizer orbits respectively. The counts are numbers of integral hyperplane-orbit profiles, not numbers of completions.

| \(a\) | \(Q<0\) in \(0\le b_H\le a\) | After pair cuts | After \(m_R\le2\) | After rank-two-to-four cuts |
|---:|---:|---:|---:|---:|
| 6 | 786,679 | 243 | 243 | 0 |
| 7 | 2,026,688 | 0 | 0 | 0 |
| 8 | 4,628,001 | 37 | 0 | 0 |
| 9 | 9,708,055 | 0 | 0 | 0 |
| 10 | 18,948,474 | 6,157 | 0 | 0 |

The pair cuts are \(b_H+b_J\le a\) if \(\operatorname{rk}(H\cap J)\le2\), and \(b_H+b_J\le a+2\) otherwise. The last column tests \(\sum_{A\subsetneq R\subsetneq H}m_R\le b_H\) for every rank-two \(A\subset H\), using the least heights \(m_R\) from the question. Since every completion has \(c_R\ge m_R\), increasing a line height cannot repair any failure in that column.

**Asymmetric exclusion.** Write \(h=\max b_H\), \(g=a-h\), and \(Q=\binom{a-1}{4}-\sum_H\binom{b_H}{4}\). The Euler formula here uses the characteristic-two realization: point blowups contribute \(-\binom{b_H}{4}\), and twists 1 and 2 at a line center contribute zero on its \(\mathbb P^2\) fibers. Two necessary bounds from the flag definition suffice:

1. With \(m(b)=b^3(b-2)_+\), one has \(\sum_H m(b_H)\le m(a)\) for \(a\ge6\). Indeed, \([R,E]\) gives \(\sum_{H\supset R}(b_H-2)_+\le a-2\), using \(0\le c_R\le2\) and \(b_H\ge c_R\). Starting at \(A=\varnothing\), choose three successive elements using the masses on \([A,E]\), divided by \(a\). These masses are nonnegative: every set of at most three elements is a flat, and each one-element extension encountered has nonnegative height. Conditional on \(A\subset H\), the next element stays in \(H\) with probability at least \(b_H/a\). Averaging the rank-three bound over the resulting triple proves the moment inequality.
2. At most **five** hyperplanes have \(b_H>a/2\) for \(a\ge6\). Such hyperplanes must form a clique under rank-three intersection. Exact enumeration gives 49 six-cliques. Of these, 42 contain three hyperplanes over one \(R\), contradicting \(3(\lfloor a/2\rfloor-1)>a-2\) in the preceding interval bound. Each of the other seven has a flat \(A\) of rank at most two such that the nonempty subfamily \(S\) containing \(A\) satisfies \(|S|\ge2\max_{i\notin A}\#\{H\in S:i\in H\}\). Summing its demands in \([A,E]\) then exceeds the available mass. This enumeration uses the dual rank \(r_M(X)=|X|-3+r_{\mathrm{Fano}+8}(E\setminus X)\), with no orbit restriction.

For the exact score comparison, put \(s(b)=24\binom b4\) and \(\rho(t)=(t-1)(t-3)/t^2\). Since \(s(b)/m(b)\) is increasing for \(b\ge3\), a cutoff \(t\) and a multiset \(X\) bounding the exceptional heights give
\[
\sum_H s(b_H)\le U=\rho(t)m(a)+\sum_{b\in X}\bigl(s(b)-\rho(t)m(b)\bigr).
\]
For \(g\ge2,\ h\ge4\), the two bounds above and \(b_J\le g+2\) for every \(J\) other than a chosen maximum give the following exact certificates. Write \(\delta=h-g\).

| \(\delta\) | \(t\) | Exceptional heights \(X\), at most | Certificate for \(s(a-1)-U\) |
|---|---:|---|---|
| \(\le0\) | \(a/2\) | none | Exactly \((a-2)(7a-12)\) |
| \(1\) | \(h-1\) | five \(h\) | After multiplying by \(t^2\) and setting \(g=2+x\): nonnegative coefficients, constant 336 |
| \(2\) | \(h-1\) | five \(h\) | Same substitution: \(8x^4+54x^3+113x^2+74x\) |
| \(3\) | \(g+1\) | one \(h\), four \(g+2\) | Same substitution: nonnegative coefficients, constant 1,296 |
| \(\ge4\) | \(g+2\) | one \(h\) | Also setting \(\delta=4+y\): nonnegative coefficients, constant 1,056 |

Thus \(Q\ge0\) throughout these cases. If \(h\le3\), no hyperplane contributes to the score. If \(g=1\), all other heights are at most three, so \(Q=0\). These cases also cover \(a\le5\) whenever \(h<a\).

The remaining boundary, **\(h=a\), always has \(V=0\)**. For a maximum \(T\), the interval masses force \(c_R=0\) outside \(T\), and \(b_H=0\) if \(\operatorname{rk}(H\cap T)\le2\). For each \(R\subset T\), every other \(H\supset R\) has \(b_H=c_R\). In the quartic, \(a^4-b_T^4=0\), and each such group contributes \((-1+4-3)(k_R-1)c_R^4=0\). Independently, reduction by the integral Chow relations verified the quartic on all 1,653 distinct comparable degree-four monomials in \(\alpha,x_R,x_H\).

**Sharp control with a necessary repair.** Label the Fano elements by binary vectors \(1,\ldots,7\), with 8 the free point. Take \(R=\{1,2,3\}\), \(T=R\cup\{4\}\), \(c_R=2\), \(b_T=a-e\), and \(b_{R\cup\{j\}}=2\) for \(j=5,6,7,8\); all other proper heights are zero. For \(e=0,1\), the interval \([R,E]\) forces \(4c_R\ge8-e\), so the repair really is necessary. Nefness was checked on all 1,326 strict intervals: the height function is the sum of the containment indicators for \(E,T,R\) with coefficients \(e,a-e-2,2\). For each indicator \(K\), put unit mass on one element of \(K\setminus A\) when \(K\subseteq B,\ K\nsubseteq A\), and zero otherwise.

Direct Chow degree and the LLPP Euler functional give, for every tested \(a\),
\[
e=0:\quad (V,Q)=\left(0,-\binom{a-1}{3}\right),\qquad
e=1:\quad (V,Q)=\left(a^4-(a-1)^4-32,\,0\right).
\]
At \(a=6\) this is the change from \((0,-10)\) to \((639,0)\): the line weight repairs nefness exactly as proposed, but the negative Euler characteristic occurs only on the non-big boundary.
