REPORT:

No counterexample. **In every dimension \(n\), a nonconstant profile with exactly six occupied weights of span \(W\le64\) has at least one nonzero moment among \(M_0,M_1,M_2,M_3\).** Neither margin was bounded. The only four-zero hit was \(n=5\), support \(\{0,1,2,3,4,5\}\), with direct integer moments \((0,0,0,0)\). This is the constant-one profile, so it does not count.

| Exact margin test | Result |
|---|---|
| \(W\le24\): characteristic-zero resultants of the four cleared consecutive-slope equations | Of 6,076 gap patterns up to reversal, 6,056 had projection gcd \(1\). The other 20 were \((1,1,1,1,d)\), \(1\le d\le20\), with sole candidate \(A=0\). Substitution left only \(d=1,B=0\). No shared component remained unresolved. |
| \(W\le64\): solve the same equations modulo \(67\), then lift | Of 836,128 patterns, 739,319 had no common residue. Of the common residue pairs, 116,725 failed to lift modulo \(67^2\), and 99 more failed modulo \(67^3\). The remaining 62 had rank-two Jacobian and an identified exact integer lift, hence no other integer solution in that class. Only the constant hit had both margins nonnegative. |

**Three disjoint adjacent pairs are also excluded without any span bound.** For a pair starting at \(t\), put \(N=n+1\) and \(y=2(t+1)-N\). Four zero moments force the three nodes \(a<b<c\) to have equal scores
\[
G(y)=\binom N{(N+y)/2}\bigl(y^4-2y^2+3N^2-2N\bigr).
\]
For \(6\le N<8192\), 192 near-node pairs passed the score congruence modulo 65,537; only the constant hit satisfied the integer node cubic and all four moments. For \(N\ge8192\), after reflection to \(a+b+c\ge0\), exact bounds give \(G(b)>G(a)\) if \(c\le9\sqrt N/4\), and \(G(a)>G(c)\) otherwise.

The six-weight hypothesis is dead for span at most 64 and for three adjacent pairs at any span. The evidence favors the conjecture within these families; it does not settle arbitrary larger-span six-weight profiles or the unrestricted conjecture.
