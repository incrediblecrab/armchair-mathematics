REPORT:

**The \(LMQ\) hypothesis succeeds: the \(q=4\) case cannot give a counterexample.** No length-101 Artinian quotient in four variables can have basepoint-free quartics, no equations below degree four, and \(h_A(4)\le15\). At \((d,m,r)=(4,4,20)\), the paper’s 17th tuple is \((1,2,1,0,0)\), giving \(64+32+4=100\). With the hyperplane and quadric exclusions in the research log, the cubic case remains open.

The decisive constraint was **linking the residual profiles again**. Here are the exact maxima of the indicated numerical relaxations; they are upper bounds on algebra lengths, not realizability claims.

| Factor orders and constraints | Maximum length |
|---|---:|
| All six orders, shared colons, Macaulay growth and first CI reflections | 105 |
| Just \(L,M,Q\) and \(Q,M,L\), with supplementary links on residuals | 100 |
| All six orders, with supplementary links on both sides | 95 |

To reconstruct the test, choose \(LMQ\in I_4\): the product locus has dimension 15 and \(\dim\mathbb P(I_4)\ge19\) in \(\mathbb P^{34}\). For disjoint labelled factor products \(u,v\), use \(E_{u,v}=S/((I:u)+(v))\). Impose the degreewise identities
\[
h_{u,vw}(i)=h_{u,v}(i)+h_{uv,w}(i-\deg v)
\]
and the quotient inequalities \(h_{u',v'}\le h_{u,v}\) whenever \(u\mid u'\) and \(v'\mid v\). Each interval admits a \((\deg v,4,4,4)\) link. Impose Macaulay growth on its profile and its reflected complement, strictly from degree three onward when the current entry is positive (Corollary 2.12).

For the supplementary step, if a residual has embedding dimension \(s\) and \(h(e)<\binom{s+e-1}{e}\) for \(e=2\) or \(3\), it has a nonzero degree-\(e\) equation after eliminating its linears. Basepoint-free quartics extend that equation to a regular sequence of degrees \((e,4,\ldots,4)\), so its reflected complement must also satisfy growth.

The two opposite orders alone used 11 interval profiles and eight split identities. An independent encoding found maximum 100, and the length-\(\ge101\) exclusion was separately verified by unit propagation through the empty clause. **No counterexample was found; the exclusion does not assume the residuals are reduced.**
