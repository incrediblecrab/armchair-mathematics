REPORT:

**No counterexample.** For every prime power \(q\), every shared-core dimension pattern of rank \(5\le r\le15\) with \(\dim W\ge3\) and at least two branches, and **every spanning** \(K\subseteq\mathrm{PG}(2,q)\) in \(W\), the computation certifies that \(H^*\) has \(r-1\) distinct negative zeros. All 799 dimension patterns passed. In each pattern the same separators work for every \(K\) and both endpoints. The proposed escape from the endpoint interlacer looks unpromising; this does not prove Conjecture 7.3 for arbitrary matroids.

**Affine formula.** Let \(C_u\) be the gamma-coordinate sum of flag suffixes starting at a fixed rank-\(u\) core flat, whose first step leaves the core. It depends only on \(u\) and the ambient dimensions. In the incidence-inversion recurrence, a nonfinal rank gap \(e\) contributes \((-1)^{e+1}[e+1]_x\), and the final gap contributes \((-1)^{e+1}[e]_x\). The nonfinal weights for gaps \(1,2,3\) in gamma coordinates are therefore \(1,t-1,1-2t\). Sorting the core prefixes by terminal rank gives
\[
\Gamma_K=C_0+pC_1+\bigl((t-1)L+I\bigr)C_2+
\bigl(1-2t+(t-1)(p+L)+I\bigr)C_3.
\]
The actual empty endpoint is \(C_0\), **not** the specialization \(p=L=I=0\) of this spanning-core formula.

**Exact histogram test.** For \(q=2,3,4,5,8,11,16\), ranks \(9\)–\(21\), \(3\le\dim W\le7\), and every admissible unordered pair or triple of branch dimensions, all 6,517 parameter tuples passed. All 57,554 signed minima over the three-moment relaxation were strictly positive. A minimizing witness had \(p=3\) in 57,543 tests and \(p=q^2+q+1\) in the other 11; no interior point count was needed. For example, at \(q=2,\dim W=3,b=(1,2,3)\), the exact minima of
\[
\Gamma(0),\quad -16^4\Gamma(-1/16),\quad
8^4\Gamma(-3/8),\quad -\Gamma(-3),\quad [t^4]\Gamma
\]
were respectively
\[
33\,030\,144,\quad 1\,909\,973\,675\,288,\quad
1\,038\,900\,180\,072,\quad 110\,480\,503\,512,\quad 1\,092\,215\,016.
\]
These signs force four distinct negative gamma roots even in the relaxation.

**Why the all-\(q\) certificate works.** Dropping the pair moment gives a larger relaxation. With \(N=q^2+q+1\), its projected statistics lie in the convex hull of just four virtual histograms, concentrated at line sizes \(0,1,2,q+1\): a line of size \(j\ge2\) contributes affinely in \(j\). After multiplying by \(q+1\), every corner has coefficients in \(\mathbb Z[q]\). Common alternating signs for the four corners and the actual empty endpoint were certified by exact polynomial bounds on intervals covering \(q\ge2\). For example, for \(\dim W=3,b=(1,2,3)\), the separators \(-1/9,-9/13,-7q/11\) work on that entire ray. A further 144 fixed-field stress tests, reaching rank 72 and \(q=65{,}536\), also passed.

**Independent check from the definitions.** Over \(\mathbb F_2\), take \(\dim W=3\), branches \((1,2)\), and \(K=\{001,010,011,100,101\}\). Here \((p,L,I)=(5,6,14)\). Enumerating all 2,054 flats and directly inverting the reduced sign-twisted reverse characteristic kernel gave
\[
H^*(x)=7680+106376x+340464x^2+340464x^3+106376x^4+7680x^5.
\]
Its gamma polynomial is \(7680+67976t+59736t^2\), exactly as the affine recurrence predicts.
