REPORT:

**No counterexample.** All 20,497 distinct transformed pairs had an upward reflection neighbor of positive defect retaining every descent in \(K=D_R(X)\cap D_R(W)\). Bare inversion eliminated every original eligible positive neighbor in **514 of 519** seed pairs, but a different reflection always replaced it.

**Exact inverted \(E_8\) seed.** Use the chain \(1-3-4-5-6-7-8\), with \(2\) attached to \(4\). Set \(X=w_0(\{2,\ldots,8\})\), \(v=34562453413245676543245613452431\), and \(W=(vX)^{-1}\). Then \(K=\{2,3,4,5,6,7\}\) and \(d_W(X)=\ell(W)=74\). Enumeration of all 120 reflections by the reduced-subword test gives **32 upward neighbors below \(W\), all of degree 75**. The image of the old survivor loses descent \(3\). Exactly one neighbor retains all of \(K\):
\[
Z=s_\beta X,\qquad \beta=(1,0,1,1,1,1,1,1)
\]
in simple-root coordinates. Its pre-inversion left root was \((1,2,3,4,3,2,1,0)\). Thus \(q_W(Z)=1\), and the complete eligible upward degree list is \([75]\).

| Seed family | Decisive seeds | Bare inversions losing all old survivors | Distinct transformed pairs |
|---|---:|---:|---:|
| \(E_8/D_7\) | 242 | 237 | 8,470 |
| \(D_8,D_9,D_{10}\), omit node \(3\) | 252 | 252 | 11,644 |
| Screened \(E_6\) | 25 | 25 | 383 |

The search used every \(\ell(r)\le2\) and both prescribed choices of \(h\), counting reflection products rather than just covers. With the left-coset maximum choice, **exactly one** positive neighbor survived in every \(E_8\) and signed \(D_n\) trial; in screened \(E_6\), one or two survived.

The logged 252 signed omit-\(3\) seeds split as \(48+80+124\) across ranks \(8,9,10\). Checking \(D_9\) separately across **all nine standard maximal parabolics** gave 3,178 decisive seeds and 272,744 transformed trials, again with no failure. The inversion hypothesis is exhausted on these families: losing the old reflection is common, but losing every eligible positive reflection did not occur. This favors the assertion without proving it.
