REPORT:

**The reversal–conjugation hypothesis succeeds: \(g(D(46,4))=50\).** Of the 531,441 normalized reflected weight words, 128 had cycle matching polynomial \(1\), and all 128 replayed as 50-cycles under equation (1). Thus \((46,4)\) is not a counterexample.

**Explicit certificate.** Use \(\mathbb F_4=\{0,1,\omega,\omega+1\}\), encoded as \(0,1,2,3\), with \(\omega^2=\omega+1\). Starting at the all-zero edge, use this 25-entry sequence of coordinate-0 increments **twice**:
```text
1 1 1 1 2 2 3 3 1 1 3 3 2 1 3 2 2 1 1 2 2 3 3 1 1
```
Update the left endpoint first, then alternate continuously, so the second copy starts on the right. At each move, add the increment to coordinate 0, hold the opposite endpoint fixed, and solve (1) in order \(i=2,\ldots,46\), copying \(l_2\) to \(l_1\) immediately on a left update and keeping \(r_1=0\). Both endpoints returned to zero. The 50 updated vertices were distinct when tagged by side, with **zero cyclic backtracks and all \(50\cdot45=2250\) cyclic incidence residuals zero**. This gives the upper bound 50; the paper’s lower bound is \(46+4=50\).

The exact survivor counts after imposing \(S_1=\cdots=S_j=0\), for \(j=0,\ldots,12\), were
```text
531441  265720  132454  66154  32976  16250  8030  3898  1866  938  448  214  128
```
The first constraint matched the predicted 265,720 survivors; subsequent constraints roughly halved the count without exhausting the family. No unrestricted SAT search was needed.
