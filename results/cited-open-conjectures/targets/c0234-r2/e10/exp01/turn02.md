REPORT:

**The sparse hypothesis is true.** Over \(\mathbb F_4\), the reflected half-word `211312111111312111` gives \(Q=z^{37}\) exactly and certifies \(g(D(69,4))=g(D(70,4))=74\). These cases support the conjecture; neither is a counterexample.

With the first nonunit fixed to \(\omega\), the exhaustive continuant search found **0/18** hits at support size 1, **0/3,264** at size 3, and **1/137,088** at size 5. Even support sizes are impossible: the coefficient of \(z^{35}\) is \(1+\sum_i(a_i+a_i^2)\), which vanishes exactly for odd support. Thus five is the minimum in this reflected class, and the witness is unique up to conjugation at that minimum.

**Reconstruction.** Read `2` as \(\omega\) and `3` as \(\omega^2=\omega+1\). From the displayed half-word \(a\), form \(c=(a_1,\ldots,a_{18},a_{18}^2,\ldots,a_1^2,1)\). Set \(w_1=1\) and \(w_{i+1}=(c_iw_i)^{-1}\) for \(1\le i<37\). Starting at the zero edge, alternately change the left and right colors, left first, and recover the other coordinates from (1). Use increments \(w_1,\ldots,w_{37}\), then \(h w_1,w_2/h,h w_3,\ldots,h w_{37}\), with \(h=(c_{37}w_{37}w_1)^{-1}=\omega\). Continue alternating across the midpoint.

At \(k=70\) the walk returned to the zero edge, visited **37 distinct vertices per side** before closure, and had **0 nonzero residuals in 5,106** coordinate equations across its 74 edges. Dropping coordinate 70 preserved closure and all 37 vertices per side, with **0 nonzero residuals in 5,032** equations at \(k=69\). Both cycles are therefore simple, and the paper’s lower bound of 74 makes them shortest.
