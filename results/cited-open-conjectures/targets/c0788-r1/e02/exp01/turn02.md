REPORT:
**No 16-point set in \(C_9^2\) avoiding a nine-point zero sum admits an extension. Thus \(g(C_9^2)=17\): the conjecture holds at \(n=9\), with no search branches left open.**

The exhaustive search found that the strip \(y\equiv0\pmod3\) contains exactly 27 labelled 12-point sets avoiding a nine-point zero sum, and none of size 13. A hypothetical 17-point counterexample must therefore meet its richest affine-line preimage modulo 3 in \(t\le12\) points; also \(t\ge6\), since three parallel strips partition the 17 points. For every \(t=6,\ldots,12\), the normalized-triple search exhausted its branches: **31,980 root cases and 906,904 search nodes**, with no surviving 17-point set. The pruning used exact seven- and eight-point sumsets; no branch needed to reach size 16 to rule out completion to 17.

The lower-bound witness is \(B=\{1,\ldots,8\}\times\{0,1\}\). Every nine-point subset uses between one and eight points of height 1, so none sums to zero. The exact eight-point sumset test also rejected **all 65 outside points** as extensions of this witness. The computation settles \(n=9\), not the conjecture for every \(n\).
