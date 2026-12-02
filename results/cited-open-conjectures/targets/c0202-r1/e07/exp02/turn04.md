REPORT:

**No nonexempt counterexample was found.** For \(q\ge2,\ d\ge3\), the block lift preserves both displayed Hamming distance and minimum rotational distance. It can reproduce a failure at length \(q\), but increasing \(d\) cannot create one.

The exact computations gave three checks:

- Scanning every integer rank in 26 intervals with \(qd\le24\) visited 1,690,716 ranks. The first occurrences matched the predicted list exactly.
- Independent cyclic forbidden-prefix counts matched the predicted block counts in all 899 fixed-period slices of 130 intervals. A separate labeled-word check reached \((q,d)=(97,3)\); this checked interval membership, not every adjacency at length 291.
- Ten fully enumerated intervals, including every admissible factorization at \(n=39,40\), contained 7,131 consecutive pairs. Exactly 44 failed displayed adjacency; the same 44 failed graph adjacency, and **every predecessor was exempt**.

There is also a direct reason the interval contains no extra necklaces. Write \(A=0^{d-1}1\), \(B=0^{d-2}11\). The lower bound \(\operatorname{rk}(AB^{q-1})\) on every rotation forbids \(d\) consecutive zeros. The upper bound \(\operatorname{rk}(B^q)\) forces the first block to have rank at most \(\operatorname{rk}(B)=2\), leaving only \(A\) or \(B\). Reading \(B\) preserves the comparison because its weight is even. After reading \(A\), apply the lower bound to the rotation starting at that \(A\): its odd weight reverses the comparison, again bounding the remaining suffix by repeated \(B\)'s. This forces the entire tiling. Conversely, every aligned block word satisfies the upper bound; an \(A\)-starting rotation satisfies the lower bound by the same reversal, and every other rotation has fewer leading zeros.

On aligned blocks, substitution reverses base rank order. Moving the final 1 of a nonzero minimum-rank base word to the front gives its maximum-rank rotation, of rank \(2^q-1-\lfloor r/2\rfloor\). Thus every nonzero displayed word undergoes the same rotation before substitution. Aligned distances are unchanged; a misaligned shift puts all \(q\) mandatory block-end ones on fixed zeros on at least one side, so it cannot improve the minimum. A primitive base root of length \(p\) and weight \(w\) lifts to one of length \(dp\) and weight \(2p-w\), preserving the exemption.

**Exact exempt control:** at \(q=13,d=3\), the consecutive words \((001)^{13}\to(011)^{13}\) have ranks \(122167958641\to157073089682\). Both distances are 13: the weights differ by 13 and the displayed alignment attains it. The predecessor is a proper power of the primitive weight-one root `001`. This is the terminal \(A^q\to B^q\) step, not a counterexample. The reduction supports the conjecture but does not settle it at untested base lengths.
