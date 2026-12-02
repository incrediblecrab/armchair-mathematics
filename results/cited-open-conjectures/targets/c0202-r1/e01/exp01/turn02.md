REPORT:
**The \(n=8\) hypothesis is true, but the pair is not a counterexample to the paper.** Enumerating all 256 BRGC words gives `00010001` and `00110011` as entries 16 and 17 of \(D_8\), at first-occurrence ranks 30 and 34. The intervening words at ranks 31, 32, and 33 are `00010000`, `00110000`, and `00110001`; rotating each left by four gives a word of rank 1, 2, and 29, respectively. Thus none starts a new necklace.

The minimum rotational Hamming distance is exactly **2**: the weights are 2 and 4, and the displayed words differ only at positions 3 and 7.

The predecessor `00010001` is `(0001)²`. Its root `0001` has odd weight, is primitive because it has just one `1`, and is first among its rotations (ranks 1, 3, 7, 15). The jump therefore occurs immediately after a power of an odd prime word, exactly the allowed exception. It refutes only exception-free adjacency for all lengths; Conjecture 1 is restricted to prime \(n\), so \(n=8\) is outside its domain.
