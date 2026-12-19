REPORT:

**No counterexample exists in the proposed family.** Every length-85 sequence on an affinely spanning eight-point support in \(C_9^5\) has \(N_{45}>0\), for every choice of multiplicities.

Write \(m_i=9b_i+c_i\), with \(0\le c_i\le8\). At most two whole blocks would leave at least 67 residual copies, exceeding the capacity of 64. If there are at least four blocks, set four aside. The remaining 49 terms reach \(D(C_9^6)=49\) after tagging, so they contain a zero sum of length \(9j\) for \(1\le j\le5\). Restoring \(5-j\) blocks gives length 45. Thus only \(\sum b_i=3\) needed computation, in which case \(\sum(8-c_i)=6\).

The exact search found a witness **independent of the block allocation**. For a tagged-kernel matrix \(W\), it sufficed to find \(z\) such that \(x=[Wz]_9\) satisfies \(x_i\le c_i\) and \(\sum x_i\in\{18,27,36,45\}\). These counts select a zero sum from the residual copies alone; adding zero to three whole blocks gives an indexed 45-term zero sum.

The nine tests \(z=3v\) settled **92,197 of 92,664** reduction-orbit/deficit cases. The 467 misses reduced by symmetry to 47 classes. Fixing two independent kernel rows and imposing row sum zero left \(9^5\) normalized lifts per class. **All 2,775,303 lifts had a witness.** The minimum was exactly one witnessing \(z\), attained by six lifts; none required borrowing from a block to meet a residual cap.

The eight-point obstruction is therefore ruled out at \(q=9,\ k=r=5\). This supports Conjecture 1.1 on that family, not on arbitrary supports.
