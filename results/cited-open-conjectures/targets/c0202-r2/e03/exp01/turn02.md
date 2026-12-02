REPORT:

**The periodic control is confirmed, but it does not refute the conjecture.** I tested all 42 pairs with \(L\in\{3,5,7,9,11,15,21,31,41\}\), \(q\) an odd prime, and \(qL\le125\). In every case \(D^q,A^q\) were consecutive first-occurrence words, both proposed offset formulas held exactly, and the minimum rotation distance was \(q\). The predecessor is an allowed exception: \(D\) is primitive because its length is odd and it contains exactly two zeros, so \(D^q\) has repetition exponent exactly \(q\).

**Exact certificate beyond length 37:** take \(L=3,\ q=17,\ n=51\), so \(x=(001)^{17}\) and \(y=(011)^{17}\). Minimizing prefix-parity rank over all rotations gave \(r=500399958596721\) and \(s=643371375338642\), attained by the displayed words. Counting necklaces with minimum rank at least \(T\) by cyclic forbidden-factor avoidance gave
\[
H(r+1)=H(s)=892893262.
\]
Thus there is no intervening first occurrence. The weights are 17 and 34, and the displayed words differ in exactly 17 positions, so no rotation can improve that distance.

The consecutiveness argument also works for **every** parameter in the hypothesis. Write \(a=\operatorname{rk}(A)\), so \(\operatorname{rk}(D)=a-1\). If a necklace has minimum rank at least \(\operatorname{rk}(D^q)\), every cyclic length-\(L\) block has rank at least \(a-1\). If a block is \(D\), its odd weight reverses the rank comparison on the next block: comparison with \(D^q\) forces that next block to have rank **at most** \(a-1\). It must therefore be \(D\), and iteration forces \(D^q\). Otherwise every block has rank at least \(a\); since equality means \(A\) and \(A\) has even weight, the first aligned block unequal to \(A\) ranks the rotation above \(A^q\). Both endpoints are canonical: \(A\) has only one zero, and the other zero-start rotation of \(D\) loses on the first two parity digits for \(L=3\), or the first three for \(L\ge5\).

Thus the graph distance grows exactly as \(n/L\) at fixed \(L\). At fixed \(q\), the offsets have the same leading term but differ by \(j-i=2aV>0\). This family gives arbitrarily large, exactly certified **exceptional** jumps, not a nonexceptional counterexample.
