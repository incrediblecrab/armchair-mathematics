REPORT:

**No counterexample was found.** On \(\operatorname{Tr}_4(AG(3,2))\), the joint cycle–Hamming search found **137,579** integral big and nef classes below the maximum-spanning-tree bound for a nef lift. The minimum of \(Q=-\chi_M([L_D^{-1}])\) was **11**. Of these classes, 136,712 had plane weights that neither the Hamming type nor the cycle-edge count alone could describe. Their minimum was also 11, rising to 64 when the cycle coefficient was at least 2.

**The joint minimum is reproducible.** Label the points \(0,\ldots,7\) in binary, with cycle adjacency modulo 8. Write \(D=a\alpha-\sum_L b_Lx_L-\sum_H p_Hx_H\) for pairs \(L\) and affine planes \(H\). Take \(a=8\) and \(b_{ij}=\mathbf1_{i,j\text{ cycle-adjacent}}+\mathbf1_{i\mathbin{\mathrm{xor}}j=7}\). In the following table, `123` means the plane's three nonzero XOR directions are \(1,2,3\); the weight applies to both translates.

| Direction triple | `123` | `145` | `167` | `246` | `257` | `347` | `356` |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(p_H\) | 3 | 4 | 3 | 0 | 3 | 4 | 1 |

For the flag interval test, unit point weights certify the empty flag. At every point, weights \((2,1,1,1,1,0,2)\) in XOR-direction order \(1,\ldots,7\) certify the point-to-top interval and sum to 8. The required within-plane lower bounds, taking the maximum over both translates and the bottom-to-plane and point-to-plane tests, are \((2,2,3,0,3,4,1)\) in table order. The largest pair-to-top lower bound on \(a\) is 8. Thus the class is nef, although its maximum spanning tree has weight 9.

For the exact numerical check, set \(k=(n-2)/2\) and \(S_L=\sum_{H\supset L}p_H\). The rank-four blowup computation in (1.3), first at the plane-flat points and then along the strict pair-flat lines, gives
\[
\begin{aligned}
V=\deg D^3&=a^3-\sum_Hp_H^3-\sum_L\bigl[3(a-S_L)b_L^2+2(k-1)b_L^3\bigr],\\
Q&=\binom{a-1}{3}-\sum_H\binom{p_H}{3}
-\sum_L\left[(a+2k-3-S_L)\binom{b_L}{2}+2(k-1)\binom{b_L}{3}\right].
\end{aligned}
\]
For the displayed class, \(V=512-420-3(8\cdot16-156)-4\cdot24=\mathbf{80}\) and \(Q=35-22-2=\mathbf{11}\). The two proposed unit-weight controls give \((V,Q)=(72,10)\) for the cycle and \((56,10)\) for the cube: distinct volumes, not distinct sign signals.

The joint search used \(a\le20\), cycle coefficient \(1\le c\le3\), nonconstant Hamming weights in \(\{0,1,2,3\}^3\), and all feasible joint plane weights with \(a\) below the tree bound. The separate exact searches also found no negative value:

| Search | Bounds | Big and nef tuples | Minimum \(Q\) below tree bound |
|---|---|---:|---:|
| Hamming, \(n=8\) | \(a\le36,\ b\le4,\ p\le12\) | 553,355 | 4 |
| Cycle, \(n=8\) | \(a\le60,\ c\le10\) | 18,356,591 | 4 |
| Hamming, \(n=16\) | \(a\le32\) | 3,552,131 | 56 |
| Hamming, \(n=32\) | \(a\le32\) | 5,339,300 | 455 |

For cycles at \(n=16,32,64\), \(1\le c\le12\), and \(a<(n-1)c\), even **relaxing** the point-to-top tests gave positive lower bounds \(35,455,4495\), respectively. Combining the symmetries exposed genuinely new divisors but did not move the signed Euler characteristic toward a violation. This hypothesis looks unpromising in the tested ranges; the computation does not settle the conjecture outside them.
