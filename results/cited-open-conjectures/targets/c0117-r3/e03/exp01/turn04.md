REPORT:

**No counterexample exists in degrees \(d\le 20\), for any \(1\le m\le n\)** (with \(P_0=1\)). The fixed-degree cutoff hypothesis works: degrees \(4\) through \(20\) were certified without an upper bound on permutation size. The finite remainders contained **240,795 positive coefficients, 525 zeros, and no negatives**. Every zero in those remainders had \(d\ge m+n\). This supports Conjecture 1.3 but does not settle it in all degrees.

**Exact certificate parameters.** Write \(F_k(s)=\#\{\pi\in S_s:\operatorname{LIS}(\pi)\le k\}\), \(A_k(s)=F_k(s)-F_{k-1}(s)\), and \(H_s=F_k(s)F_k(s+2)-F_k(s+1)^2\). All counts were computed with integer arithmetic from Gessel’s determinant. Here \(u\) is the moment anchor, \(s\) satisfies the requested absolute bound, and \(T\) starts the small-\(m\) tail for degree \(d=k+1\).

```text
 k     u      s     T        k      u       s      T
 2     6     10     –       11    818    3556    300
 3    13     44    10       12   1069   15709    393
 4    34    120    20       13   1367   20477    504
 5    70    258    35       14   1716   26188    633
 6   124    478    54       15   2119   32899    784
 7   202    801    77       16   2581   40693    956
 8   306   1248   110       17   3106   49652   1152
 9   441   1841   160       18   3698   59930   1372
10   610   2603   222       19   4360   71582   1620
```

**Why the certificate covers infinitely many sizes.** Put \(L=k^2(k-1)^2\) and \(C=k^4+(k-1)^4\). At every listed \(u\), the exact tests gave
\[
H_u>C F_k(u)F_{k-1}(u),\qquad H_{u+1}>L H_u.
\]
The moment representation makes \(H\) log-convex, while \(F_k(v)F_{k-1}(v)\) grows by at most \(L\) per step. Thus the first inequality persists. Its right side bounds the two negative cross terms in the determinant for \(A_k\), proving \(A_k(v)A_k(v+2)>A_k(v+1)^2\) for \(v\ge u\). The listed \(s\) also satisfy \(H_s>C L^s\) and \(H_{s+1}\ge L H_s\); for \(k\ge12\) the absolute bound was certified by propagating the exact ratio at \(u\).

Checking the determinants below \(u\) gave the successive-ratio cutoff \(c_k=2k\) for \(2\le k\le9\), and \(c_k=2k-1\) for \(10\le k\le19\). For degree \(d=k+1\), put \(M=c_k\). If \(m\ge M+1\), pair the splits \((i,j)\) and \((j,i)\), with \(i+j=d\). Writing \(S=m+n\), the function
\[
v\longmapsto A_i(v)A_j(S-v)+A_j(v)A_i(S-v)
\]
is symmetric and convex on \([m-1,n+1]\): each product is log-convex there. Its value at \(m-1\) is therefore at least its value at \(m\). This proves nonnegativity of the **paired** contribution without assuming either ordered split is nonnegative.

For \(2\le m\le M\), the exact tail tests at \(T\) were
\[
A_k(T+1)\ge (k-1)^2A_k(T),\qquad
A_k(T+1)-A_k(T)>\sum_{j=1}^{k-1}A_{d-j}(M)A_j(T).
\]
The sum bounds all remaining losses, since prepending the largest entry preserves LIS and hence \(A_i(m)\le A_i(M)\). Beyond \(T\), the leading increment grows by at least \((k-1)^2\) per step, whereas each lower column grows by at most that factor: its ratios are nondecreasing and \(A_j(n)\le j^{2n}\). For example, at \(d=4\), \(M=6\), \(T=10\), the increment is exactly \(3{,}134{,}710\), against a loss bound of \(2{,}200{,}526\). The finite counts above come from summing **every ordered split** for \(2\le m\le M,\ m\le n<T\).

The method is promising beyond the table for a precise reason: the moment measure for \(H\) has support supremum \(k^4>L\), so an absolute-bound witness eventually exists for every fixed \(k\). Likewise \(A_k(n)^{1/n}\to k^2>(k-1)^2\), so the small-\(m\) tail test eventually succeeds. This reduces **each specified degree** to a finite exact counterexample search; it does not imply that every such finite search will pass.
