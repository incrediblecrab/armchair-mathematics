REPORT:

**The conjecture is false.** Let \(U=BWW\), \(V=BBWW\), and \(P=(UV)^2(VU)^2\). Its 28 rotations are distinct, so \(P\) is primitive. The reduced denominator of \(H_P\) has degree **21**, not 28.

**Exact certificate.** Set \(u=x^2+2x^3\), \(v=x^2+2x^3+3x^4\), and \(Q=(1-uv)(1+(uv)^2)\). Then \(H_P=N/Q\), where the coefficients of \(N\), in ascending degree order, are
```text
[28, 12, 27, 43, 43, -9, -85, -93, 35, 230, 1031, 2684,
 4887, 6966, 8369, 7999, 3606, -5587, -13800, -13846,
 -6052, 1112, 2112, 288]
```
Exact polynomial arithmetic gives \(\deg N=23\), \(\deg Q=21\), and \(\gcd(N,Q)=1\).

**How the certificate was computed.** The height scan gave stop/return pairs \((1+x+x^2,u)\) for \(U\) and \((1+2x+3x^2+3x^3,v)\) for \(V\). Independently of these pairs, I counted reverse histories through depth 84 from all 28 staircase roots of \(P^{86}\), using the paper’s reverse move. Proposition 4.4 gives stabilization through this depth.

For reproduction, each root has positive rows \(n-i+b_i\), where \(n=28\cdot86\) and \(b_i\) are the rotated bits repeated 86 times. With root length \(\ell\), the first chosen original height must be at least \(\ell-1\); each subsequent height can drop by at most two. Newly created rows are too short to play through depth 84. Scan heights downward from \(n\) to \(n-168\). If a word uses \(a,b\) copies at heights \(h+2,h+1\), respectively, there are \(s=a+b+\mathbf1_{h\ge\ell-1}\) slots for inserting runs of \(h\). Inserting \(t>0\) copies, up to the root multiplicity, has weight \(\binom{s+t-1}{t}\) when \(s>0\); skipping has weight one. Summed over roots, the depth-\(d\) count is cumulative because each endpoint has a unique \(d\)-th forward image. First differences therefore give exact level counts.

The resulting \(H_P\) starts with coefficients \(28,12,27,43,71,115,186,310,511\). Multiplying through degree 84 gave the displayed \(N\), with **every coefficient from degree 24 through 84 zero**. This proves the identity rather than merely fitting a recurrence: by Theorem 1.2, write \(H_P=M/R\) with \(\deg M\le56\), \(\deg R\le28\), and \(R(0)\ne0\). Then \(QM-RN\) vanishes through degree 84 but has degree at most \(\max(21+56,28+23)=77\), so it is identically zero.
