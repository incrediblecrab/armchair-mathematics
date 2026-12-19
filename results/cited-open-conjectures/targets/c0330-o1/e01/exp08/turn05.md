REPORT:

**The four-block partial join cannot give a counterexample, for any block sizes.** This includes boundary cases with empty cells. A necessary condition for saturation already forces too few missing edges; testing path supports after repair is unnecessary.

Write \(m=n-s\), \(x=|X|\), \(y=|Y|\), \(a_i=|A_i|\), \(b_i=|B_i|\), \(A=\sum_i a_i\), and \(B=\sum_i b_i\). The missing-edge count is \(D=xA+yB+\sum_i a_ib_i\). Every edge of \(K_s\vee P_k\) lies in a \(K_{s+2}\). Thus every missing edge \(uv\) needs an \(s\)-clique in its **original** common neighborhood: at most \(m\) vertices can be excluded from that clique.

This gives a uniform bound **\(D\le m^2/3\)**. Set \(p=\min(x,A)+\min(y,B)\). For an \(X\)–\(A_i\) repair, the common clique excludes all of \(X\) and \(A\), and cannot meet both \(Y\) and \(B\). Hence \(m\ge x+A+\min(y,B)=p+\max(x,A)\) whenever \(xA>0\). The symmetric inequality holds whenever \(yB>0\), so \(xA+yB\le p(m-p)\).

For indices with \(a_ib_i>0\), let \(U=\sum_i\min(a_i,b_i)\) and \(H=\max_i\max(a_i,b_i)\), taking both as zero if there are no such indices. A diagonal repair at an index attaining \(H\) excludes \(X,Y,A_i,B_i\), and the common clique must omit at least the smaller cell of every other pair. Thus \(m\ge x+y+U+H\) when a diagonal repair exists. Since \(p\le x+y\), we get \(\sum_i a_ib_i\le UH\le(m-p)^2/4\). Consequently
\[
D\le p(m-p)+\frac{(m-p)^2}{4}
=\frac{m^2}{3}-\frac34\left(p-\frac m3\right)^2.
\]
For \(m\ge9\), this rules out strict surplus: Theorem 2.1 gives \(\binom m2-\operatorname{sat}(m,P_k)\ge (m-1)(m-2)/2\ge m^2/3\).

For the remaining \(m\), the exact enumeration gave:

| \(m\) | Reduced templates passing the common-clique test | Maximum \(D\) | Minimum conjectured missing edges over admissible \(k\) |
|---:|---:|---:|---:|
| 3 | 15 | 2 | 2 |
| 4 | 64 | 4 | 4 |
| 5 | 227 | 6 | 6 |
| 6 | 717 | 9 | 10 |
| 7 | 2,001 | 12 | 15 |
| 8 | 5,096 | 16 | 22 |

The enumeration removes complement-isolated cells, which change neither \(D\) nor the number of vertices excluded by a repair. Every remaining cell has size at most \(m\): its entire cell is excluded for an incident repair. Thus enumerating sizes \(0,\ldots,m\), up to simultaneous index permutations, covers arbitrarily large original templates at each listed \(m\).

Equality in the missing-edge test occurs for \(m=3,4,5\), but the required **strict** surplus never occurs. This rules out the hypothesis, not the general conjecture.
