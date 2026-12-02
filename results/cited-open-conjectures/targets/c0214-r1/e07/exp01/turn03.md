REPORT:

**No negative linear coefficient exists in the proposed family.** For \(\lambda(n)=(9+n,8,6,5,3,2,1)\) and all twelve choices of \(\mu=(u,v,w)\), the coefficient \(L_\mu(n)=[t]\,|\mathrm{ShPP}_{\lambda(n)/\mu}(t-1)|\) is strictly positive for every integer \(n\ge2\). It decreases to zero as \(5760/n^7\) in every case. This rules out the proposed linear-coefficient counterexample, not a negative higher coefficient or a counterexample elsewhere.

The exact certificate is a sum with positive terms:
\[
L_\mu(n)=\sum_{i=0}^{5}
\frac{b_i(11-i)!}{\displaystyle\prod_{a=6+i}^{17}(n+a)}.
\]
Each table entry gives \((b_0,\ldots,b_5)\).

| \((v,w)\) | \(u=5\) | \(u=6\) | \(u=7\) |
|---|---|---|---|
| \((3,1)\) | \((1,9,36,138,64,8)\) | \((1,9,46,128,64,8)\) | \((1,9,63,111,64,8)\) |
| \((3,2)\) | \((2,14,44,128,60,8)\) | \((2,14,52,120,60,8)\) | \((2,14,66,106,60,8)\) |
| \((4,1)\) | \((1,12,45,129,61,8)\) | \((1,12,52,122,61,8)\) | \((1,12,66,108,61,8)\) |
| \((4,2)\) | \((2,16,50,122,58,8)\) | \((2,16,56,116,58,8)\) | \((2,16,68,104,58,8)\) |

To reproduce the certificate, enumerate strict chains from the empty ideal to the full ideal of the \(n=0\) core, ordered by the paper’s row and column inequalities. Count each \(k\)-step chain in \(c(k,j)\) when \((1,9)\) first enters at step \(j\). The computed polynomial identity is
\[
\sum_{k,j}(-1)^{k-1}c(k,j)\binom{k-1}{j-1}x^{k-j}(1-x)^{j-1}
=\sum_{i=0}^5 b_i x^{5+i}(1-x)^{11-i}.
\]
Multiplying by \(x^n\) and integrating from \(0\) to \(1\) gives the marked-chain formula for \(L_\mu(n)\) on the left and the positive certificate on the right. Thus the sign for unbounded \(n\) follows without extrapolation.

At \(n=2\), independent strict-chain counts on the extended diagrams agreed in every case. The smallest \(L_\mu(2)\) was \(347/1021020\) at \(\mu=(7,4,2)\); the largest was \(80537/232792560\) at \(\mu=(5,3,1)\).
