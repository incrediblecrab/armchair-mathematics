REPORT:

**No counterexample: all 60 full coefficient differences were strictly positive.** At every tested degree, each of the two highest short-width splits had a positive surplus. The remaining splits had a negative combined contribution only once, and it did not reverse the sign. The crossover hypothesis fails in the specified range; this favors Conjecture 1.3 without proving it.

I used the paper’s short rows and the exact hook-length sum \(A(s,k)=\sum_{\lambda\vdash s,\,\lambda_1=k}(f^\lambda)^2\) for the long rows. For each of the 20 pairs, exact cross-multiplication gave a unique minimizing \(t\). I tested \(t-1,t,t+1\) by full convolution. Writing \(R=[x^{m+t}]P_mP_n\) and \(D=[x^{m+t}]P_{m-1}P_{n+1}-R\), the smallest relative surplus increased with \(m\):

| \(m\) | Minimizing \(t\), in order \(e=-2,-1,0,1,2\) | \(\lfloor 10^6\min(D/R)\rfloor\) |
|---:|:---|---:|
| 8 | 30, 30, 31, 31, 31 | 876022 |
| 9 | 39, 39, 40, 40, 41 | 979358 |
| 10 | 49, 50, 50, 51, 51 | 1057503 |
| 11 | 61, 62, 62, 63, 63 | 1096239 |

The sole negative remainder occurred at \((m,n,t)=(8,47,31)\), also the minimum of both \(D\) and \(D/R\). The splits below the top two contributed \(-76009528287386916816132735676465312\) in total. With **all** splits included, the exact difference was
\[
\begin{aligned}
[x^{39}](P_7P_{48}-P_8P_{47})
&=66296611956304574645180495332384861562\\
&\quad-35338916134603358468855682782902679550\\
&=30957695821701216176324812549482182012>0.
\end{aligned}
\]
