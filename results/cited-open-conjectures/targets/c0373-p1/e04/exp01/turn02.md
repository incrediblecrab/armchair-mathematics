REPORT:
**No counterexample and no increase in \(q\).** Across six windows, all **3,072** comparisons certified \(q_{t+1,k}<q_{t,k}\), and all **3,264** tested entries of \(L^d(P_n)\), \(1\le d\le16\), were strictly positive. No interval was inconclusive.

Let \(R=q_{t+1,k}/q_{t,k}\). The closest approach to an increase was in the \(n=16384,\ c=1448\) window, at the first transition near its right edge (\(k=1471\)). The exact bound on the overall maximum was
\[
\frac{998554339}{10^9}\ \le\ \max R\ <\ \frac{998554340}{10^9}.
\]

| \(n\) | Window centers \(c\), in order | \(\lfloor10^9\max R\rfloor\) per window |
|---:|---|---|
| 4096 | 256, 384, 512 | 991759582, 994584253, 995886192 |
| 16384 | 512, 768, 1448 | 995705055, 997272020, 998554339 |

Every window had its largest amplification at \(t=0\). At the final transition, \(t=15\), every tested ratio satisfied \(0<R<10^{-9}\).

The occupancy sum matched direct RSK shape enumeration for all 300 pairs \(1\le k\le n\le24\). In 121 cases \(S>P_{n,k}\), so using \(S\) as the exact LIS count would have been incorrect. For the large rows, the computation instead enclosed the true counts in \([\max(0,S-E),S]\) on \(c-25,\ldots,c+25\), propagated outward-rounded integer bounds through \(L\), trimmed one site per side per step, and compared ratios by integer cross-multiplication. This rules out the proposed increase in the tested windows through depth 16. The evidence favors Conjecture 1.2 but does not certify either complete row or all depths.
