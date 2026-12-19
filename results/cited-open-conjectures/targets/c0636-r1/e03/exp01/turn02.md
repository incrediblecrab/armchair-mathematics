REPORT:

**The block bound certifies \(u_k>0\) throughout \(I=[T-\lfloor\sigma\rfloor,T]\) for every \(n=3,\ldots,80\). It fails for \(n=1,2\), but both \(u_k\) and \(p_k=[q^k]P_n\) are strictly positive throughout those two bands. No counterexample was found.**

I computed the exact margin
\[
M_n=2\min_{k\in I}h_{k+\ell}-\ell(\ell+1)V_{T+\ell-1}.
\]
The minimum was attained at \(k=T\) in **all 80 cases**. The two failures were:

| \(n\) | \(I\) | Exact \(M_n\) | Minimum \(u_k\) on \(I\) | Minimum \(p_k\) on \(I\) |
|---:|---:|---:|---:|---:|
| 1 | \([35,52]\) | \(-3170\) | \(6\) at \(k=52\) | \(14\) at \(k=35\) |
| 2 | \([177,227]\) | \(-36770292\) | \(160517\) at \(k=227\) | \(669019\) at \(k=177\) |

For a passing example, \(M_5=67053540175829934970216\). The penalty as a fraction of \(2h_{T+\ell}\) decreased strictly over \(n=3,\ldots,80\): its floor in parts per million went from \(57299\) to \(16986\).

**How far the certificate extends.** Each entry below is the smallest \(F\) such that the **same fixed penalty** \(\ell(\ell+1)V_{T+\ell-1}\) certifies every \(k\in[F,T]\). Entries are in increasing order of \(n\) within each row.

| \(n\) | Exact left endpoints \(F\) |
|---|---|
| 3–10 | 244, 503, 860, 1318, 1878, 2542, 3312, 4187 |
| 11–20 | 5169, 6259, 7458, 8765, 10182, 11709, 13346, 15094, 16953, 18924 |
| 21–30 | 21006, 23201, 25507, 27927, 30459, 33104, 35862, 38734, 41719, 44819 |
| 31–40 | 48032, 51359, 54801, 58357, 62027, 65812, 69713, 73728, 77858, 82103 |
| 41–50 | 86464, 90940, 95532, 100239, 105062, 110001, 115055, 120226, 125513, 130916 |
| 51–60 | 136435, 142070, 147822, 153690, 159675, 165777, 171995, 178330, 184781, 191350 |
| 61–70 | 198036, 204838, 211758, 218794, 225948, 233219, 240607, 248113, 255736, 263477 |
| 71–80 | 271334, 279310, 287403, 295614, 303942, 312388, 320952, 329633, 338433, 347350 |

Using the pointwise penalty \(V_{k+\ell-1}\) extends the certificate further. At \(n=80\), the requested band starts at \(386351\); the fixed penalty certifies \([347350,399002]\), and the pointwise penalty certifies \([77422,399002]\). Neither penalty certifies \(k=T\) for \(n=1,2\).

For the exact coefficient check, I generated \(g_t\) from the Gaussian product, formed \(h_t=g_t-g_{t-1}\) and \(C_t=h_t-h_{t-1}\), and included the \(r=-1\) contribution \(C_0=1\) in \(V\). Independently of the margin’s sign, I evaluated \(u_k=C_k+u_{k-(2m-1)}\) and \(p_k=u_k+p_{k-(3m-1)}\), with negative indices zero. Across all **10,827,240** tested pairs \((n,k)\) with \(1\le n\le80\) and \(0\le k\le T\), the only negative \(p_k\) was \(p_1=-1\) for each \(n\). Reciprocity settles the other half of each tested polynomial. The bound is promising for central positivity; these computations do not establish it for untested \(n\).
