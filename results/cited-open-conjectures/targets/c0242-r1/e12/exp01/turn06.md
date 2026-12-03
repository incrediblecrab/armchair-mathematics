REPORT:

**No counterexample exists for \(8256\le n\le8261\): the exact search excludes every nonconstant Boolean profile with deficit at least four on these six rows.** Together with the prior log, this extends the continuous exclusion to \(8230\le n\le8261\), not to all \(n\).

After normalizing \(F(0)=0\), only the all-zero end assignment survived through prime 8147 on each row. At \(n=8256,8257\), the ties fixed the entire block \([4127,n-4127]\). On each of the other four rows, exactly one of its 16 completions passed all four \(W_s\bmod 4127\): all zeros. The join at 4111 then retained exactly one of the \(2^{32}\) flank assignments per row, again all zeros.

| Prime-join result | 8256 | 8257 | 8258 | 8259 | 8260 | 8261 |
|---|---:|---:|---:|---:|---:|---:|
| Matches at 3889 | 1421 | 1252 | 1268 | 1227 | 1420 | 1373 |
| Matches after 7759 | 1 | 1 | 1 | 1 | 1 | 1 |
| Matches at 3137 | 69 | 51 | 45 | 45 | 80 | 66 |
| Nonconstant-block branches tested at 3121 | 68 | 50 | 44 | 44 | 79 | 65 |
| Matches among those branches | 0 | 0 | 0 | 0 | 0 | 0 |

Exactly one branch per row had a constant block on \([3137,N-3137]\), where \(N\) is the largest odd integer at most \(n\). With \(T=3136\), the worst exact cancellation bound was \(B(8255,3136)=31154666480/31712137983<1\). Thus a first nonzero reflected pair outside the zero block cannot be canceled while \(M_0=M_1=0\). This forces the odd prefix to be zero; on an even row, the degree bound forces the omitted endpoint to be zero too.

The central-block hypothesis worked as an exclusion method. The block at 3137 was **not** forced constant by that join alone; the separate test at 3121 eliminated every remaining branch.
