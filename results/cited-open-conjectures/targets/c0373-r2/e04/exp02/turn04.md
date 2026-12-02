REPORT:

**No counterexample.** For every integer \(n\ge1281\), none of the 16 sites \(k=n-d\), \(9\le d\le24\), can be negative in the first iterate that has a negative entry. The fixed-defect hypothesis is certified over its full proposed range. This favors Conjecture 1.2 but does not certify any additional whole row.

Writing \(F_{j,d}(n)=(L^jP_n)_{n-d}\) and \(H_d=3F_{T,d}^2-8F_{T,d-1}F_{T,d+1}\), **all 108,007 Newton coefficients at \(n=1281\) were strictly positive**:

| Defect \(d\) | Depth \(T\) | Coefficients of \(F_{0,d},\ldots,F_{T,d}\) | Coefficients of \(H_d\) |
|---|---:|---:|---:|
| 9 | 4 | 563 | 577 |
| 10–16 | 5 | 11,508 | 11,655 |
| 17–24 | 6 | 41,712 | 41,992 |

To rebuild the certificate, for each \(|e-d|\le T+1\) compute \(P_{n,n-e}\) by summing squared hook-length dimensions of shapes \((n-e,\mu)\) over \(\mu\vdash e\). Interpolate at \(n=2e,\ldots,4e\): each dimension is polynomial of degree \(e\) for \(n\ge2e\), so the squared sum has degree at most \(2e\). Apply the paper’s \(L\) recurrence. For each resulting polynomial \(G\), compute \(\Delta^rG(1281)\) through degree bound \(2^{j+1}d\) for \(F_{j,d}\), or \(2^{T+2}d\) for \(H_d\). Every difference through the bound was positive, and the next was zero. Newton’s formula therefore gives \(G(1281+s)>0\) for every integer \(s\ge0\), not just the interpolation samples.

The central iterates are thus positive through \(T\), and \(H_d>0\) puts the terminal neighbor ratio \(q=F_{T,d-1}F_{T,d+1}/F_{T,d}^2\) below \(3/8\). At \(n=1281\), the largest terminal ratio among the tested defects was at \(d=9\), with \(\lfloor10^{12}q\rfloor=205821733072\). While the row remains nonnegative, the central entry at the next step stays positive; if that next row is also nonnegative, its ratio is at most \((q/(1-q))^2\le9/25<3/8\). This excludes a first failure at these sites at every later depth, without assuming the other sites are safe.
