REPORT:

**No counterexample was detected.** All 288 specified triples passed the exact tests \(M_0,M_2,M_4\ge 0\) and \(\Delta=M_0M_4-M_2^2\ge 0\). In 274 cases \(\Delta>0\); in the other 14, all three moments were zero.

| \(\mu\) | \(k\) | \(\lambda\) tested | \(\Delta>0\) | All three moments zero | Minimum \(M_0M_4/M_2^2\) for \(M_2>0\) |
|---|---:|---:|---:|---:|---:|
| \((5,4,2,1)\) | 3 | 43 | 37 | 6 | \(47814/17405\) |
| \((5,4,2,1)\) | 4 | 43 | 42 | 1 | \(16521033/6017045\) |
| \((5,4,2,1)\) | 5 | 43 | 43 | 0 | \(513224/186245\) |
| \((5,4,3,1)\) | 3 | 53 | 47 | 6 | \(237952/85805\) |
| \((5,4,3,1)\) | 4 | 53 | 52 | 1 | \(1306962/471245\) |
| \((5,4,3,1)\) | 5 | 53 | 53 | 0 | \(11867256/4259645\) |

The computation used the Schur Gram matrix from (2.1), solved the monic orthogonality equations in exact rational arithmetic through \(u^4\), and multiplied by \(e^{-Du/2}\prod_c[h_c]_{e^u}\) from (1.1). The smallest defined ratio occurred at \(\mu=(5,4,2,1)\), \(k=4\), \(\lambda=(5,1^7)\). With \(D=97\), its exact moments were
\[
(M_0,M_2,M_4)=(1741824000,\;159231744000,\;39967683033600),
\]
giving \(\Delta=44261921235035750400000>0\).

The proposed fourth-moment obstruction is therefore ruled out for this family. The results are consistent with Schur positivity, but passing the test does not prove it, and three zero moments do not establish that the full coefficient vanishes.
