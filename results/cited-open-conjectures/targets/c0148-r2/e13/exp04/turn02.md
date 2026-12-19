REPORT:

No counterexample was found in the equal-row family. For \(\mu=(3m-2,2)\), \(k=-2(3m-2)\), and \(\lambda=(m,m,m)\), I checked every degree \(0\le d\le D\) for \(m=2,\ldots,24,32,48,64\). The exact signed Schur coefficients were **236,898 positive, 35,640 zero, and none negative**.

The extraction accounts for the tied rows explicitly. Write \(S_\nu=s_{\nu'}(Y)\), where \(Y=(1,q,\ldots,q^{h-1})\). There is only one first removal, and the two possible second removals give different skew factors:
\[
B_0=S_{(m,m,m)},\qquad B_1=S_{(m,m,m-1)}e_1(Y),\qquad
B_2=S_{(m,m,m-2)}e_2(Y)+S_{(m,m-1,m-1)}h_2(Y).
\]
Using \(N_p(d)=[q^d]U_pB_p\) from the stated (5.1) reduction, one reproducible central value is \((\mu,k,\lambda,d)=((4,2),-8,(2,2,2),32)\): the coefficient is \(364854-419102+165024=\mathbf{110776}\).

The table gives the **exact floor** of \(10^6(N_0-N_1+N_2)/N_0\) at \(d=\lfloor D/2+za^{3/2}\rfloor\), with \(a=3m-2\). The predicted limit on this scale is \(160000\).

| \(m\) | \(z=0\) | \(z=-1/2\) | \(z=-1\) |
|---:|---:|---:|---:|
| 2 | 303617 | 316549 | 353359 |
| 8 | 189552 | 194572 | 210206 |
| 24 | 169440 | 171308 | 176997 |
| 64 | 163493 | 164221 | 166414 |

The hook-content product also gives the exact degree variance of the normalized \(N_0\) distribution: \((22a^3+113a^2+75a-6)/72\), so its variance divided by \(a^3\) tends to \(11/36\). With \(L=3/5\), the supplied fixed-\(z\) estimate gives a surviving fraction \((1-L)^2=4/25\), consistent with the coefficient data. This family works as a positivity control, not as evidence against Wilson’s conjecture.
