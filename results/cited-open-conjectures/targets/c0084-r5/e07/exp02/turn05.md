REPORT:

**No counterexample.** Lowering the top inside the original \(E_8/D_7\) fibers never removed the old positive eligible neighbor at a zero-defect base. Left saturation did neutralize the seed’s old neighbor, but then either another eligible neighbor was positive or the entire interval had zero defect.

I used \(J=D_R(x)\cap D_R(w)\) and counted all 120 left reflection labels. The two unsaturated searches overlap, so their counts are reported separately.

| Endpoint perturbation | Comparable pairs | Zero-defect bases | Positive eligible neighbors at those bases |
|---|---:|---:|---|
| Split each endpoint into 14 maxima for \(D-\{8\}\), with \(w<U\) | 26,799 | 6,332 | Exactly one in 1,032 cases; exactly two in 5,300 |
| \(x=Xa,\ w=Ub\), with \(\ell(a)\le2,\ 1\le\ell(b)\le2\) | 152,859 | 14,453 | One to nine; the old reflection label survived in every case |

In all 6,332 zero-base splits, the base and its old reflection product lost **exactly the same number of labels**, namely \(\ell(U)-\ell(w)\). Their defects therefore remained \(0\) and \(1\), respectively.

**Explicit saturated near miss.** Use the log’s numbering, set \(X=w_0(D)\), \(U=(34562453413245676543245613452431)X\), and take \(x=X,\ w=s_1Us_3\). Here \(\ell(x)=42\), \(d_w(x)=\ell(w)=74\), and \(J=\{2,4,5,6,7,8\}\). Of the 32 upward products below \(w\), 20 had positive defect. A direct full-group subword count gave this **complete** eligible list, with left roots in simple-root coordinates:

| Left root \(\beta\) | \(d_w(s_\beta x)\) |
|---|---:|
| \((1,0,0,0,0,0,0,0)\) | 74 |
| \((1,1,1,1,0,0,0,0)\) | **75** |
| \((1,2,2,3,2,1,0,0)\) | 74 |

Thus \(s_1x\) was neutralized as intended, but the middle root supplied a replacement. For \(w=s_1Us_7\), no replacement survived: all **729** right \(W_J\)-cosets meeting \([X,w]\) had degree 74, so there was no positive witness either. The proposed first choice \(s_1Us_8\) was incomparable with \(X\). All comparable saturated drops of length two or three already had base defect \(1\) or \(2\), respectively.

The specified lowering hypothesis is exhausted. The evidence favors the assertion in these families; it does not prove it in general.
