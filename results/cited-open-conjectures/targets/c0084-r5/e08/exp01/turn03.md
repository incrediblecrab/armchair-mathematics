REPORT:

No counterexample exists for the proposed family \(w=w_0s_2s_4s_6\), \(J=S\setminus\{s_2,s_4,s_6\}\), in any even \(D_n\) with \(n\ge8\). The three-cut hypothesis is exhausted; the general parabolic assertion remains open from this computation.

A zero-defect base is **decisive** if some point in \([x,w]\) has positive defect. In the two requested ranks, I marked decisive bases by Bruhat-cover propagation and tested every actual upward reflection product for eligibility, without replacing products by coset representatives.

| Type | \(\ell(w)\) | Zero bases | Decisive | With 1 positive eligible neighbor | With 2 |
|---|---:|---:|---:|---:|---:|
| \(D_8\) | 53 | 336 | 48 | 24 | 24 |
| \(D_{10}\) | 87 | 624 | 48 | 24 | 24 |

In each rank, **every decisive base already had a positive eligible cover**: 36 had one and 12 had two.

The closest miss in both ranks was \(x=w_0u\), with signed window \(u=(1,3,2,5,-6,-4,7,\ldots,n)\). Its escaping roots are exactly \(e_2-e_3,\ e_4-e_5,\ e_4+e_6\), so \(d_w(x)=n(n-1)-3=\ell(w)\). Its **only eligible upward neighbor** is \(s_6x\). There the third escape disappears and the first two remain, giving degree 54 in \(D_8\) and 88 in \(D_{10}\). Thus exactly one of respectively 8 and 16 positive upward products survives.

For the all-rank check, a zero base requires three distinct escaping labels, one for each cut. Hence \(u\omega_6\) is one reflection move from \(\omega_6\), so the first six window entries use at most one absolute coordinate \(h>6\). Mark \(h\) if present and the largest unused coordinate. All other coordinates above 6 form increasing positive runs. Each gap can be capped at five: for any tested reflection, retain its at most two endpoints and one coordinate from each nonempty intervening or flanking run. This preserves the direction of the edge, minimality of the actual product, and which escape labels exist or coincide.

The resulting 47 gap patterns comprised 6,288 model bases. For each possible \(h\), all 144 zero bases had **no unrestricted positive upward product**, hence no interval witness by ordinary finite-type Lookup. The 48 zero bases with no \(h\) all had a positive eligible product. Thus increasing rank adds \(144\) zero bases per added coordinate, but no new decisive bases.
