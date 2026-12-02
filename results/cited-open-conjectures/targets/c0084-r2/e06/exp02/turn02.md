REPORT:

No counterexample through \(\ell(w)-8=16\) in the middle-vertex quotient of affine \(C_4\). The proposed swap can hide a positive endpoint, but **none** of the 106 critical pairs had a positive mixed-coordinate edge without an eligible positive mixed-coordinate edge. All 106 also had an eligible detecting cover.

| Cutoff \(\ell(w)-8\) | Tops | Comparable pairs, including equality | Zero-defect starts | Zero starts with a positive witness | Detected |
|---:|---:|---:|---:|---:|---:|
| 12 | 175 | 6,658 | 3,730 | 34 | 34 |
| 16 | 418 | 36,745 | 15,996 | 106 | 106 |

**Displayed swap.** Write digit strings for products of simple reflections. Take \(x=01013434=w_0(J)\) and \(w=(1012321012)x\). Then \(d_w(x)=\ell(w)=18\). Swapping coordinates 1 and 4 gives \(\ell(rx)=9\) and \(d_w(rx)=19\), but \(D_R(rx)=\{s_0,s_4\}\): the edge is positive and ineligible. The complete list of eligible upward endpoints is:

| Reflection applied to \(x\) | Endpoint length | Full degree |
|---|---:|---:|
| \(s_2\), swapping coordinates 2 and 3 | 9 | 19 |
| Reflection in \(2a_3=1\) | 13 | 18 |

Thus \(s_2x\) is the unique detector for this pair. Across all 418 tops, the displayed swap lay below 408; seven of those had zero defect at \(x\), and two of the seven had positive defect at \(rx\).

The computation enumerated interval sites by subwords, counted full degrees as eight stabilizing reflections plus all distinct reflected sites in the interval (Lemma 6.1), and tested eligibility by equality of the actual element \(rx\) with the destination coset maximum. The obstruction is real, but it does not defeat lookup in the tested range; this supports the assertion there, not a general proof.
