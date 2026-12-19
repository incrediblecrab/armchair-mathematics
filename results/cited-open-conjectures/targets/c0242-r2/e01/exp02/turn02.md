REPORT:
No counterexample. For all 32 selected \(n\), no nonconstant mask of period 3, 5, or 7 with zero to three distinct flips had \(m_0=m_1=m_2=m_3=0\). This rules out the hypothesis on the tested sizes; it does not prove Conjecture 1.1.

| Distinct flips | Mask/flip sets covered | Four-moment matches modulo 65,537 |
|---:|---:|---:|
| 0 | 5,184 | 0 |
| 1 | 42,598,872 | 0 |
| 2 | 175,004,920,656 | 0 |
| 3 | 479,247,888,358,134 | 0 |

The modular exclusion is exact: since \(n<65{,}537\), distinct remaining flip locations \(a,b\) have \(w_aw_b(a-b)^2\ne0\) in the field. Thus the four residual moments uniquely determine the unordered pair if it exists. Guessing the smallest flip covers every triple, and any integer solution would have survived the sieve.

The unedited masks already fail early: 4,832 had \(m_0\ne0\), and the other 352 had \(m_0=0\) but \(m_1\ne0\), computed over the integers.
