REPORT:
**No counterexample in 204 exact coefficient tests.** All 129 near-diagonal cases for \(16\le t\le32\) and all 75 wider-band cases for \(t=3\) had \(A>B\). This typical-width search supports Conjecture 1.3 but does not prove it; wider bands at \(t\ge4\) were not tested.

Write \(D=A-B\). For every near-diagonal \(t\), the relative margin \(D/B\) **strictly increased with the gap** \(n-m=2a\). The diagonal margin decreased with \(t\), from \(\lfloor10^9D/B\rfloor=3{,}428{,}307\) at \((288,288,64)\) to the minimum over all 204 tests at \((1088,1088,128)\), where
\[
913{,}708\,B\ \le\ 10^9D\ <\ 913{,}709\,B.
\]

In each wider band, \(D/B\) strictly **decreased with degree**, but even the smallest margin in the \(a=1\) band exceeded the largest in the \(a=0\) band; the same held for \(a=2\) versus \(a=1\).

| \((m,n)\) | Degrees tested | \(\lfloor10^9D/B\rfloor\) at first degree | At last degree |
|---|---:|---:|---:|
| \((730,730)\) | 96–120 | 1,374,456 | 1,340,975 |
| \((730,811)\) | 99–123 | 112,675,372 | 109,928,419 |
| \((730,892)\) | 102–126 | 223,868,451 | 218,439,094 |

For reconstruction, the computation used Gessel’s cumulative series \(F_k\) from the research log and recovered \(p(s,k)=(s!)^2[z^s](F_k-F_{k-1})\) through \(s=1097,\ k=127\). The recurrence on \(F_k(4z)\) used 9,792 initial binary digits of modular precision; after accounting for divisions by four and conversion back to counts, the remaining modulus exceeded \(s!\), so each count was recovered exactly. Both \(A\) and \(B\) were computed by summing **every** split \(i=1,\ldots,d-1\). The observed gap trend makes these tested families unpromising as a source of a reversal.
