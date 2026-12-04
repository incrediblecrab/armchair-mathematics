REPORT:

**No counterexample exists in the proposed complementary-pair family**, for any \(q=2^a\ge8\) or \(q=3^a\ge9\). Here \(D(C_q^5)=5q-4\), so the conjectured threshold at \(k=\lceil D/q\rceil=5\) is \(10q-5\). Every allowed profile of that length has \(N_{5q}>0\). This rules out the construction, not counterexamples outside it.

The five-term gap is exact at both initial moduli. Let \(S_0\) have \(A=B=(q-1,q-1,q-1,q-1,0,q-1)\). The counts below are **indexed** subsequence counts.

| \(q\) | Target length | Conjectured threshold | Maximum witness-free length in family | \(N_{5q}(S_0)\) | \(N_{5q}(S_0\cdot e_5)\) |
|---:|---:|---:|---:|---:|---:|
| 8 | 40 | 75 | 70 | 0 | 463,666,251,474,790 |
| 9 | 45 | 85 | 80 | 0 | 140,142,460,296,640,256 |

**Why the computation covers every requested exponent.** Write \(q=mh\), with \(m=8\) or \(9\), respectively. Dividing each of the twelve caps by \(h\) and rounding down leaves total at least \(10m-11\). Any witness at modulus \(m\) scales by \(h\) to a witness at modulus \(q\). At that floor threshold the exact search visited 2,241 boxes for \(m=8\) and 1,927 for \(m=9\). Every witness-free terminal box (2 and 7, respectively) had both caps zero in some direction \(j\). The search is exhaustive because a subprofile avoiding a witness \(w\) must lower at least one cap to \(w_i-1\) or less.

It remains to handle that deficient direction before rounding. Swap sides if necessary so \(s=A_j\ge B_j\). The other ten caps have total deficit \(\Delta=A_j+B_j-5\) from \(q-1\), so \(3\le s<h\), \(\Delta\le2s-5\), and \(q\ge8(s+1)\). Put \(C=(2,2,-1,-1,-1,-3)\), \(\epsilon=\operatorname{sgn}(C_j)\), and \(t=\lfloor s/|C_j|\rfloor\). Start with \(d=\epsilon tC\); these imbalances fit since \(d_j\le s\) and every other cap is at least \(q-1-\Delta\ge3t\).

Some \(i\ne j\) permits replacing \(d_i\) by \(d_i-\operatorname{sgn}(d_i)q\): if every replacement failed, the deficit would be at least \((10-|C_j|)t\ge7t\), whereas \(\Delta\le6t-1\). Choose \(Y=2q+\epsilon t\) for an upward replacement and \(Y=3q+\epsilon t\) for a downward one. Then \(d\equiv CY\pmod q\) and \(\sum d_i=5q-2Y\). The lower interval endpoints sum to at most \(q+6t\le Y\). The four directions other than \(i,j\) alone have upper endpoints summing to at least \(4(q-1)-\Delta-5t\ge3q+t\ge Y\), since their positive imbalance totals at most \(5t\). Thus the exact interval test accepts even the exceptional floor profiles.
