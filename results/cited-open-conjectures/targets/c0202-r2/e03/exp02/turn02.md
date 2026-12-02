REPORT:

**All 1,169 detuned boundaries tested passed the stronger first-word test.** This covers every odd \(5\le n\le101\) and odd \(3\le L<n\) for which \(q\), the largest odd integer at most \(n/L\), gives \(0<h=n-qL<2L\). Of these, 400 were at prime lengths \(n\ge53\). No counterexample was found.

Set \(A=01^{L-1}\), \(D=01^{L-3}01\), and \(U=01^{h-1}\). For every case, minimizing prefix-parity rank over all rotations confirmed that \(P=DA^{q-1}U\) and \(F=A^qU\) are first occurrences. At their ranks \(r<s\), the exact counts satisfied \(H(r+1)=H(s)\), so **no necklace intervenes**. This common count also equaled the independently counted number of necklaces with no even gap shorter than \(L-1\), including the all-ones necklace. Such a short gap forces a rotation below \(s\), so the count equality certifies that \(F\) starts the claimed stratum. Counts used cyclic forbidden-factor avoidance and Burnside’s lemma, with direct BRGC enumeration as a cross-check through \(n=15\).

The two incoming edges at \(n=53\) have these certificates:

| \((L,q,h)\) | \(r\) | \(s\) | \(H(r+1)=H(s)\) | \(i=j\) | \(g(r)\oplus g(s)\) |
|---|---:|---:|---:|---:|---:|
| \((9,5,8)\) | 2984819041195434 | 2996524213906005 | 4481249 | 5852586355285 | \(2^{45}\) |
| \((11,3,20)\) | 2998002421246634 | 3000933019899221 | 2119681 | 1465299326293 | \(2^{43}\) |

Across the grid, the predicted offsets agreed **exactly**, not just asymptotically: \(i-j=0\) even at the largest common offset, \(90546471444873528678335943241\), at \((n,L,q,h)=(101,3,33,2)\). The detuned-boundary hypothesis is well supported; this boundary is unpromising as a source of counterexamples. The unrestricted conjecture remains unresolved.
