REPORT:

No counterexample occurs in the specified three-piece progression family. The exact minima of the longest blue alternating path are **11, 12, and 19 vertices** for targets 9, 10, and 15, respectively. All 955,872 parameter choices contain the target blue path.

| \((\ell,N)\) | Parameter choices | Minimum \(\max L\) (edges) | Longest blue AP at minimum (vertices) | One minimizing order: cuts; pieces | Blue \(\mathrm{AP}_\ell\) copies in that order |
|---|---:|---:|---:|---|---:|
| \((9,20)\) | 65,664 | 10 | 11 | \((5,12);\ C^- A^- B^-\) | 153 |
| \((10,23)\) | 243,936 | 11 | 12 | \((6,14);\ C^- A^- B^-\) | 520 |
| \((15,35)\) | 646,272 | 18 | 19 | \((9,22);\ B A C\) | 31,352 |

To rebuild each listed order, take \(p_t=3t\bmod N\) for \(0\le t<N\). At cuts \((a,b)\), split the indices into \(A=[0,a)\), \(B=[a,b)\), and \(C=[b,N)\). Read the pieces as listed, reversing those marked \(^{-}\). Colour a pair red exactly when its absolute label difference is \(1\bmod 3\). Every such colouring has zero red triangles: if the two successive gaps among three increasing labels are both \(1\bmod 3\), their sum is \(2\bmod 3\).

The interval DP minimized the longest blue path over the full family. An independent counting DP on the three listed orders found respectively **3, 16, and 15** blue paths at the reported maximum lengths, and zero at the next length. In each search exactly 12 parameter choices attained the minimum, all with step \(d=\pm3\bmod N\). This rules out the hypothesis at all three targets, not other vertex orders or Conjecture 4.13 itself.
