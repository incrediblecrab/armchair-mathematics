REPORT:

**No counterexample in all 136 H1 tests.** Reduction modulo 3 lowered both the exact cubic discriminant and the normalized score in **all 68 matched comparisons**. At rank eight, 26 of 34 ternary cases beat the binary benchmark: both undeleted cases and all 24 single-line deletions, but no whole-class deletion. None beat it at rank seven.

I enumerated the \(65{,}536\) subset ranks over each field and used Theorem 4.9 to compute \(G\) for both unit sets, all 17 deletion choices, and both truncation ranks. Every cubic has positive coefficients. The following **common root separators** certify the entire search; the minima are over both fields and all restrictions at the indicated rank.

| Rank | \(m\) | \(n\) | \(\min[-m^3G(-1/m)]\) | \(\min[n^3G(-1/n)]\) |
|---|---:|---:|---:|---:|
| 7 | 5 | 1 | 29,763 | 69,390 |
| 8 | 10 | 2 | 229,607 | 174,377 |

Thus \(G\) changes sign in each of \((-\infty,-1/n),\,(-1/n,-1/m),\,(-1/m,0)\). Its three distinct negative roots each lift to a negative reciprocal pair of Chow roots; rank eight also has the simple root \(-1\).

**Best score:** keep all 12 line indicators and the three units at \((0,0),(1,0),(0,1)\), work over \(\mathbb F_3\), and truncate to rank eight. The exact result is
\[
G(t)=987+129355t+1135366t^2+1093972t^3,\qquad
\operatorname{disc}(G)=9142796631265779377460.
\]
Its normalized score is \(\frac{761899719272148281455}{97155070713177708}\approx7842.10\), **18.55% below the binary benchmark**. The matched rational gamma vector is \((2725,396308,3561018,3452992)\), with score \(\frac{5477284824222679025557}{553355428626064000}\approx9898.31\). Independently summing the Möbius-chain formula of Theorem 4.1 gave the ternary polynomial
\[
H^*(x)=987(1+x^7)+136264(x+x^6)+1802868(x^2+x^5)+5828165(x^3+x^4).
\]

The proposed mechanism is present: in this best case the line set spans over \(\mathbb Q\), but over \(\mathbb F_3\) it remains a rank-six flat with \(\mu(L,\hat1)=2\) after truncation. **H1 succeeds as a field-effect benchmark, but is ruled out as a counterexample on the specified grid.** The common separators provide stronger evidence for the conjecture here than the score improvement provides against it.
