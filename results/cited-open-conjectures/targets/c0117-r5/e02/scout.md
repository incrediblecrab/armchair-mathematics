**I know of no pre-paper counterexample.** The classical hook-length formula rules out the proposed loss from the **top two splits** in hypothesis 3 throughout its stated range. Hypothesis 1’s negative equal-split mechanism does occur, but a small exact example shows why it is not a certificate.

1. **Equal-width split — Schensted correspondence and the Frame–Robinson–Thrall hook-length formula.** Write \(f^\lambda\) for the number of standard tableaux of shape \(\lambda\). For \(i=s-k\), separating the first-row hooks gives the proposed marked-subsequence proxy an exact correction:
   \[
   A(s,k)=\binom{s}{k}^{\!2}
   \sum_{\substack{\mu\vdash i\\\mu_1\le k}}(f^\mu)^2
   \prod_{j=1}^{k}
   \left(\frac{k-j+1}{k-j+1+\mu'_j}\right)^2.
   \]
   Dropping the product and the width restriction recovers the proxy, since \(\sum_{\mu\vdash i}(f^\mu)^2=i!\). As a small check on the ray \(k=2m/3\), take \((m,n,k)=(3,4,2)\). The equal split gives \(T=1\cdot41-4\cdot13=-11\), yet the two full degree-four coefficients are \([x^4]P_2P_5=61+41=102\) and \([x^4]P_3P_4=9+52+1=62\). The other splits contribute \(51\) to the difference, more than covering the loss.

2. **Modal changes — Gessel’s bounded-increasing-subsequence determinant (1990).** This is an exact tool for the proposed scan: \(\det(I_{a-b}(2z))_{a,b=1}^{k}\) has coefficient \([z^{2s}]\) equal to \(\#\{\pi\in S_s:\operatorname{LIS}(\pi)\le k\}/(s!)^2\). Differencing **adjacent determinant sizes** therefore gives the exact-width rows needed for both the least modes and the convolution. The Baik–Deift–Johansson limit law locates the typical width asymptotically; it does not determine the sign at the finite threshold \(m/(n+1)\).

3. **Unequal pair — add one box to the first row.** For every shape \(\lambda\vdash n\) of width \(w\), the hook formula gives
   \[
   \frac{f^{\lambda+(1)}}{f^\lambda}
   =(n+1)\prod_{j=1}^{w}\frac{h_{1j}}{h_{1j}+1}
   \ge \frac{n+1}{w+1},
   \]
   since \(h_{1j}\ge w-j+1\) and the lower-bound product telescopes. Distinct shapes give distinct enlarged shapes, so squaring and summing yields \(A(n+1,w+1)\ge ((n+1)/(w+1))^2A(n,w)\). At \(w=t\) this covers \(a\). At \(w=t+1\) it gives
   \[
   (m-2)^2A(n+1,t+2)\ge
   \left(\frac{(m-2)(n+1)}{(m-1)(t+2)}\right)^2 b\ge b,
   \]
   where the last inequality holds throughout the proposed range \(m\ge8,\ n\ge47,\ t\le3n/4\). Thus **each** of the two right-hand terms is covered by its own left-hand counterpart, regardless of where \(a\) and \(b\) cross. A counterexample there would require a loss from the remaining splits large enough to erase this surplus.
