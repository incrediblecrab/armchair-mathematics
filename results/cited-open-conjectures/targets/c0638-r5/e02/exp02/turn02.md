REPORT:
**No counterexample exists in the proposed region.** For every interior index with \(h=k-1\ge1024\) and \(10n\le h^2\), the exact bounds give
\[
R:=\frac{P_{n,k}^2}{P_{n,k-1}P_{n,k+1}}
>\frac{(100k-1)^2}{10000k(k-1)}
=1+\frac{9800k+1}{10000k(k-1)}>1.
\]
This certifies the entire ray \((n,k)=(10m^2,10m+1)\), \(m\ge103\), but does not settle Chen’s conjecture outside the region.

**Regional certificate.** Put \(r=n-k\). Through \(j=r+1\), induction in (3.14) gives \(5(n-j)/6\le g_j\le n-j\), with successive drops in \((1,6607/5125]\). Hence \(t_j=j/g_j^2\le18/125<1/6\) and \(0\le h(t_j-t_{j-1})\le110817/160000<1\). Telescoping the products in (3.16) gives \(0\le L_{j+1}-L_j\le11/(50h)<1/(h+1)\). Since \(B_r^2/(B_{r-1}B_{r+1})>1+2/h\), it follows that \(U_r^2/(U_{r-1}U_{r+1})>k/(k-1)\).

Crucially, the margin survives the correction to the **actual permutation counts**. Multiplying the recurrence lower bounds gives \(B_r\ge ((n-1)!/(k-1)!)^2e^{-30n/(11h)}/r!\). Against the two-row hook bound, this yields
\[
0\le\frac{U_r-P_{n,k}}{U_r}
<\frac{k^2}{250}\left(\frac{e^{25/11}}{10}\right)^k
<\frac{k^2}{250}\left(\frac{40}{41}\right)^k
<\frac1{100k}.
\]
The exponential comparison uses \(\log 10>932/405>25/11+1/40\). The last comparison was checked by integer powers at \(k=1025\), and \(k^3(40/41)^k\) decreases thereafter. Equation (3.17) now gives the claimed bound on \(R\).

Independent rational enclosures from (3.14)–(3.16), including hook corrections at all three indices, gave these exact floors:

| \(m\) | \((n,k)\) | \(\lfloor10^{12}R\rfloor\) |
|---:|---:|---:|
| 103 | (106090, 1031) | 1002510177171 |
| 128 | (163840, 1281) | 1002019351902 |
| 206 | (424360, 2061) | 1001254217696 |
| 412 | (1697440, 4121) | 1000626899727 |

Across these samples \(R\) moved closer to one, while \(k(R-1)\) decreased only from \(2.58799\ldots\) to \(2.58345\ldots\). The ray is therefore excluded, not merely unsuccessful at the four tested points.
