REPORT:

**No counterexample exists at size 11.** For every \(\mu,\lambda\vdash 11\) and every integer \(k\ge1\), the tested Schur coefficient belongs to \(\mathbb Z_{\ge0}[q]\). All 1,426 dominance-allowed pairs were certified; the other 1,710 vanish by triangularity. This settles the size-11 hypothesis, not Haglund’s conjecture in other sizes.

I recovered \(F=[s_\lambda]J_\mu=\sum_{a,i}b_{ai}q^at^i\) by Schur Gram–Schmidt using (2.1), followed by the cell product (1.1). Each shape used its own interpolation rectangle, with \(B=\sum_c\operatorname{arm}(c)\) and \(T=\sum_c(\operatorname{leg}(c)+1)\). Signed CRT at primes \(3000017,3001001,3002003\) was exact: their product exceeds twice the bound \(2^{11}(11!)^2\). This bound follows from (2.5): a fixed monomial has at most \(2^{11}11!\) superfillings, and Schur extraction by the alternant uses at most \(11!\) monomials. The largest recovered \(|b_{ai}|\) was \(65{,}094\).

- **\(1\le k\le B\):** Exact division by \((1-q)^{11}\) gave 30,510 Schur polynomials, of which 2,753 vanished identically. Of 7,183,274 scalar coefficients checked, 6,659,251 were positive and none were negative.
- **\(k>B\):** Writing \(d=jk+r\), \(0\le r<k\), the full coefficient is \(\sum_{a+ki\le d} b_{ai}\binom{d-a-ki+10}{10}\). Within each band the included terms are fixed: \(i<j\), or \(i=j\) and \(a\le r\). For fixed \(r\le B\), this is a polynomial in \(k-B-1\); for \(r>B\), it is a polynomial in \(k-r-1,r-B-1\). Both have total degree at most 10. **All 8,351,948 Newton differences through total order 10 were nonnegative**, so their binomial-basis expansions certify every integer point in these bands, not just the sampled values of \(k\). No band remained unresolved.

As a reproducible check, at \(\mu=(5,4,2)\), \(\lambda=(3,2,2,2,1,1)\), \(k=3\), the first and last nonzero degrees were \(5\) and \(58\), and the expansion began \(3q^5+36q^6+226q^7+983q^8\).
