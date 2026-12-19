REPORT:

**No counterexample occurs in this family.** For every simple \(\operatorname{PSU}_n(q)\) acting on nonsingular lines, the derangement proportion is **strictly greater than \(1/3\)**. The infimum is exactly \(1/3\), approached already in dimension three. This rules out the hypothesis as a source of counterexamples; it does not settle Question 2.24 for other actions.

**Exact scan.** All 1,059 simple cases with \(q\le32\) and \(2\le n\le60\) exceeded \(89/325\). The minimum was
\[
\delta(\operatorname{PSU}_3(31))=\frac{298841}{894691}
=\frac{89}{325}+\frac{17495826}{290774575}.
\]
Among ranks divisible by \(q+1\), the minimum occurred at \((n,q)=(33,32)\) and lay between \(373726707/10^9\) and \(373726708/10^9\). The two benchmark values were reproduced exactly: \(24900091/60505200\) for \(\operatorname{PSU}_4(7)\) and \(6794450988656011/15388284309995520\) for \(\operatorname{PSU}_9(2)\).

The scan counted determinant-one elements, not the full unitary group. Write \(D=\mu_{q+1}\), \(R=B/L\) as in the hypothesis, and \(H_\chi(z)=\prod_{a\in D}R(\chi(a)z)\). The exact proportion is
\[
[z^n]\left(\frac{H_1(z)}{1-z}+\sum_{\chi\ne1}H_\chi(z)\right).
\]
There is no division by \(q+1\): character orthogonality selects determinant one, and conditioning cancels that factor. Excluding size-one blocks at every \(a\in D\) excludes exactly the elements fixing a nonsingular line. The center fixes every line, so passage to \(\operatorname{PSU}\) preserves the proportion. A second computation summed partition centralizer weights directly and tracked determinant residues instead of characters; it agreed on both benchmarks and the scan minimum.

**Ranks beyond 60.** On \(|z|=s=3/2\), the unitary product \(L(z)^{-1}=\prod_{i\ge1}(1+z(-q)^{-i})\) and \(B(s)\le L(s)\) give
\[
|H_\chi(z)|\le
\prod_{i\ge1}\left(\frac{1+s/q^i}{1-s/q^i}\right)^{q+1}<M=3{,}000{,}000.
\]
For \(q=2\), separating the first factor gives \(7^3e^{36/5}<M\); for \(q\ge3\), the product is at most \(e^{12}<M\). Let \(u_{60}=[z^{60}]H_1(z)/(1-z)\). Cauchy’s bound gives, for every \(n\ge61\),
\[
\delta_n(q)\ge u_{60}-(q+3)M(2/3)^{61}.
\]
Here \(3M(2/3)^{61}\) bounds the trivial-character tail and \(qM(2/3)^{61}\) bounds all nontrivial characters together. Evaluating this lower bound with exact rational arithmetic for every tested field gave **at least \(185911/500000>1/3\)**.

**Fields beyond the scan.** Count just the derangements with *no* norm-one eigenvalue, replacing \(R\) by \(1/L\). For a character of order \(d\), the logarithm of its product is
\[
-(q+1)\sum_{d\mid k}\frac{z^k}{k(q^k-(-1)^k)},\qquad k\ge1.
\]
The only linear term is \(-z\) for the trivial character. Let \(S_\chi\) be the sum of absolute coefficients in degrees \(k\ge2\). Since there are \(\gcd(k,q+1)\le k\) characters whose order divides \(k\), one gets \(\sum_\chi S_\chi\le A=q/(q-1)^2\), and individually \(S_\chi\le A/2\). Thus the error from dropping all these higher terms is at most
\[
\sum_\chi(e^{S_\chi}-1)\le\frac{A}{1-A/2}
=\frac{2q}{(q-2)(2q-1)}.
\]
This coefficient bound also holds after multiplying the trivial term by \(e^{-z}/(1-z)\), whose coefficients lie in \([0,1]\). For \(n=2\) or \(n\ge4\), its degree-\(n\) coefficient is at least \(11/30\). Hence for \(q\ge33\) the derangement subtotal alone is at least
\[
\frac{11}{30}-\frac{66}{2015}=\frac{4037}{12090}>\frac13.
\]

Finally, **dimension three explains the infimum**. Put \(g=\gcd(3,q+1)\) and \(T=q^2-q+1\). In the determinant-one irreducible torus of order \(T\), the \(T-g\) nonscalar elements give triples of conjugate eigenvalues, contributing \((T-g)/(3T)\). The only other derangements have a single size-three Jordan block, with one of \(g\) scalar eigenvalues; each contributes \(1/q^2\). Consequently
\[
\delta_3(q)=\frac{T-g}{3T}+\frac{g}{q^2}
=\frac13+\frac{g(2q^2-3q+3)}{3q^2(q^2-q+1)}.
\]
The correction is positive and tends to zero.
