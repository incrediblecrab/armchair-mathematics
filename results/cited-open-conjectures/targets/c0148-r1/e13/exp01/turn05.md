REPORT:

No size-16 counterexample exists. For all **208** sources outside the proved hook and width-at-most-two families, every normalized Schur coefficient is nonnegative for every \(m=-k\ge1\). Together with the paper’s two proved families, this settles size 16, not Wilson’s conjecture in general.

I reconstructed \(J_\mu\) before specializing, using vertical Pieri and (1.1) modulo \(2^{128}>2\cdot 2^{16}(16!)^2\), so the signed integer coefficients were uniquely determined. The sweep covered all **20,520** dominated source–target pairs; coefficients outside dominance are zero.

| Exact check | Positive | Zero | Negative |
|---|---:|---:|---:|
| Quotient coefficients for \(1\le m\le D\), across 5,794 source–parameter pairs | 461,892,715 | 30,022,173 | 0 |
| Fixed-residue forward differences for \(m>D\) | 349,355,237 | 24,126,155 | 0 |
| Mixed forward differences for \(m>D\) | 88,492,880 | 7,777,984 | 0 |

The tail is certified, not extrapolated. Exact division at \(m=D+1,\ldots,D+16\) establishes divisibility for all \(m>D\): the numerator’s order-\(j\) derivative at \(q=1\) is polynomial in \(m\) of degree at most \(j\), for \(0\le j<16\). Writing \(d=hm+s\), the fixed-residue and mixed differences in the table are the Newton coefficients of the degree-at-most-15 polynomials covering \(s<D\) and \(s\ge D\), respectively. None is negative.

A reproducible resonance checkpoint is \(\mu=(6,4,3,2,1)\), \(\lambda=(5,4,3,2,1,1)\), \(m=1\). Here \(D=25\), \(B=36\), and the full coefficient is
\[
[s_\lambda]\frac{q^{36}J_\mu(x;q,q^{-1})}{(q-1)^{16}}
=q^{20}(1+q)^5.
\]
