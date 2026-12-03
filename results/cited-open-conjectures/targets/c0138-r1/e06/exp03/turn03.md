REPORT:
No counterexample exists in the tested family \(s=5,\ d=2,\ q=3^n\) for \(1\le n\le131072\), under either numerator convention. Both scores attain their maximum at Reyssat’s \(23^5-109\cdot9^5=2\). With \(P=2\cdot23\cdot109\cdot9=45126\), the exact smaller-numerator score is \(4782969/10609624<1\); the larger-numerator score is \(3404825447/7552609128<1\).

I lifted the unique fifth root of \(2\) modulo \(3^{655360}\). For \(8\le n\le131072\), its residue modulo \(3^{5n}\), padded to \(5n\) ternary digits, had at most **10 leading zeros**, first attained at \(n=9696\). Thus every positive representative satisfies \(p\ge3^{5n-11}\), giving the exact bound
\[
R=\frac{q^{12}}{8p^3(p^5-2)}<\frac{q^{12}}{p^8}\le3^{88-28n}.
\]
The larger-numerator score is \(R(p^5/(p^5-2))^2<2R\). Both scores decrease with \(p\) for fixed \(q\), so checking the least admissible odd representative suffices even when the least residue is even.

In the requested range \(n\ge8\), both maxima occurred at \(n=9,\ q=19683,\ p=62908023614661113531,\ k=(p^5-2)/q^5\). Both scores lie strictly above \(3^{-226}\) and at or below \(3^{-225}\). The digit-gap hypothesis therefore looks unpromising: no tested exponent came close to repeating Reyssat’s near-miss. This supports the bound in this family through the stated cutoff, not universally.
