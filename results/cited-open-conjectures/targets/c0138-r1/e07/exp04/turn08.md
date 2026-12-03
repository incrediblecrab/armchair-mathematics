REPORT:

**No counterexample.** The exact maximum of \(R_-=\min(p^5,T)^2/P^3\) was \(4782969/10609624<1\) for \(\ell=109\) and \(1/27000<1\) for \(\ell=151\). The all-exponent computation also closed the primitive \(p^5-2u^5=T\) equation on both supports: Reyssat was the only solution with \(p,u>0\), and its swapped presentation is not a convergent.

For \(T=3^a\ell^b\), each box contained all \(66{,}049\) pairs \(0\le a,b\le256\). The table gives maxima over **admissible convergent presentations**; \(R_+\) uses the larger numerator. The counts are distinct \((T,p)\) admitting such a presentation.

| \(\ell\) | Count | Maximum \(R_-\) | Maximum \(R_+\) | Maximum gain, smaller / larger numerator |
|---|---:|---:|---:|---|
| 109 | 62,836 | \(4782969/10609624\) | \(3404825447/7552609128\) | \(\log(6436341)/\log(45126)\) / \(\log(6436343)/\log(45126)\) |
| 151 | 62,682 | \(1/27000\) | \(128/2460375\) | \(\log(531441)/\log(7238322)\) / \(\log(537824)/\log(7238322)\) |

For 109, all four maxima come from \(23^5-109\cdot9^5=2\). For 151, the score maxima come from \(2^5-27=5\), but the gain maxima come from \(14^5-9\cdot9^5=6383\). Neither extremum uses 151 itself. The floor and ceiling fifth roots suffice because every convergent satisfies \(|p-T^{1/5}|<1/q\). At fixed \(T,p\), \(P=|d|pT/q^4\), so the largest **convergent** denominator is optimal; smaller divisors were considered when the maximal extraction was not convergent.

**All-exponent certificate.** For \(p>0\), signed \(u\), \(\gcd(p,u)=1\), and \(a,b\ge0\), the complete lists in the order \((a,b,p,u)\) are
\[
\begin{aligned}
\ell=109 &: (0,0,1,0),\quad (1,0,1,-1),\quad (10,1,23,1),\\
\ell=151 &: (0,0,1,0),\quad (1,0,1,-1).
\end{aligned}
\]
Completeness did not depend on assuming that \(p\) brackets \(T^{1/5}\):

1. In \(\mathbb Z[A]\), \(A^5=2\), the norm factorization used the units \(A-1,A^2+A^3-1\), the norm-3 generator \(1+A\), and the norm-\(\ell\) generator selected by \(p/u\bmod\ell\) when \(b>0\). Centering the two unit logarithms bounded the five coefficients by \((3,3,3,2,2)\); exact norm enumeration left only \(1\) in the centered region. There was one linear-prime branch at 109 and five at 151.
2. Writing \(\beta_j=p-uA\zeta_5^j\), the identity \(\zeta_5\beta_0+\beta_2=(1+\zeta_5)\beta_1\) gives an \(S\)-unit equation. The Győry–Yu bound with degree 20, \(|S|\le35\), and \(R_S<10^{114}\) bounded the four factorization exponents by \(10^{470}\). Local logarithm lattices then forced \(a\le4430\) and \(b\le1038\) or \(970\), respectively. The 5376-bit argument lattice had nonzero-vector sup norm at least \(2^{1790}\) on every branch, forcing \(u^5\le100\cdot2^{5376}T\) for \(u>0\); for \(u<0\), \(2|u|^5<T\) directly. Together these gave \(\max(p,|u|)<2^{3887}\) and, after a second local reduction, \(a\le33,\ b\le8\). The lattice exclusions used exact determinant and cofactor bounds, not floating-point vector lengths.
3. The final enumeration covered the larger range \(a,b\le256,\ |u|\le2^{16384}\). For \(|u|^3\le T\) it used rational reconstruction from \(p/u\bmod T\), with direct enumeration for small \(T\). For \(u^3>T\), \(p/u\) lies within \(1/(5u^2)\) of \(2^{1/5}\); a certified dyadic approximation reduced this range to 9,537 continued-fraction candidates.

Swapping the sole positive solution gives \(k=2,\ p/q=23/1,\ d=6436341\), with \(R_-=4/(2\cdot23\cdot6436341)^3<1\) even before rejecting it for nonconvergence. Thus the \(d=2u^5\) route is exhausted on these two supports. Other defects outside the exponent boxes, and the general conjecture, remain open.
