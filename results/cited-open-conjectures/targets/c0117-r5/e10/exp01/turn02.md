REPORT:

The hypothesis holds for all six widths: \(H(A(\cdot,k))_s>0\) for every \(s\ge 2k\). The threshold \(2k\) is sharp for \(k=6,7,8,9\); for \(k=10,11\), strict positivity starts one index earlier. **No counterexample to Conjecture 1.3 was found.** Combined with the supplied residual search, this settles every degree \(d\le12\) and every row \(m\le23\).

These are the exact Gessel-moment certificates. Here \(H=H(U_k)\), \(X=H+H(U_{k-1})-H(A(\cdot,k))\), and \(t\) is the first index of the strictly positive tail of the column minors.

| \(k\) | Anchor \(N\) | Last negative \(s\) | \(t\) | \(\lfloor1000H_N/X_N\rfloor\) | \(\lfloor1000H_{N+1}/H_N\rfloor\) |
|---:|---:|---:|---:|---:|---:|
| 6 | 96 | 11 | 12 | 58693205347 | 902227 |
| 7 | 155 | 13 | 14 | 538397592400802 | 1766011 |
| 8 | 234 | 15 | 16 | 30843823909426007625 | 3136892 |
| 9 | 337 | 17 | 18 | 13945370270681030773951465 | 5186336 |
| 10 | 466 | 18 | 19 | 39835043449194276117989541618863 | 8102931 |
| 11 | 624 | 20 | 21 | 736258399718084526578634685243543077844 | 12102632 |

The moments were extracted by exact integer arithmetic from Gessel’s determinant and independently matched against Young-tableau branching counts through \(s=32\). Every column minor on \(t\le s<N\) was strictly positive. At each anchor, \(H_N>X_N>0\) and \(H_{N+1}/H_N>k^2(k-1)^2\); the moment-ratio bound therefore certifies the entire remaining tail, not just the computed indices.

For degrees \(d=7,8,9,10,11,12\), the respective interpolation cutoffs in \(m\) are **\(13,15,17,19,20,22\)**. Above or at each cutoff, put \(a=m-1\), \(b=n+1\), and \(\theta=1/(b-a)\). For \(i+j=d\), column log-convexity and weighted AM–GM give
\[
 A(m,i)A(n,j)
 \le (1-\theta)A(a,i)A(b,j)+\theta A(a,j)A(b,i).
\]
Summing over complementary widths gives the required full coefficient \(D\ge0\). This removes all five outstanding intervals at \(m=22,23\), including their endpoints, without treating any negative column minor as a negative convolution.

Any counterexample must now have **\(m\ge24\), \(n\ge193\), \(13\le d\le3m-5\), and \(m+n-d\ge49\)**. The evidence favors the conjecture but does not prove it in that remaining region.
