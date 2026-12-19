REPORT:

**No counterexample occurs in the proposed family.** In the nonagon seed \((04,13,14,46,06,07)\), all four families \(27^r28^v35^m57^k\), with \((r,v)\in\{(1,2),(3,0)\}\) and \(m\in\{24,30\}\), are log-concave for **every integer \(k\ge1\)**. The computation covers every layer and all six directions without setting \(07=1\).

For consecutive coefficients \(L,M,R\) with \(LR>0\), the exact uniform lower bounds on \(M^2/(LR)\) are:

| \(m\) | \(04\) | \(13\) | \(14\) | \(46\) | \(06\) | \(07\) |
|---:|---:|---:|---:|---:|---:|---:|
| 24 | 4 | \(60/13\) | 3 | \(26/3\) | 4 | \(45/13\) |
| 30 | 4 | \(9/2\) | 3 | \(128/15\) | 4 | \(27/8\) |

For \((r,v)=(3,0)\), only \(14\) and \(07\) have positive-endpoint triples. **Both targeted bounds are sharp.** In direction \(14\), the center \((-m-3,-3,-m-2,3,-3-k,r+k)\) has triple \((1,3,3)\). In direction \(07\), put \(k=2u\) and \(S=(m+2)/2\). At the center
\[
(-m-3,-3,S-m-1,3-S-u,S-u-3,r+u)
\]
the ratio is exactly \(3(S+2)(u+1)^2/(Su^2)\). Thus it decreases to the listed \(07\) bound, not to \(1\). For example, \((r,v,m,k)=(1,2,24,2)\) gives \((17\,383\,860,\ 120\,349\,800,\ 60\,174\,900)\) at \((-27,-3,-12,-11,9,2)\).

**How the unbounded computation was certified.** Set \(w=3-N\), \(S=N-h\). At Laurent exponent
\[
(t-s-w-m,\ t-3,\ S-m-D,\ w,\ s+\ell-3-k,\ r+k-h),
\]
Ptolemy expansion gives the coefficient
\[
\binom v\ell\sum_{j,p}
 A_j\binom{3-\ell}{j}\binom{3-\ell-j}{p-\ell}
 \binom{N-j-p}{s-j}\binom{k}{h-p},
\qquad
A_j=\binom m{S-j}\sum_{i=0}^{3-j}
 \binom{3-j}{i}\binom j{D-i}\binom{m-S+j+i}{t}.
\]
Here \(0\le j\le3-\ell\), \(\ell\le p\le3-j\), and out-of-range binomials are zero. Independent direct Ptolemy multiplication matched all **996,627** nonzero coefficients across the four cases at \(k=2\).

The two final binomials allow a finite comparison for unbounded \(N,k\). In each triple, factor out the common coefficient kernels \((1+Y)^k\) and \((1+X)^{\max(0,N-b)}\), where \(b=4\) for direction \(46\) and \(b=3\) otherwise. In the paired products \(M^2\) and \(LR\), fix the total residual table indices and the intersection and union of each pair of kernel subsets. The remaining binomial weights are nonincreasing in each absolute subset-size difference. Consequently, a lower bound on every rectangular prefix-mass ratio gives the same lower bound on \(M^2/(LR)\) by summation by parts. Exact enumeration of **28,656** finite table classes gave the bounds above, including tests from positive endpoints without presuming a nonzero midpoint.

Adding \(57\) is therefore ruled out as a route to failure for these four parameter choices, not merely for the shallow layers or small powers. This does not settle type \(A_6\) in general.
