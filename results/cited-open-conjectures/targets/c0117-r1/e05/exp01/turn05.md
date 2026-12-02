REPORT:

**No counterexample was found.** For every \(129\le n\le256\) and \(3\le m\le n\), the difference \(P_{m-1}P_{n+1}-P_mP_n\) is strictly positive in every interior degree \(3\le d<m+n\), and zero at \(d=2,m+n\). The evidence favors Conjecture 1.3 but does not prove it.

Across 24,384 pairs, the insertion-endpoint test certified 2,612,342 of 7,315,200 coefficients as nonnegative. Exact convolution of the LIS counts from Gessel’s determinant found **all 4,702,858 remaining coefficients positive**. The least was
\[
D(129,129,257)=(127^2+129^2)-2\cdot128^2=2.
\]
For an endpoint-certified interior degree, strictness also has a witness: if \(d\le n+1\), take \(k=1,\ell=d-1\), giving contribution \(a-1>0\). Otherwise take \(k=m,\ell=d-m\) and put the \(\ell\) largest entries first in increasing order, the rest in decreasing order. Then \(a=\ell<n\), giving contribution \(b-1>0\).

**The sharp all-degree cutoff for the endpoint test is \(T_m=C_m-C_{m-1}\) for every \(m\ge3\)**, where \(C_m=\binom{2m}{m}/(m+1)\). For \(m=3,\ldots,10\) the cutoffs are \(3,9,28,90,297,1001,3432,11934\). These are thresholds for the *test*, not for the conjecture.

To see sharpness, write \(p=P_{m-1,k}\), \(q=P_{m-1,k-1}\), \(r=P_{m,k}\). The split difference is \(ap+(n+1-a)q-r\), linear in \(a\), so it suffices for all degrees to check \(a=1,n\). At \(k=2\), the decreasing permutation attains \(a=1\) and gives exactly \(n-T_m\). For sufficiency:

- At \(a=n\), one has \(r\le(2m-3)p+q\), and \(T_m\ge2m-3\). A final maximum accounts for \(q\). Otherwise, if deleting the maximum preserves the LIS, record its position in at most \(m-1\) ways. If deletion lowers the LIS, delete the last entry instead: every longest subsequence ends at the maximum, so its length is preserved. The deleted last rank has only \(m-2\) choices: rank \(m-1\) could have replaced the maximum in a longest subsequence.
- At \(a=1\), \(k=1,2\) follow directly. For \(k\ge3\), an RSK injection gives \(r\le T_m q\). From each tableau of the width-\(k\) pair, remove its last column of height \(h\) and standardize the remainder. Encode the removed labels as the second column of an auxiliary tableau, with their sorted complement as the first. This tableau is standard because the \(i\)-th removed label is at least \(ki\). The auxiliary pair encodes a 123-avoider starting with a descent: labels 1 and 2 lie in the first recording column. There are at most \(T_m\) such permutations, since inserting a maximum second gives \(C_{m-1}\) distinct 123-avoiders starting with an ascent. The residual pair encodes a permutation of LIS \(k-1\); prepend the \(h-1\) new largest entries in decreasing order to obtain length \(m-1\). The auxiliary pair recovers \(h\) and both removed label sets, so the encoding is reversible on its image.

Two further exclusions follow. First, the deletion bound certifies **every \(d\ge3m-4\)**: for \(k\le m-1\), \(a\ge\ell=d-k\ge2m-3\); for \(k=m\), the split is \(b-1\ge0\). One degree below, the test can genuinely fail: at \((m,n,d)=(4,4,7)\) the increasing permutation gives a split of \(-1\), but the full coefficient is \(20-18=2\).

Second, restricting the endpoint test to \(d\ge5\) gives cutoffs \(3,5,7,10,37,147\) for \(m=3,\ldots,8\), respectively. Exact convolution below those cutoffs gave 11,873 positive coefficients, 176 zeros, and no negatives. Together with the established degrees \(2,3,4\), this rules out **every \(3\le m\le8\) for all \(n\ge m\)**.
