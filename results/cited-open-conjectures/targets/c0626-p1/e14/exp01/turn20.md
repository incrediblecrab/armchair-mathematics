REPORT:

**No counterexample was found. The ordinary complete weight enumerator does not force a 15-term zero sum.** At affine rank seven, all 74 multiplicity partitions of 30 with at least twenty odd parts admitted a formal enumerator with nonnegative integral primal and dual coefficients, the exact cap pair and triple counts, and dual coefficient \((15,15,0)\) equal to zero. Even the partition \(8+1^{22}\) admitted an integral split enumerator with all eight repeated positions marked.

One formal witness is reproducible as follows. For the squarefree partition, order the nonconstant profiles \((a,b,c)\) lexicographically, with \(a\le b\le c\), \(a+b+c=30\), and \(a\equiv b\equiv c\pmod3\). The projective direction counts are
```
1,3,14,0,31,1,4,1,3,6,1,3,1,2,44,3,1,5,2,1,3,2,3,0,2,0,1,1,3,4,2,0,1,2,942
```
In the target MacWilliams coefficient, their character traces sum to \(-155117520=-\binom{30}{15}\), exactly canceling the constant contribution. **This witness is not realizable:** it gives direction counts \((67,54,972)\) for the three values of \(Q(u)=\sum_i(u\cdot x_i)^2\), which match none of the 15 ternary quadratic-form types in dimension seven.

**The stronger realizability tests left five multiplicity patterns.** Within the tested zero-total cap class, all 74 partitions were excluded through affine rank six. At rank seven, the squarefree case and every partition containing a triple were excluded. The key restriction was that a full factorization in the affine lift containing a marked triple could only have lengths \(3+9+9+9\). Removing that triple therefore forbade residual affine zero sums of lengths \(3,6,12,15,21,24\). Coupling all four directions of each projection plane gave integer-checked separating inequalities for every residual double count from zero through five.

What remains is rank seven with \(b\) distinct doubled sites and \(30-2b\) singleton sites, for \(b=1,\ldots,5\), and with \(Q\ne0\). No surviving pattern produced explicit avoiding columns. On actual controls with one and five doubled sites, deletion of a marked occurrence gave exact indexed counts \(N_{15}=33{,}492\) and \(35{,}080\), respectively. The exclusions favor \(s_{15}(C_3^7)=29\), but neither that equality nor the general conjecture is settled.
