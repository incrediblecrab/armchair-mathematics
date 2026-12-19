REPORT:

**The hypothesis holds: if any spatial pair sum occurs at least 11 times among the 40 pairs, the original 87-term sequence has \(N_{44}>0\).** Thus a counterexample in the seven-singleton case would need every pair-sum multiplicity to be at most 10 in every such pairing. This does not decide the general conjecture.

**Exact hole census.** Property B at 11 was checked independently. Fixing the three busiest projective directions gave 303,462 direction profiles for a possible length-21 atom. For terms \(g_i=\lambda_i v_i\) with fixed direction representatives, let \(C_i=[X^{10}Y^{10}]\prod_{j\ne i}(v_j\cdot(X,Y))\). Each deletion of an atom is zero-sum-free, so its group-ring identity coefficient gives \((\prod_j\lambda_j)C_i=\lambda_i\) modulo 11. Thus the profile determines all terms up to common dilation. Exact subset-sum testing rejected all 13,825 scalar-consistent profiles of maximum occupancy at most 9; all 7,289 surviving atom profiles had a term of multiplicity 10.

The remaining 11 terms of such an atom project to a cyclic length-11 atom, hence to 11 copies of one nonzero residue. In normalized coordinates this gave **32,065** atoms \((1,0)^{10}\prod_i(x_i,1)\) with \(\sum x_i=1\bmod 11\). Their **6,733,650 indexed two-term deletions** yielded 309,199 distinct coordinate remainders. Computing subset sums by \(S\leftarrow S\cup(S+g)\), starting at \(\{0\}\), gave:

| Number of holes | Indexed deletions |
|---:|---:|
| 1 | 1,442,430 |
| 2 | 3,527,040 |
| 11 | 1,764,180 |

**Every hole set lay on an affine line avoiding zero.** This covers every zero-sum-free length-19 \(R\) with a hole \(t\): append \(-t\), then append the negative of the new total, to obtain a length-21 atom. A zero-sum-free length-20 remainder has no hole, by Davenport.

**Why this forces 44 terms.** Translate the repeated pair sum to zero. If \(h\ge22\), take 22 zero pairs. Otherwise, assuming no 22-pair zero sum, successively remove minimal zero-sum packets from the nonzero pair sums. Their cumulative size cannot first cross \(21-h\): the crossing would give a zero sum of size in \([22-h,22]\), paddable to 22. The resulting zero-sum-free \(R\) therefore has length 19 or 20. Taking all or none of the removed packet and adding zero pairs pads any subset of \(R\) to 20 pairs; for length 19 this still works after breaking one zero pair.

If 44 terms never sum to zero, the negative spatial sum of every XOR-zero singleton quadruple must therefore be a hole. On the common hole line \(f=c\ne0\), the seven quadruple equations have incidence determinant \(32\), invertible modulo 11. Hence all singleton projections equal \(s\), with \(4s=-c\). Break a zero pair with endpoints \(a,-a\). Every binary label is the XOR of three distinct singleton labels, so either endpoint completes the same triple. Failure for both forces \(3s+f(a)=3s-f(a)=-c\). Thus \(f(a)=0\) and \(3s=4s=-c\), contradicting \(c\ne0\).
