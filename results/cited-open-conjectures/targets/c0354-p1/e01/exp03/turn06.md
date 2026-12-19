REPORT:

**No counterexample.** At all 15 tested triples \((n,p,q)\), the best opposite-block threshold-credit family attained the product benchmark only when both credits were zero. Every nonzero gate pair was strictly worse. This rules out the hypothesis at those parameters, not the conjecture in general.

For \((97,16,16)\), the exact maximum product **count** was
\[
B=2^{97}B_{97}=2\left(\sum_{k=0}^{16}\binom{48}{k}\right)^2
=34{,}019{,}776{,}831{,}429{,}344{,}954{,}983{,}112.
\]
The following maxima cover **all admissible private splits, marked widths, choices of whether to include \(z\), and credit profiles**. Each listed maximum is attained on the \(48+48+1\) split. Each active gate uses its entire opposite block plus \(z\); a threshold set \(H\) denotes the credit \(f(k)=\sum_{h\in H}(\mathbf1_{k\ge h}-\mathbf1_{49-k\ge h})\).

| Gate caps, up to exchange | Maximizing threshold sets | Best \(N-B\) |
|---|---|---:|
| \(0,0\) | \(\varnothing,\varnothing\) | 0 |
| \(0,1\) | \(\varnothing,\{49\}\) | −2,254,848,913,647 |
| \(1,1\) | \(\{49\},\{49\}\) | −4,509,697,827,294 |
| \(0,\ge2\) | \(\varnothing,\{48,49\}\) | −113,835,705,761,694 |
| \(1,\ge2\) | \(\{49\},\{48,49\}\) | −116,090,554,675,341 |
| \(\ge2,\ge2\) | \(\{48,49\},\{48,49\}\) | −227,671,411,523,388 |

The distinction between standalone and joint gain mattered: each \(\{49\}\) gate added **1,989,572,570,865** sets to its standalone constraint family, yet activating both **lost 4,509,697,827,294** sets from the joint family.

For the other triples, the exact maxima **with at least one active gate** were:

| \((n,p,q)\) | Best \(N-B\) | \((n,p,q)\) | Best \(N-B\) |
|---|---:|---|---:|
| \((29,2,2)\) | −3,003 | \((49,3,5)\) | −19,448 |
| \((32,2,9)\) | −4 | \((51,2,32)\) | −1 |
| \((33,5,11)\) | −36 | \((53,2,2)\) | −9,657,700 |
| \((35,2,16)\) | −1 | \((58,12,13)\) | −3,108,105 |
| \((36,4,7)\) | −495 | \((63,6,16)\) | −4,368 |
| \((37,8,8)\) | −8,568 | \((81,8,24)\) | −38,760 |
| \((46,3,18)\) | −5 | \((83,2,16)\) | −56 |

**The one-set miss is explicit.** For \((35,2,16)\), let \(X=\{1,2\}\), \(Y=\{3,\ldots,34\}\), and \(z=35\). The optimal product requires \(X\subseteq F\) and \(|F\cap Y|\le8\), with \(z\) free. Give the \(X\)-quota one credit when all of \(Y\cup\{z\}\) is present, and minus one when none is present. The positive credit adds nothing: a full \(Y\) violates the union quota. The negative credit deletes exactly \(F=X\). Thus \(N=B-1=30{,}066{,}345\), not a gain.

The counts used integer binomial tails conditioned on the two marked occupancies and \(z\). Exhaustiveness used the fact that every allowed credit profile is determined by its positive step positions: dynamic programming optimized the second profile over all such positions, and pointwise upper bounds pruned first-profile branches. No marginal gain or pruning bound was counted as an attained family size.
