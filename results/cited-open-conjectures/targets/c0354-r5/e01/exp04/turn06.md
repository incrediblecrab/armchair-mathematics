REPORT:

**No counterexample was found.** For 24 selected triples \((n,p,q)\) with \(29\le n\le62\), exact optimization covered every split, every pair of mark sizes, and every admissible credit pair. All **4,406,540,538,710** configurations with both credits nonzero fell strictly below the best product. No one-sided perturbation tied it either.

The comparison used cardinalities: for \(d=r+s\) and \(L(m,k)=\sum_{j=0}^k\binom mj\), the product benchmark from Theorem 1.1 is
\[
B=2\max_{0\le a\le d}L(p+2a,a)L(q+2(d-a),d-a).
\]
Two exact results illustrate why the distinction between beating a split and beating \(B\) matters. In both rows, \(f=E_v\) and \(g=E_u\), where \(E_m=(-1,\underbrace{0,\ldots,0}_{m},1)\).

| \((p,q,r,s,u,v)\) | Unperturbed split | Perturbed size \(N\) | Best product \(B\) | \(N-B\) |
|---|---:|---:|---:|---:|
| \((9,12,5,4,1,20)\) | 206,500,288 | 208,124,332 | 227,827,604 | −19,703,272 |
| \((3,3,9,9,21,21)\) | 968,442,279,200 | 968,441,691,340 | 968,442,279,200 | −587,860 |

The first perturbation gained **1,624,044** over its own split. The second came much closer to the global benchmark but added **no sets**: its deficit is exactly \(2\binom{21}{9}\), one deleted boundary layer for each value of the spare bit.

Larger tests showed the same distinction. Of **38,239,800** paired single-step configurations tested near tied optimal splits, **26,200,522** added sets outside their starting product, but none tied or beat \(B\). Checks on both sides of 11 changes of optimal split, reaching \(n=249\), also found no win. **The shared-spare-bit hypothesis looks unpromising.** These results support product optimality in the tested cases; they do not prove the conjecture.
