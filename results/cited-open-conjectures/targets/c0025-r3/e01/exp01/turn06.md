REPORT:
**Neither involution action is a counterexample.** The exact lower bounds are \(\delta(\mathrm{Ly})\ge 965/3456\) and \(\delta(\mathrm{Th})\ge137039/442368\). Both strictly exceed \(89/325\). This rules out the proposed hypothesis without settling Question 2.24.

Fix an involution \(z\), let \(H=C_G(z)\), and write \(o_X\) for the proportion of odd-order elements in \(X\). Both groups have a single involution class, so the action is transitive, of degree \([G:H]\), and faithful by simplicity. The local counts give:

| \(G\) | Degree | \(o_G\) | \(o_H\) | Order-9 proportion in \(H\) | Lower bound \(A/B\) for \(\delta\) | \(325A-89B\) |
|---|---:|---:|---:|---:|---:|---:|
| \(\mathrm{Ly}\) | 1,296,826,875 | \(125/256\) | \(63/256\) | \(1/18\) | \(965/3456\) | \(6041\) |
| \(\mathrm{Th}\) | 976,841,775 | \(14037/32768\) | \(5403/32768\) | \(5/72\) | \(137039/442368\) | \(5166923\) |

**Why the bounds certify the result.** Every even-order element fixes the unique involution in its cyclic subgroup. For odd-order elements, counting pairs \((g,t)\) with \(t\) an involution fixed by \(g\) gives \(\sum_{|g|\text{ odd}}\mathrm{fix}(g)/|G|=o_H\). The same identity holds restricted to order 9. Both degrees are divisible by 3, and an order-9 permutation has nontrivial orbit lengths 3 or 9. Thus if it fixes any points, it fixes at least three. Writing \(s_H\) for the order-9 proportion in \(H\), the proportion of odd-order elements of \(G\) fixing a point is at most \(o_H-\tfrac23s_H\). Subtracting from \(o_G\) gives the displayed bounds.

**How the counts were obtained.** For \(\mathrm{Ly}\), I enumerated cycle types in \(A_{11}\) and their lifts to \(H=2.A_{11}\). For \(\mathrm{Th}\), I enumerated the 512 lifts over each \(A_9\) class in \(H=2^{1+8}_+.A_9\). In both calculations, the even-order proportion in \(G\) equals the proportion of \(h\in H\) with \(z\in\langle h\rangle\), since each even-order element contributes to exactly one involution.

For \(\mathrm{Th}\), I retained both possible central signs for the power of each class lift rather than assuming an extension splits. Filtering the resulting order counts by Frobenius divisibility, \(d\mid\#\{g:g^d=1\}\), for \(d=2^i\) and \(d=|G|_{2'}2^i\), \(0\le i\le15\), eliminated all 64 deleted-module choices. Both surviving spin-module choices out of 256 gave the same \(o_G=14037/32768\). The certificates are exact inequalities, not claims to have computed the full derangement proportions.
