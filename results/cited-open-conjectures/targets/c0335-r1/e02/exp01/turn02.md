REPORT:

No single branch swap closes the gap. Of all 2,850 edge pairs of \(S\), 1,488 yielded a tree isomorphic to \(S\). The other 1,362 yielded 65 distinct unrooted trees, **all with strictly larger distance spectral radius than \(S\)**. Thus \(S\) is the unique minimizer up to isomorphism in its one-swap neighborhood, and it still loses to \(C\) by \(0.1238514876<\rho(S)-\rho(C)<0.1238514877\).

The closest nonisomorphic swap \(T_*\) deletes \((5,17),(7,24)\) and adds \((7,17),(5,24)\). To reproduce it, number vertices \(0,\ldots,76\) in breadth-first order, assigning consecutive child labels with degrees \(4^{\times24},3,2,1^{\times51}\) for \(S\), or \(4^{\times25},1^{\times52}\) for \(C\). Twelve edge pairs yielded \(T_*\) up to isomorphism; its radius exceeds \(\rho(S)\) by between \(0.1125412896\) and \(0.1125412897\).

**Exact certificate.** For each tree, take \(x=D^3\mathbf1\) and let \(L,U\) be the minimum and maximum of \((Dx)_i/x_i\). Since \(L\le\rho\le U\), each row certifies that the base beats every listed rival:

| Base | Rivals | \(U(\text{base})\) | Minimum \(L\) among rivals | Cross-products |
|---|---|---:|---:|---:|
| \(C\) | All 66 swap classes, including \(S\) | \(4648885846/11554261\) | \(2898229265/7201347\) | \(33478240140434562<33486897365648165\) |
| \(S\) | All 65 non-\(S\) classes | \(4653353914/11561799\) | \(2900674751/7205420\) | \(33529369359013880<33537018435437049\) |
| \(T_*\) | Remaining 64 non-\(S\) classes | \(4657536622/11568937\) | \(1553458412/3858339\) | \(17970355192590858<17971862500548044\) |

The gap enclosures use \(x=D^{32}\mathbf1\); \(k=3\) already settles every comparison above. This rules out the proposed one-swap counterexample, not other realizations of the degree sequence or other challenges to the conjecture.
