REPORT:

No counterexample occurs at size 17. All **26,642** pairs left after reduction passed the stronger test: \(D(t^k,t)/(1-t)^{17-\ell(\mu)}\) has nonnegative integer coefficients for every \(k\ge1\). **No pair required restoring \(G_\mu\)** to pass. Since \(G_\mu=\prod_r[m_r(\mu)]_t!\) is coefficientwise nonnegative, the original coefficients \(C_{\lambda\mu}(k)\) are nonnegative as well.

Of the 35,946 dominated pairs, 4,329 reduced by equal length, 4,321 by proper prefix equality, and 358 by a smaller complement with hook containment verified in the required direction. Another 296 had column target and gave exactly \(t^{k n(\lambda')}[17]_t!\). These cases and the 26,642 tested pairs exhaust the dominated pairs; all other entries vanish by triangularity.

I computed \(D=[P_\mu(t)]J_\lambda(q,t)/b_\mu(t)\) by vertical-strip Pieri recursion. After removing common monomial and \(1-t\) factors, the all-\(k\) certificates passed **1,000,779 finite-\(k\) divisions and sign checks, 35,792,967 band checks, and 986,275 gap checks**. Nonnegative forward differences certified the bands and gaps beyond the finite range.

Independent power-sum Gram–Schmidt matched all **71,892** dominated-pair polynomials at \(k=2,3\). The comparison used 324 and 460 distinct evaluation points, respectively, exceeding the degree bounds 323 and 459, over each of two primes. Their product \(4,292,870,399\) exceeds twice the coefficient bound \(1,519,899,828\), so the matches are exact over the integers.

Stripping \(G_\mu\) worked throughout size 17. Together with the supplied certificates through size 16, this puts any counterexample at **size at least 18**. The evidence favors Conjecture 1.5 but does not settle it.
