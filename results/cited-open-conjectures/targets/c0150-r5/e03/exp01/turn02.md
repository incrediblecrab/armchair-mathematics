REPORT:

No counterexample: at \(q=3\) modulo \(998244353\), **every two inequivalent splits of the same arm multiset gave different products** \(S_A S_B\). The search exhausted all 7,313 arm lists with at least two positive parts and sum at most 24. They yielded 26,743,641 unordered splits across 874,307 arm multisets, giving **974,619,919 within-multiset comparisons and zero ties**. No second evaluation or integer-polynomial tie check was needed.

The computation used \(L(z^j)=(1-q^j)^{-1}\), \(H_0=1\), and \(H_k=L(zH_{k-1})-zH_{k-1}\), where \(H_k(q^c)\) counts colorings of a \(k\)-vertex arm whose first vertex avoids color \(c\), by weight. Thus \(S_A=L(z\prod_{k\in A}H_k)\). Joining the centers subtracts \(L(z^2\prod_{k\in A\uplus B}H_k)\) from \(S_A S_B\). This correction is identical for both splits, and all denominators were invertible at the test point. Each modular mismatch therefore proves an inequality of the **stable** specializations.

The proposed mechanism is ruled out for joined orders 6–50 **with arm sum at most 24 per side**. This supports Conjecture 2.11 in the tested comparisons; it does not address different arm multisets or settle the general conjecture.
