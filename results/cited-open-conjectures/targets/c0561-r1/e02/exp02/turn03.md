REPORT:

**The icosahedral hypothesis is ruled out at \((n,d)=(12,5)\).** Every rotation-invariant Sperner family of size at least \(793\) shatters at least one of three specific six-sets: masks \(243,246,359\). The search allowed every rank. The exact maximum with VC-dimension at most five is therefore \(792=\binom{12}{5}\), attained by the complete five-layer. This does not settle the conjecture without symmetry.

For reproducibility, label the poles \(0,11\) and the two pentagonal rings \(u_i=1+i,\ \ell_i=6+i\) for \(i=0,\ldots,4\). Join \(0\) to each \(u_i\), \(11\) to each \(\ell_i\), and \(u_i\) to \(\ell_i,\ell_{i-1}\), with indices modulo five. Bit \(j\) denotes vertex \(j\).

For each witness \(S\), I tested all 64 possible missing traces \(T\subseteq S\), deleting every subset orbit with **any** member \(A\) satisfying \(A\cap S=T\). The table gives the exact maximum antichain sizes among the remaining orbit unions. Only choices with width above \(792\) pass to the next row.

| Symmetry | \(S\) | Surviving prefixes entering row | Largest width for \(\varnothing\ne T\ne S\) | Widths for \(T=\varnothing\) or \(S\), across prefixes |
|---|---:|---:|---:|---|
| Full | 243 | 1 | 732 | 804 twice |
| Full | 374 | 2 | 732 | 792 twice, 684 twice |
| Rotations | 243 | 1 | 732 | 864 twice |
| Rotations | 246 | 2 | 732 | 804 four times |
| Rotations | 359 | 4 | 732 | 792 twice, 744 six times |

Each width was certified in the orbit comparability poset, with orbit size as weight: an integral matching gave a chain-cover upper bound, and an antichain of the same weight verified equality. Thus breaking reflection symmetry increased the first surviving width from \(804\) to \(864\), but did not produce a counterexample: after the third rotation witness, **no missing-trace choice survives at \(793\)**.
