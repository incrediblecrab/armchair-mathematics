REPORT:

No counterexample survived. The exterior-form test and the high-digit checks excluded **all 77 inequivalent tag planes** for the nine remaining multiplicity patterns of \(G=C_4^3\oplus C_2^2\). Combined with the earlier profile reduction in the research log, this gives \(s_{12}(G)=23\) and \(\ell(G)=3=\lceil D(G)/4\rceil\). It does not settle the conjecture for other groups.

The 1,555 labelled profiles formed 12 affine orbits. Five had no nonzero decomposable two-form in the computed kernel. The other seven gave:

| Low-digit multiplicities, in binary point order | Kernel dimension | Tag planes | Inequivalent planes |
|---|---:|---:|---:|
| `03343443` | 5 | 1 | 1 |
| `11115555` | 56 | 787,387 | 66 |
| `11133555` | 12 | 51 | 4 |
| `11151555` | 23 | 67 | 3 |
| `11153355` | 8 | 9 | 1 |
| `22333344` | 5 | 1 | 1 |
| `33333333` | 7 | 7 | 1 |

Of the 77 classes, **7** had inconsistent degree-11 equations, and **6** had a single indexed forbidden subset that summed to zero for every remaining high-digit assignment. Each of the other **64** classes left 34 free binary parameters. For each class, the computation found 80–111 indexed subsets of weights \(4,12,20\) whose zero-sum indicators XOR to **one**. Each indicator has degree at most three in the parameters, so verification on all 6,580 parameter vectors of weight at most three certifies the identity on all \(2^{34}\) assignments. Thus no lift avoids all three weights, as a 24-term zero-total completion of a miss would have to do.

The bound is sharp one term earlier: take eleven zeros and \(m-1\) copies of each standard basis element of order \(m\). This has length 22 and indexed DP count \(F(12,0)=0\). Across its 256 possible one-term extensions, the count ranged from **1 to 12,474**. This counterexample search is therefore exhausted for the tested group, not merely unsuccessful on sampled lifts.
