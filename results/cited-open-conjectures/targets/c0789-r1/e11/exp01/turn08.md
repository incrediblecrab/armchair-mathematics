REPORT:
**No counterexample.** The exhaustive search excludes a signable \(s=15\) quotient with the specified shift \(A_i\mapsto A_{i+1}, B_i\mapsto B_{i+1}\) fixing \(u,v\). It does not exclude other actions or settle Payne’s conjecture.

I oriented both seeds through \(u\to v\), with predecessors \(A_0\) and \(B_0\) at \(u\). The search enforced the three distinct private gaps \(1,2,3\) in each seed, all seven relative offsets on shared orbits, and exactly one incoming and outgoing arc at each vertex. Every profile class admitted seed pairs whose 28 translates and inverses passed the exact agreement test.

| Seed case at \(v\) | Directed profiles | Profile classes | Compatible pairs on class representatives | Labelled normalized pairs |
|---|---:|---:|---:|---:|
| Matched layers | 332,640 | 2,340 | 54,627 | 7,711,200 |
| Crossed layers | 341,600 | 2,140 | 48,199 | 7,613,256 |

**Extension was the obstruction.** For each of the 102,826 representative pairs, I searched for a new permutation agreeing exactly once with each of the 28 old permutations, with no fixed point or 2-cycle, and agreeing exactly once with every nonidentity translate of itself and of its inverse. Each prescribed path below is necessary: its unordered neighbor pair at \(u\) must occur in a factor, and inversion selects the displayed orientation.

| Required path, tested successively | Seed pairs still admitting an extension for every path tested |
|---|---:|
| \(A_0\to u\to A_1\) | 86 |
| \(A_0\to u\to A_2\) | 2 |
| \(A_0\to u\to A_3\) | 1 |
| \(B_0\to u\to B_1\) | 0 |

Thus none of the **15,324,456** labelled normalized pairs can complete, even when extensions for different paths are allowed to be mutually incompatible. No \(242\times242\) lift survives to the acceptance test.
