REPORT:

**No counterexample exists in the tested family.** Across all deletion–contraction minors of the extended binary Golay matrix and their parity doubles, every eligible interior distance lost strictly to **both** endpoints. This rules out the hypothesis, not the general conjecture.

The \(M_{24}\) orbit search covered 2,707 contraction–deletion representatives and both graph constructions for each. Checking inward and outward neighbor counts at every vertex left 640 distance-regular cases with \(d\ge5\), representing 14 intersection arrays. Using the largest nontrivial character sum for \(\theta_1\) and the exact cosine recurrence, all 1,047 interior comparisons gave \(D(i,d-1)<0\) and \(D(i,d)<0\). Distance \(d\) won in 635 cases and \(d-1\) in five, with no endpoint ties.

**Three arrays accounted for all five \(d-1\) wins.** The two diameter-seven controls were recovered; a mixed minor also won at \(d-1\) with diameter six. Here \(R_i=i^2(1-u_1)/(1-u_i)\).

| Contract \(T\); delete \(D\) | Parity double | \((k,d,\theta_1)\) | Best interior score | \(R_{d-1}\) | \(R_d\) |
|---|---|---|---|---:|---:|
| \(\{23\};\varnothing\) | Yes | \((23,7,9)\) | \(R_5=1925/141\) | \(63/4\) | \(343/23\) |
| \(\{23,0\};\varnothing\) | Yes | \((22,7,10)\) | \(R_5=35/3\) | \(27/2\) | \(147/11\) |
| \(\{0\};\{1\}\) | No | \((22,6,8)\) | \(R_4=28/3\) | \(35/3\) | \(126/11\) |

The closest simultaneous comparison, maximizing \(\min\{D(i,d-1),D(i,d)\}\), was the valency-23 control at \(i=5\): the exact pair was \((-1352/253,-1168/253)\).

To reproduce the labels, take \(P=x^{11}+x^9+x^7+x^6+x^5+x+1\), columns \(C_j=(x^j\bmod P,1)\) for \(0\le j<23\), and \(C_{23}=(0,1)\). Project the retained columns modulo \(\langle C_t:t\in T\rangle\), discard zero and duplicates, and append a \(1\) to each resulting step only for the parity double. The rank cutoff is exhaustive: dependent contracted columns already project to zero after contracting a basis, and contraction rank at least nine leaves generated dimension at most four even after doubling. A basis chosen from the steps then gives diameter at most four.
