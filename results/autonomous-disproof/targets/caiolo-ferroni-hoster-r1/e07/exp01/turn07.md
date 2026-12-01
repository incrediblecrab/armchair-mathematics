REPORT:

No counterexample. **Every strictly Ingleton-violating four-block profile in ranks 9–13 has \(r-1\) distinct negative zeros for every admissible block-size vector**, with no upper bound on the sizes. This covers 265,648 labelled capacity profiles in the specified orientation. The overlapping constraints also survived the higher-rank tests without producing a root collision.

| Rank | Labelled profiles | Classes modulo \(1\leftrightarrow2,\ 3\leftrightarrow4\) | Common separator magnitudes for \(G\) |
|---:|---:|---:|---|
| 9 | 3,687 | 1,041 | \(1/32,1/4,1\) |
| 10 | 10,589 | 2,903 | \(1/32,1/8,1\) |
| 11 | 27,812 | 7,436 | \(1/64,1/8,1/2,1\) |
| 12 | 67,870 | 17,884 | \(1/128,1/16,1/4,1\) |
| 13 | 155,690 | 40,526 | \(1/128,1/32,1/8,1/2,1\) |

**Why the exclusion covers unbounded sizes.** I computed \(H^*=(1+x)^{r-1}G(x/(1+x)^2)\) from the sign-twisted reverse characteristic kernel. For \(c_i=f(\{i\})\), I expanded \(G\) in the size basis \(\prod_i\binom{n_i-c_i}{e_i}\). The flat recurrence makes this finite: a flat with full blocks \(K\) and partial occupancies \(t\) has \(t(J)<f(K\cup J)-f(K)\) for every nonempty set \(J\) of partial blocks. Its restriction is the matroid on \(K\) plus \(\sum_i t_i\) coloops, and its multiplicity is \(\prod_{i\notin K}\binom{n_i}{t_i}\).

At zero and the negatives of the listed separators, every size-basis coefficient had the required weak alternating sign, and the coefficient at \(e=0\) had strict sign. The leading coefficient of \(G\) passed the same positivity check. Thus the signs are strict for **every** \(n_i\ge c_i\). The resulting disjoint sign changes exhaust \(\deg G\); each negative root gives two distinct negative reciprocal roots of \(H^*\), with one additional root \(-1\) in even rank.

For exhaustiveness, I verified an integer coordinate system for the profiles. Its generators are the stated \(v\), \(\min(3,|J|)\), \(\min(2,|J\cap S|)\) for \(S=134,234\), and \(\mathbf1_{J\cap S\ne\varnothing}\) for \(S=1,2,3,4,13,14,23,24,123,124,1234\). The integer inverse has the Ingleton violation gap as its first coordinate; each other coordinate is a monotonicity or elementary submodularity slack. Enumerating nonnegative generator multiplicities with positive first coordinate and total rank \(r\) therefore misses no violating profile.

**Ranks 14–18.** The all-size certificate passed for every profile with four pairwise distinct triple capacities strictly below \(r\): respectively 24, 192, 936, 3,504 and 11,088 labelled profiles. Every one retained two distinct pair constraints after contracting a whole block. It also passed for every profile with violation gap at least \(2,3,3,3,3\), respectively. Initial separator misses in ranks 14 and 18 disappeared with different rational separators; they were not counterexamples.

**Explicit overlap check.** Take \(n=(3,4,5,6)\) and, in binary mask order \(0,\ldots,15\) with block 1 the low bit,
\[
f=(0,3,4,6,5,7,8,10,6,8,9,11,11,12,13,14).
\]
The Ingleton comparison is \(38<39\). After contracting block 3, the residual rank is 9; pairs \(14\) and \(24\) have capacities 7 and 8, each one below the sum of its residual singleton capacities. The exact ascending coefficients of \(G\) are
\[
(1578,18919929,3972124628,119519112593,839800348354,1471191829970,470123546649).
\]
The resulting \(H^*\) is square-free of degree 13. Its Sturm variations are \(V(-\infty)=13\) and \(V(0)=0\): all 13 zeros are strictly negative.

This hypothesis is **ruled out in ranks 9–13 and unpromising in the tested higher-rank families**. The remaining profiles in ranks 14–18 were not exhaustively excluded; the computation supports Conjecture 7.3 but does not prove it.
