REPORT:
No counterexample. **For every seven-point complement \(D\) in a finite cyclic group, the exact maximum is 128 compatible omissions.** All subsets of one translate of \(D\) attain 128, giving density \(128/2^n=2^{-|B|}\). This rules out the proposed counterexample route, not the conjecture for arbitrary \(B\).

Using the two-witness reduction, a family larger than 128 must contain a triple, and every omission must lie in at least three distinct hosts. If all nonzero overlaps are at most three, the triple bounds the family by 92. Overlap seven makes \(D\) a subgroup coset, whose distinct translates are disjoint.

For overlaps four through six, the computation covered **19 run templates without a modulus cutoff**. Pair-sum equalities over \(\mathbb Q/\mathbb Z\) determine the eligible pool around each anchor triple; triple-sum equalities determine whether two omissions in that pool share a host. Of 307,490 valid pair-stratum visits, 933 had a pool larger than 128. Refinement gave 2,049 model visits and 18 distinct representatives after normalization. Across their 50 surviving anchor orbits, the largest exact clique was **128**; the next largest was **106**.

An independent check found seven-bit columns for all 18 representatives and verified that the columns on every one of their 241 translated hosts form a basis. Thus distinct compatible omissions have different column XORs: their symmetric difference is a nonempty subset of a common basis. There are only 128 XOR values.

The largest pool illustrates why pool size alone was misleading. For \(D=\{0,\ldots,6\}\pmod 8\), a fixed triple has **218** eligible compatible omissions, but no family can use both members of a complementary pair. The bound of 128 is attained even without a common host: take all 93 omissions of size at most three and all 35 four-sets containing \(0\). Every pair has union of size at most seven.
