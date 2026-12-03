REPORT:
No counterexample occurs in the two-interval family at any of the eight target sizes, or anywhere in the expanded range \(8193\le n\le16384\). The **first active moment already rules out every placement**. For odd mirrored profiles, \(M_0=0\) by reflection but \(M_1\ne0\), so the deficit is exactly 1. For even mirrored and odd complement-reflected profiles, \(M_0\ne0\), so the deficit is exactly 0.

The search covered all baseline rotations of `001`, `0011`, and `000111`, independent replacement rotations, and all ordered, disjoint intervals, including touching intervals. For each tested prime \(p\le n\), put \(s=n-p\), let \(B(t)\) be the modified folded word, and set \(\epsilon=1\) for complement reflection and 0 otherwise. The exact residue tested was
\[
M_j\equiv\sum_{t=0}^{s}(-1)^t\binom{s}{t}(s-2t)^j(2B(t)-\epsilon)\pmod p.
\]
Only these outer weights contribute because \((1+X)^n\equiv(1+X^p)(1+X)^s\pmod p\). The search enforced that the first interval ended no later than the second began; dropping that constraint had left apparent period-6 matches on odd mirrored rows.

Of **98,304** size/reflection/baseline classes after identifying output complements, the largest 3 primes at most \(n\) excluded 74,575 classes; extending to 5, 8, and 12 primes excluded the remaining 22,435, 1,269, and 25, respectively. No modular candidate remained for integer verification. This hypothesis is exhausted on the tested range; it does not settle the conjecture for unrestricted profiles.
