REPORT:

**No counterexample exists among unions of whole count types on blocks \((6,7,13,13)\).** At \((n,p,q)=(39,3,6)\), the exact maximum in this class is **26,109,247,360**, attained by \(P=\{a+b\ge8,\ c+d\le10\}\). Its pairwise minima, including self-pairs of types, are exactly 3 common ones and 6 common zeros. Its size matches the maximum over all product splits, attained at \(13+26\).

Of 10,976 types, 6,541 passed the self-pair test: 1,386 product types and 5,155 outsiders. Ignoring outsider conflicts gave an apparent gain of 65,833,264,176, but that solution selected all outsiders and contained **5,479,572 conflicting pairs**.

For the exact exclusion, I grouped types by independent reflections \(u_i\leftrightarrow b_i-u_i\). Summing the maximum compatible weight within each group gave an initial upper bound of 52,237,492,127. For each type, I then recomputed the bound using only types compatible with it: if that bound was at most the benchmark, no strictly improving family could contain the type. Iterating reduced the root to 6,071 types. Two levels of exhaustive branching produced four cases; the same bound eliminated all four.

Thus the **maximum net gain is zero** even when shared product deletions are charged only once. This rules out the stated hypothesis, not a family that takes only part of a count type.
