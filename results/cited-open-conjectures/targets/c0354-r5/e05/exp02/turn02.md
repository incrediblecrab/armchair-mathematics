REPORT:

No counterexample. For each of the four tied product seeds, the unchanged seed was the unique maximizing splice. The best genuine change lost **448 sets** at \((17,3,3)\) and **756 sets** at \((19,4,4)\).

The table gives the exact maximum cardinality by number of changed ranks. Both tied seeds gave the same maxima in each row. Split sizes omit the one free coordinate.

| \((n,p,q)\) | Tied splits | Movable ranks | 0 changed | 1 changed | 2 changed | 3 changed | 4 changed |
|---|---|---|---:|---:|---:|---:|---:|
| \((17,3,3)\) | \((7,9),(9,7)\) | 7–10 | 7,540 | 7,092 | 6,417 | 4,849 | 3,085 |
| \((19,4,4)\) | \((8,10),(10,8)\) | 8–11 | 13,024 | 12,268 | 11,113 | 8,089 | 4,729 |

**Why the splice cannot win:** the two extreme fixed ranks already force every admissible set to belong to the seed. Write \(t=p=q\), \(x=|X|\), \(y=|Y|\), \(h=(x+t)/2\), and \(c=(y-t)/2\). The bottom fixed rank contains every \(h\)-subset of \(X\). A proposed set \(A\) has minimum intersection \(\max(0,|A\cap X|+h-x)\) with that rank, so \(t\)-intersection forces \(|A\cap X|\ge h\). At the top fixed rank, the complements are exactly the \((y-c)\)-subsets of \(Y\). The minimum common omission is therefore \(\max(0,y-c-|A\cap Y|)\), so \(t\)-union forces \(|A\cap Y|\le c\).

Those are exactly the two seed conditions. Thus even *arbitrary* replacements at the four movable ranks can only delete sets from the product. This rules out the tested hypothesis, not counterexamples to the general conjecture.
