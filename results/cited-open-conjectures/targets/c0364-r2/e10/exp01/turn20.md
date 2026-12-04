REPORT:

No counterexample was found. Combined with the earlier lower-rank and dimension-three exclusions, the computation narrows any rank-eight counterexample to a **Horn-strict fiber of dimension at least 10**. The four-hive hypothesis remains promising, but neither it nor the general stretching conjecture is settled.

| Fiber dimension | Horn-strict gap classes checked | Result |
|---|---:|---|
| 2 | 4,787 | An interior integer hive forces a fourth hive. |
| 4, 5, 6 | 8,201; 9,491; 10,541 | A fiber with exactly three integer hives was excluded in every class. |
| 7, 8, 9 | 10,860; 10,871; 10,347 | Same exclusion in every class. |

These checks did not bound partition parts. The dimension audit covered all 179,736 canonical gap patterns using exact ranks and verified rational hive supports. It caught five classes whose block formula predicted dimension one but whose actual dimension was two. At an interior integer anchor, four of those classes admitted eight explicit nonzero moves each; the fifth admitted five. The higher-dimensional exclusions used a lexicographically least integer anchor: one feasible decreasing move contradicts leastness, while three distinct feasible nonzero moves certify four hives.

In dimensions 10–21, the binary-gap search found a four-tableau seed fitting **34,303 of 34,304** gap classes. This gives a conditional exclusion: if every Horn margin is at least 10, subtracting the fitting seed leaves a Horn-feasible integral boundary, so its hive can be added to all four seed hives. It does **not** exclude boundaries with shallow margins. The attempted single-shallow-margin check failed because reversed seeds retained the original trace offset; reversal preserves the maximum margin used for the uniform bound, but the individual margins require the transformed offset. No single-shallow-margin result or counterexample certificate was obtained.
