REPORT:

**No counterexample. Every rooted block in the tested kernel family has M or F under arbitrary A/B subdivisions.** None of the 41,360,391 reduced decoration orbits missed both states. The Petersen kernel gave the stronger result: every decoration has **both** states. This rules out the proposed obstruction for this family, not for cubic graphs in general.

With the root black, M means \(D=1\) at either legal root load; F means \(D=-1\) at load zero. The exact counts below are decoration orbits under rooted symmetry, not labeled assignments.

| Kernel order | Kernels | Root-edge orbits | M only | F only | Both | Neither |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 7 | 1 | 28 | 0 |
| 4 | 2 | 3 | 57 | 1 | 1,913 | 0 |
| 6 | 5 | 12 | 335 | 3 | 217,903 | 0 |
| 8 | 16 | 64 | 2,733 | 2 | 35,729,443 | 0 |
| 10 (Petersen only) | 1 | 1 | 0 | 0 | 5,407,965 | 0 |
| **Total** | **25** | **81** | **3,132** | **7** | **41,357,252** | **0** |

The signed-imbalance DP split the distinguished edge at the fixed root, tested bare/A/B independently on every segment, and counted parallel-edge incidences separately. Among reduced decorations that themselves expand to **simple** graphs, the counts were 1,170 M only, 7 F only, 35,643,767 both, and 0 neither. Including nonsimple reductions matters: shortening paths in a simple graph can expose parallel bare edges.

**Why this covers arbitrary lengths:** direct enumeration of the actual gadgets gave black-port rows \(A=(\varnothing,\{1\})\) and \(B=(\{-1\},\varnothing)\), ordered by load zero then one. In all 16 cases—four ordered endpoint-color pairs times four ordered gadget pairs—inserting two consecutive decorated vertices preserved \(D\) without increasing either endpoint’s load. Thus each segment can be shortened to zero or one decoration and its witness lifted back, independently on either side of the root. In particular, an F witness retains load zero.

The simple one-state cases produced 37 distinct full branch tables. Of their 703 unordered bridge pairs, 694 attained both \(D=0\) and \(D=2\), five attained only 0 of those targets, and four attained only 2. Of 9,139 unordered hub triples, 9,137 attained both and two attained only 2. **No gluing excluded both required imbalances.**
