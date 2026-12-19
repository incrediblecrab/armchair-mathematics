REPORT:

**No counterexample occurs in this family.** All 33 symmetry representatives admitted a \((1^2,2^4)\)-packing edge-coloring, with no restriction on how many triangle edges could use induced-matching colors. After transporting the colorings by symmetry, all **1,023 nonempty expansions** passed an independent check: each color class was a matching, and for each strong color the subgraph induced by its endpoints had exactly the edges of that class. This includes all **948** expansions with adjacent triangles.

Even the fully expanded Petersen graph admits a coloring using only **three** strong colors. Its 45-edge certificate is `430100140301430011431011210321032103210210210`, where `0,1` are ordinary and `2,3,4` are strong. To reproduce it, index the pairs of \(\{0,1,2,3,4\}\) from 0 to 9 in lexicographic order, with disjoint pairs adjacent. Label the triangle port at \(u\) facing neighbor \(v\) by \(10u+v\). Join the three ports at each \(u\) into a triangle and join each port to its reverse. Read the certificate on edges sorted lexicographically, smaller endpoint first.

Thus neighboring triangles **never force a fifth strong color in these expansions**. This rules out the proposed obstruction, not counterexamples elsewhere.
