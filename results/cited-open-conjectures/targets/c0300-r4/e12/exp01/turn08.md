REPORT:

The nine-mark hypothesis is **ruled out**. The census found 128 triangle-free subcubic planar graphs on 32 vertices with \(\alpha(G)=12\), up to isomorphism. In every one, **every nine-set meets some maximum independent set in at least four vertices**.

| Tight graph class | Count | Exact certificate |
|---|---:|---|
| Connected, noncubic | 83 | Eight maximum independent sets covering each vertex three times |
| Connected, cubic | 1 | Maximum independent sets of total multiplicity 123,688 covering each vertex 46,383 times |
| Disconnected | 44 | Eight-set covers obtained by combining the component covers |

The census generated connected noncubic graphs by deleting and restoring a minimum-degree vertex and its neighbors. For connected cubic graphs, the four-cycle search gave no tight planar completion. In girth five, Euler’s formula forces two pentagonal faces to share an edge; enumerating their possible completions gave the single tight class. The disconnected count follows because equality in \(\alpha(G)\ge 3n/8\) forces equality in every component and makes each component order divisible by eight.

Each certificate gives every vertex marginal exactly \(3/8\). Thus for any nine-set \(S\), the certified average of \(|I\cap S|\) is \(27/8>3\). Some certified 12-set therefore has weight at least \(6\cdot12+4=76\), so **\(8M\ge608>603\)**. In fact, all 128 tight graphs have \(\chi_f(G)=8/3\). This settles the proposed obstruction, not the general fractional conjecture.
