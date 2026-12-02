REPORT:

**Both unequal-residue blocks retain their classical top line over \(\mathbb Q(q)\).** Their formal kernel dimensions are exactly one, so neither gives a counterexample to Conjecture 1.1.

| \(n\) | Residues | Ordinary degree | \(k=1,2\) matrix | Rank at \(q=1\bmod 65537\) | Pivot rows and columns | Minor determinant mod \(65537\) |
|---|---|---:|---:|---:|---|---:|
| 4 | \((0,1,3,6)\) | 76 | \(91\times84\) | 83 | \(0\)–\(82\) | 58332 |
| 5 | \((0,1,3,6,10)\) | 130 | \(1210\times1001\) | 1000 | \(0\)–\(999\) | 13248 |

Indices are zero-based and inclusive. Compositions are in increasing lexicographic order, with rows ordered first by \(k\). The nonzero minors prove that each formal kernel has dimension **at most one**.

For the reverse bound, I reconstructed polynomial vectors over \(\mathbb Z[t]\), with \(q=12t\) for \(n=4\) and \(q=60t\) for \(n=5\). They have degrees 17 and 62, respectively, and their coordinate at \(a=(0,1,\ldots,n-1)\) equals 1 at \(t=0\). Applying **every** lowering order \(1\le k\le\binom n2\) gave zero coefficientwise: 2,394 integer identities for \(n=4\) and 128,128 for \(n=5\). Thus survival holds in characteristic zero, not just at the modular specialization.

An explicit representative of either surviving line can be rebuilt from the table: form the listed pivot rows of the **formal** matrix, keeping all columns, and call this matrix \(B(q)\). Its entry at row \((k,b)\) and column \(b+ke_j\) is \(1+q(r_j+11b_j)\), with all other entries zero. The signed cofactors \(v_c=(-1)^c\det B(q)_{\widehat c}\) give the divided-power coordinates of a nonzero harmonic vector. The unequal residues break the usual Vandermonde argument, but not the harmonic line.
