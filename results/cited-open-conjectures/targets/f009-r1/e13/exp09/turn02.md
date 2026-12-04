REPORT:
**The proposed \(\mathrm{AGL}(1,5)\) family is ruled out for every \(1\le c\le H\).** The same reflection-stable tetrahedron violates the face hypothesis for every parameter, independently of the height counts.

Index coordinates by \(\mathbb F_5\), and maximize \(f(x)=2x_0+x_1-x_2-x_3+x_4\), ignoring height. Its maximum on the generating columns is \(3\), attained at exactly four vertices:
\[
(e_0+e_1,c),\quad(e_0+e_4,c),\quad
(\mathbf1-e_2,0),\quad(\mathbf1-e_3,0).
\]
Their projections are affinely independent: the three differences from \(e_0+e_4\), restricted to coordinates \(1,2,3\), have determinant of absolute value \(1\). Thus the exposed face \(Q\) has dimension \(3\). The reflection \(s:i\mapsto-i\) preserves height and exchanges the vertices in pairs, so \(s\in G_Q\). But on the \(s\)-fixed lattice, \(x_1=x_4\) and \(x_2=x_3\), giving
\[
f(x)=2(x_0+x_1-x_2)\ne 3.
\]
Hence \(Q\) contains no \(s\)-fixed lattice point, let alone a \(G_Q\)-fixed one.

The exact height-fiber counts also gave no negative signal. For \(H=c=1\), in class order (identity, nonzero translation, multiplier \(-1\), multiplier \(2\)), the fixed counts and resulting quadratic-character multiplicities were:

| \(m\) | \(\chi_{mP}\) on the four classes | \(\langle\varphi_m,\eta\rangle\) |
|---:|---|---:|
| 0 | \((1,1,1,1)\) | 0 |
| 1 | \((26,6,10,4)\) | 2 |
| 2 | \((305,15,57,9)\) | 13 |
| 3 | \((1948,28,200,16)\) | 26 |
| 4 | \((8225,45,525,25)\) | 12 |
| 5 | \((26456,66,1144,36)\) | 1 |

Across all 36 pairs \(1\le c\le H\le8\), the minimum quadratic multiplicities in degrees \(2,3,4,5\) were respectively \(13,26,12,1\); no other irreducible had negative multiplicity through degree \(5\). The numerical scan is bounded, but the tetrahedron obstruction is not. This excludes the entire family as a source of counterexamples without deciding Corollary 7.10 in general.
