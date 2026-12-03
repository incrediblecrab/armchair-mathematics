REPORT:
**No counterexample occurs on this affine \(G_2\) ray, for any integer \(n\ge4\).** The start has defect zero, but exactly four of its six upward reflection-coset neighbors have defect one. The proposed nonadjacent positive point also exists; its defect is already detected one edge from the start.

Write \(p_w=(-2n,n,n)\), \(x=(-n,2n-1,1-n)\), and let each lattice point denote its coset maximum. The quotient lengths of \(p_w\) and \(x\) are \(10n-1\) and \(10n-7\). Here is the complete upward star:

| Neighbor of \(x\) | Rank above \(x\) | \(q_w\) |
|---|---:|---:|
| \((n-1,1-2n,n)\) | 1 | 1 |
| \((1-2n,n,n-1)\) | 1 | 1 |
| \((2-n,2n-1,-n-1)\) | 1 | 1 |
| \((-n-1,2n-1,2-n)\) | 2 | 1 |
| \((-n,1-n,2n-1)\) | 3 | 0 |
| \((-n,2n,-n)\) | 4 | 0 |

**Exact degree check.** The lower quotient ideal is the lattice hexagon \(\max p_i-\min p_i\le3n\) minus \(o=(-n,-n,2n)\). Indeed, every orbit except the outer one is dominated by \(\mu=(n+1,n-2,1-2n)\): its two dominance coordinates, spread and maximum absolute coordinate, are bounded by \(3n\) and \(2n-1\). The antidominant point \(-\mu\) is a reflection neighbor one rank below \(p_w\), and the outer orbit is a six-point chain ending at \(p_w<o\).

For \(p=(a,b,c)\), I counted the *other* ideal points sharing each of \(a,b,c,b-c,c-a,a-b\) with \(p\). These six counts enumerate the distinct reflection-coset neighbors. At \(n=4\), they are \((11,3,11,4,7,3)\) at \(x=(-4,7,-3)\) and \((11,3,12,3,7,4)\) at its neighbor \((3,-7,4)\). The sums are \(39\) and \(40\). Lemma 6.1 adds six to both quotient degree and top length, giving full degrees **45 and 46 against \(\ell(w)=45\)**.

Reduced-subword enumeration verified the ideals and counts independently for \(4\le n\le32\). Exact affine-linear arithmetic on all six residue classes modulo six verified the star table for the entire ray. The upper quotient interval always has 19 points, seven of defect one. One is \(z=(1-2n,n-1,n)\), not adjacent to \(x\) but one rank above the first positive neighbor in the table. Thus the maximum defect is **one both on the star and on the interval**: this family supports the corrected lookup statement without settling it in general.
